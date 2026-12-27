import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s39013 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 8560027925209495666714) (lf 57349)) (node (lf 94569074278532) (lf 105563585773596) (lf 94569074278532) (lf 94569074278532)) (node (lf 936859236700815496) (lf 1117009263874179126) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407546245291) (lf 134702523793446) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1188972292462395396) (lf 3383707) (lf 909828290939273254) (lf 1188972292462395396)) (node (lf 11068532857727317475340) (lf 6711328808) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123159329751184) (lf 136352864600140) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147479) (lf 6051162634893771505672) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 102258474139659) (lf 8191264204709729747014) (lf 10403094675)) (node (lf 102266595197074) (lf 94564711317548) (lf 102266595197074) (lf 102266595197074)) (node (lf 999920078253867210) (lf 123159530176596) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326211) (lf 6051198665889813790732) (lf 3326211) (lf 3326211))) (node (node (lf 6241361933) (lf 1053962166686400523) (lf 6241361933) (lf 6241361933)) (node (lf 9445602264933595545776) (lf 13422395444) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1053968771877191842) (lf 1103496267042521096) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3244331) (lf 7453178241490100633620) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138821) (lf 3211615) (lf 7453340374375221149722) (lf 1138821)) (node (lf 1035923583015338118) (lf 1008892084881113116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 15435874358) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693613) (lf 1103490771766001706) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217805837) (lf 1008892087766876188) (lf 8560226090190170095654) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 13422395432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 981901281160872082) (lf 1053965471529648224) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1153058410315284664) (lf 6493929528659879837704) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182981059645083369476) (lf 864793387331960843) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16644571321) (lf 954857684640301100) (lf 16644571321) (lf 16644571321)) (node (lf 15101305051) (lf 128649974808662) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 7674521151578461880332) (lf 3326221) (lf 3326221))) (node (node (lf 253979) (lf 15436144742) (lf 253979) (lf 253979)) (node (lf 13624729795) (lf 116554004594740) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 1103492968776024076) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375413) (lf 909828289731313684) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 7453250307880231714852) (lf 1409359877)) (node (lf 10920940892388331913224) (lf 94561624227880) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5436465227) (lf 102261292974138) (lf 5436465227) (lf 5436465227)) (node (lf 1076488969238724782) (lf 134703463465030) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647199) (lf 5771689995) (lf 7453367408067613327408) (lf 647199)) (node (lf 7449600047) (lf 116554944118824) (lf 7449600047) (lf 7449600047)) (node (lf 1098999269653250196) (lf 119852807929932) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007229) (lf 6494001586253917896712) (lf 2007229) (lf 2007229))) (node (node (lf 12416376981) (lf 116557561364556) (lf 12416376981) (lf 12416376981)) (node (lf 855787295844155546) (lf 11543429164) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321435) (lf 1053965465221365856) (lf 15101321435) (lf 15101321435)) (node (lf 3326231) (lf 7231862344203410636812) (lf 3326231) (lf 3326231))) (node (node (lf 999903581552459926) (lf 1008892084880736284) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 116561655931074) (lf 1117015860944044084) (lf 116561655931074) (lf 116561655931074)) (node (lf 135805726941383) (lf 1103478675795738646) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211583) (lf 7453178242589612261398) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 7674755351953225105444) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 13422198824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 1008911876090413120) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 1103512763743715396) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 11543863340) (lf 936859785516154954) (lf 1695919)) (node (lf 1369129474381430828) (lf 819240) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 189124053827668) (lf 136347495727180) (lf 189124053827668) (lf 189124053827668)) (node (lf 135255903944894) (lf 1044936277747367944) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 102814874558611) (lf 1008922871206674443) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 5100716084) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709958095056) (lf 16443179131) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293473) (lf 7674701295563557027852) (lf 3293473) (lf 3293473))) (node (node (lf 12013838499) (lf 85768618278940) (lf 12013838499) (lf 12013838499)) (node (lf 927851487757353094) (lf 13422477366) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1621353597059760168) (lf 134702523777060) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3162439) (lf 7453277321781414592534) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548869) (lf 3539285) (lf 7674593216869081333786) (lf 548869)) (node (lf 94569074278532) (lf 85768618475548) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249731208) (lf 126450683002934) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407411962027) (lf 909818392046288934) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 13490069641) (lf 85765531074571) (lf 1071957877524906022) (lf 13490069641)) (node (lf 97318390292621) (lf 136347495350312) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 1035944475950366804) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 7453115184498247565320) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 116557561364534) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461703188) (lf 837764095402262572) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 999919527894007962) (lf 1117009263874310228) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3383707) (lf 828743704692031500) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230805) (lf 14630871130) (lf 121506572230805) (lf 121506572230805)) (node (lf 1153027620096901296) (lf 13422592052) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 107598678076773038304280644) (lf 1103512759717183496) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375405) (lf 7453223277486374420500) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204359) (lf 3514795) (lf 8191264180520473935898) (lf 1204359)) (node (lf 26940786663461) (lf 8634058096983858167836) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 954873084648259642) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 1103509463463952426) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121271134789642) (lf 1053928084040663068) (lf 1044936280029069354) (lf 9887797121271134789642)) (node (lf 8707709974640019669132) (lf 126457259802664) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6241820741) (lf 1638500) (lf 6241820741) (lf 6241820741)) (node (lf 1007707) (lf 6051225685288554807304) (lf 1007707) (lf 1007707))) (node (node (lf 14295474325) (lf 102261292744715) (lf 14295474325) (lf 14295474325)) (node (lf 32439015923739) (lf 1053936877918847020) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 15704342614) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 6493947545257412608012) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 15704612970) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 14227767348) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777123) (lf 1103473178103300116) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506485) (lf 7453376399873705295892) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3457387) (lf 7231916400593078714404) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 94563100622888) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 1008908577824047162) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 134704134553680) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 327687) (lf 8191264192615101841456) (lf 1187975)) (node (lf 16040468655) (lf 123151745466408) (lf 16040468655) (lf 16040468655)) (node (lf 5839052823) (lf 136347495612492) (lf 5839052823) (lf 5839052823)) (node (lf 1153055660864929980) (lf 7674593206973476683784) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 10067542152) (lf 123151745384459) (lf 10067542152) (lf 10067542152)) (node (lf 12685107373) (lf 1008900881242652716) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 9150621011627589025888) (lf 14967070927) (lf 14967070927)) (node (lf 3277083) (lf 828753600296828940) (lf 3277083) (lf 3277083))) (node (node (lf 158336117096476) (lf 1116978477548240924) (lf 158336117096476) (lf 158336117096476)) (node (lf 116561655931012) (lf 15704342580) (lf 116561655931012) (lf 116561655931012)) (node (lf 9076870068535266394310) (lf 1103496267982045206) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3350935) (lf 6493992586751244533782) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3449251) (lf 6494019617145101828134) (lf 73735)) (node (lf 1417261) (lf 123151745187880) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 9150593972437638709312) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 1103509465343000646) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 5100699659) (lf 1044949475108126800) (lf 14026940557)) (node (lf 864788446912544912) (lf 16643981352) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 50033349713947) (lf 1008922871206690900) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018081) (lf 7674728314962298044424) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073901723) (lf 1035944471588290644) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575583) (lf 126450682740788) (lf 12953575583) (lf 12953575583)) (node (lf 140752589652176) (lf 1103464381204840456) (lf 140752589652176) (lf 140752589652176)) (node (lf 3227941) (lf 8191264172823892541452) (lf 3227941) (lf 3227941))) (node (node (lf 15235080355) (lf 85767007682588) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 1638454) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16644907238) (lf 882795695173042212) (lf 16644907238) (lf 16644907238)) (node (lf 3293511) (lf 1044936278686892054) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3342681) (lf 7231889373497756303386) (lf 155659)) (node (lf 56628540153895) (lf 954848888681562140) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 14630469686) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458493610) (lf 1103503965637296166) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 221195) (lf 85767007469579) (lf 7674728331454972461094) (lf 221195)) (node (lf 130303739125925) (lf 102261292744744) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107619411) (lf 123158724870230) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 6493920521460625080328) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 119856096297014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 105564659515436) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869901) (lf 119853479051350) (lf 6241869901) (lf 6241869901)) (node (lf 3260681) (lf 7453151215494289850380) (lf 3260681) (lf 3260681))) (node (node (lf 121506572181645) (lf 1053965467436007520) (lf 121506572181645) (lf 121506572181645)) (node (lf 5570601027) (lf 116553870311476) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304034852) (lf 1103472078054785036) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506477) (lf 7453232284685629177876) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335435) (lf 3457381) (lf 828753601907441700) (lf 1335435)) (node (lf 57727649128487) (lf 123155772080156) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132727140421) (lf 1117002671233892410) (lf 51132727140421) (lf 51132727140421)) (node (lf 13503516619794991923246) (lf 1103486374122078256) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 702640716170477700) (lf 3489988619) (lf 7453376411968333201450) (lf 702640716170477700)) (node (lf 3288719399) (lf 123151745384488) (lf 3288719399) (lf 3288719399)) (node (lf 121510330785989) (lf 1117021363871088746) (lf 121510330785989) (lf 121510330785989)) (node (lf 893021) (lf 6493992579054663139336) (lf 893021) (lf 893021))) (node (node (lf 1237015) (lf 981890277923356683) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 8486457131592242069548) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034767) (lf 8634085152666482901082) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195157) (lf 7305604284502109274124) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 774704900767809564) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 128649974693940) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 1103489670777962516) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424567) (lf 8560199058696801173524) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 8191147092427720228900) (lf 4630814725)) (node (lf 102816082665643) (lf 94564711235624) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 126456320278586) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 1103489673596534846) (lf 1007667) (lf 1007667))) (node (node (lf 1302667) (lf 94561490010123) (lf 8560226095687728234544) (lf 1302667)) (node (lf 12819226791) (lf 119853479051304) (lf 12819226791) (lf 12819226791)) (node (lf 6510272597) (lf 14630469708) (lf 6510272597) (lf 6510272597)) (node (lf 16577847519) (lf 7453250292487068925960) (lf 16577847519) (lf 16577847519))) (node (node (lf 1269787) (lf 128652189450316) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 11543543852) (lf 12684992669) (lf 12684992669)) (node (lf 6510338129) (lf 15704342628) (lf 6510338129) (lf 6510338129)) (node (lf 3391773) (lf 7453250294686092181516) (lf 3391773) (lf 3391773))) (node (node (lf 2617548835) (lf 8043555121041219354652) (lf 2617548835) (lf 2617548835)) (node (lf 12027664488512300269574) (lf 102261292744758) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 909811794976522266) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522881) (lf 8560027923010472411158) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 3219847) (lf 828759099599880230) (lf 1122439)) (node (lf 24741897609229) (lf 136347495333928) (lf 24741897609229) (lf 24741897609229)) (node (lf 184723389923404) (lf 128655746220096) (lf 184723389923404) (lf 184723389923404)) (node (lf 991349) (lf 1044946172479602762) (lf 991349) (lf 991349))) (node (node (lf 936845489248239752) (lf 5771788299) (lf 8560172060188781084734) (lf 936845489248239752)) (node (lf 105564995944592) (lf 94563100688428) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584816600607743361050) (lf 1117009263874195540) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3187075) (lf 8191264170624869285896) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539944263818) (lf 14227767307) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581121) (lf 981886979388424244) (lf 1581121) (lf 1581121)) (node (lf 6778806339) (lf 1103478674856214536) (lf 6778806339) (lf 6778806339)) (node (lf 3260711) (lf 7453160227091591118868) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 1008892084880850972) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 6711509046) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 909817292937314340) (lf 1925227) (lf 1925227)) (node (lf 3342667) (lf 7674755344256643710998) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548883) (lf 3473755) (lf 8191120065332397817882) (lf 548883)) (node (lf 88859811120685952419553286) (lf 8634031075386093895708) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416439491) (lf 15033172022) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315742821) (lf 1103478677137915946) (lf 7315742821) (lf 7315742821))) (node (node (lf 1269899) (lf 85767678558219) (lf 8191264187117543702566) (lf 1269899)) (node (lf 130304007577765) (lf 954868679756480552) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916739) (lf 136352864600150) (lf 14295916739) (lf 14295916739)) (node (lf 136905775456441) (lf 5682272789415183171592) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46732801187861) (lf 9328951350) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 1008916279237279788) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321693) (lf 123152013983830) (lf 6510321693) (lf 6510321693)) (node (lf 3195149) (lf 8781316788803793485836) (lf 3195149) (lf 3195149))) (node (node (lf 990895282651873420) (lf 128649974808587) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13356277955) (lf 6711509044) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 1103478675124649996) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244337) (lf 7674611227969055965204) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3408231) (lf 7453232293481722200100) (lf 1597603)) (node (lf 57727112224777) (lf 1116978477548732444) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 8043735281518988918842) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943823) (lf 1103496269726875696) (lf 16040943823) (lf 16040943823))) (node (node (lf 253963) (lf 5100601355) (lf 8781559999676346351658) (lf 253963)) (node (lf 4228243499) (lf 136347495530536) (lf 4228243499) (lf 4228243499)) (node (lf 1098999269653364932) (lf 116554944118860) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105565) (lf 7453223270889304653832) (lf 2105565) (lf 2105565))) (node (node (lf 10256777044239291965446) (lf 13422395399) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015911211163) (lf 981879282807259180) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393756454942) (lf 126458467762266) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211543) (lf 8781343810401557757964) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 109961632088092) (lf 14966579355) (lf 14966579355)) (node (lf 11953940565910645915652) (lf 119853479051316) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608413863) (lf 1103512760522489876) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440955) (lf 8781695095570539806740) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 7453340379872779288612) (lf 13221568645)) (node (lf 129205167038635) (lf 1116987273641295912) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 8265096213702441074752) (lf 14027448519) (lf 14027448519)) (node (lf 111830139851395718072385586) (lf 1103509464806129726) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433735) (lf 954857684640038923) (lf 936856486981271620) (lf 1433735)) (node (lf 35737416622121) (lf 1053965465221333032) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549304248956272724) (lf 15033172044) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 140753999085790) (lf 7453277314084833198088) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 85232590957989897477251082) (lf 116554004594695) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 9150638997438796218412) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794705) (lf 136354877866086) (lf 794705) (lf 794705)) (node (lf 3178785) (lf 909828289194442764) (lf 3178785) (lf 3178785))) (node (node (lf 6644129827) (lf 9150359765465805717532) (lf 6644129827) (lf 6644129827)) (node (lf 98531217821735768159698950) (lf 12885426230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498665) (lf 747687706351681572) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195205) (lf 7674593214670058078230) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3441021) (lf 8560081975002093977638) (lf 1122313)) (node (lf 59926672416781) (lf 5100716072) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085524113) (lf 119860189937740) (lf 123709085524113) (lf 123709085524113)) (node (lf 2040053) (lf 1103509466953613406) (lf 2040053) (lf 2040053))) (node (node (lf 5570207763) (lf 6711312395) (lf 8560181070686570725444) (lf 5570207763)) (node (lf 3557187603) (lf 1008900880973856812) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066955) (lf 119860995244116) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 8560226073697495678984) (lf 3260675) (lf 3260675))) (node (node (lf 1946378261) (lf 1106006) (lf 1946378261) (lf 1946378261)) (node (lf 106115691389105) (lf 954868679756480564) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772475619) (lf 1103490769484300296) (lf 15772475619) (lf 15772475619)) (node (lf 3457321) (lf 6272586620770541846548) (lf 3457321) (lf 3457321))) (node (node (lf 55528894308389) (lf 837755297698627612) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912455598217) (lf 1008922871206674486) (lf 114912455598217) (lf 114912455598217)) (node (lf 109412288176133265261609034) (lf 1044925281758674980) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457359) (lf 6272631660065350516762) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90117) (lf 3293521) (lf 6272640667264605274138) (lf 90117)) (node (lf 11544076450) (lf 954873082634993692) (lf 11544076450) (lf 11544076450)) (node (lf 8560226109437932765320) (lf 119852807929910) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307900334283) (lf 1103489671985922086) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 145138219294726) (lf 85771235426332) (lf 936849888703545382) (lf 145138219294726)) (node (lf 11068532859376786243596) (lf 126450682740776) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1008921229322158224) (lf 116561655021652) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147447) (lf 6272523563778688778248) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 5100716043) (lf 8560199086184591867974) (lf 12013707411)) (node (lf 29140480991253) (lf 1035922479140749356) (lf 29140480991253) (lf 29140480991253)) (node (lf 999920078253867162) (lf 1035944469373681748) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3350935) (lf 6124985642184786214924) (lf 3350935) (lf 3350935))) (node (node (lf 10478164980977407000588) (lf 1053962168901124186) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1153027620231151800) (lf 116561655005236) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 59930162520101) (lf 936823497538797576) (lf 59930162520101) (lf 59930162520101)) (node (lf 3260715) (lf 7674539170375017906196) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204357) (lf 3277151) (lf 8560172040397571784730) (lf 1204357)) (node (lf 126455045701766) (lf 85768618557468) (lf 126455045701766) (lf 126455045701766)) (node (lf 1053955576127045770) (lf 15704342582) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315497005) (lf 909820591069544490) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887652997285959254020) (lf 85768618082315) (lf 8781587019075087368230) (lf 9887652997285959254020)) (node (lf 8707709976289488486564) (lf 116561655005224) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1744981) (lf 15034024032) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933496) (lf 7305586267904576503816) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14295408787) (lf 102259682131979) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 94563771973676) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 819286) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 6051225687487578062860) (lf 3162383) (lf 3162383))) (node (node (lf 253975) (lf 15435874315) (lf 253975) (lf 253975)) (node (lf 14161600707) (lf 981901273039798324) (lf 14161600707) (lf 14161600707)) (node (lf 65427854647335) (lf 909804098797781004) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391797) (lf 7453340371076686266388) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3359083) (lf 8191120070829955956772) (lf 2483101701)) (node (lf 1400875) (lf 837764092583575592) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 8265123232001670463546) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 111063023394890) (lf 958563) (lf 958563))) (node (node (lf 647215) (lf 119856096297000) (lf 7453376415266868084784) (lf 647215)) (node (lf 11879702699) (lf 1053958868151468072) (lf 11879702699) (lf 11879702699)) (node (lf 5839151127) (lf 6711590988) (lf 5839151127) (lf 5839151127)) (node (lf 1941725) (lf 828753600028393480) (lf 1941725) (lf 1941725))) (node (node (lf 12416376969) (lf 9328836684) (lf 12416376969) (lf 12416376969)) (node (lf 846779546229620890) (lf 1116987273641639980) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195679) (lf 15033204832) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162395) (lf 7453223273088327909388) (lf 3162395) (lf 3162395))) (node (node (lf 4362330141) (lf 85768618180636) (lf 4362330141) (lf 4362330141)) (node (lf 954873085387358340) (lf 819252) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805726941351) (lf 134702523662358) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244351) (lf 8781343815899115896854) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 8191264186018032074788) (lf 13221666949)) (node (lf 8633913991695816810634) (lf 5100699688) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714443) (lf 105559827857472) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 1103492972668338246) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 3624304651) (lf 999910180299456586) (lf 7600842271574581133446)) (node (lf 1369129474381430824) (lf 136347495727144) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1794139) (lf 15435874380) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 7453340364479616499720) (lf 2105593) (lf 2105593))) (node (node (lf 120407060603027) (lf 1008922874092453972) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405471) (lf 116553870131252) (lf 106115691405471) (lf 106115691405471)) (node (lf 140752589668572) (lf 134705744666728) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326241) (lf 7453367388276404027404) (lf 3326241) (lf 3326241))) (node (node (lf 15235063971) (lf 1035913683047710748) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 123158724870198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621361843598311464) (lf 101166076616740) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3211591) (lf 7674638250666331865110) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3178841) (lf 6494019610548032061466) (lf 155655)) (node (lf 11544076420) (lf 1053928081825824796) (lf 11544076420) (lf 11544076420)) (node (lf 1663051) (lf 128649974693942) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 1103492970520854566) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 900799099506311300) (lf 85771235541020) (lf 7453340380972290916390) (lf 900799099506311300)) (node (lf 130304007577771) (lf 864793387331960872) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107603027) (lf 1053958874459881556) (lf 6107603027) (lf 6107603027)) (node (lf 2040055) (lf 7674476113383164837896) (lf 2040055) (lf 2040055))) (node (node (lf 14161207443) (lf 5771804683) (lf 14161207443) (lf 14161207443)) (node (lf 11363716796102272647188) (lf 8633913990591875072044) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1810525) (lf 126458065109076) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 7010429357724455305228) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186381) (lf 123152013983755) (lf 103914386186381) (lf 103914386186381)) (node (lf 1597507) (lf 128656283090996) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 666609718516678668) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391789) (lf 7674584206371291693076) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3375461) (lf 8560199061995336056858) (lf 1335431)) (node (lf 22542605918217) (lf 119857237147676) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 109963645730874) (lf 44535388921925) (lf 44535388921925)) (node (lf 1648378493627318318) (lf 1044928580293558314) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 95118293082253) (lf 10470088732) (lf 7453340383171314171946) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 1638440) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6241820693) (lf 136352864600164) (lf 6241820693) (lf 6241820693)) (node (lf 1007675) (lf 7305604282303086018568) (lf 1007675) (lf 1007675))) (node (node (lf 14295408773) (lf 12482723851) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957909034) (lf 11543347244) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832803997) (lf 1117021358502264918) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 828747003226963980) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 16644104312) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 1117009263874179124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643271) (lf 1103475377126588436) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522869) (lf 7674737328758622568468) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 7305703376888051138596) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 954857684640038952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 123157785346106) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 134705745166440) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 1105960) (lf 8560199074089963962416) (lf 1302673)) (node (lf 11745452199) (lf 6711590952) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 1008926169741606988) (lf 52232641470535) (lf 52232641470535)) (node (lf 17248936159) (lf 8560036922513145774088) (lf 17248936159) (lf 17248936159))) (node (node (lf 12349259924) (lf 123154631229516) (lf 12349259924) (lf 12349259924)) (node (lf 12685107357) (lf 8634085127377715462188) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 128657893703776) (lf 14967070879) (lf 14967070879)) (node (lf 3293467) (lf 7453232280287582666764) (lf 3293467) (lf 3293467))) (node (node (lf 1297089473536049180) (lf 774704901304713244) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1630279) (lf 16643981364) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 1103509462121775126) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375425) (lf 7231862349700968775702) (lf 3375425) (lf 3375425)))) (node (node (node (lf 188423) (lf 3473785) (lf 828755801064947750) (lf 188423)) (node (lf 26941055131685) (lf 6711312424) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 12885721152) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 1044943973456347206) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 116557292929076) (lf 1044957171689521246) (lf 11879456905)) (node (lf 105564995961004) (lf 94561624293420) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825608357357961290) (lf 116554944135252) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018049) (lf 7453376393276635529224) (lf 17249018049) (lf 17249018049))) (node (node (lf 120409073868947) (lf 1053958868151468043) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 442420) (lf 12819325103) (lf 12819325103)) (node (lf 1859683) (lf 1103466580228128776) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 8560199054298754662412) (lf 3162407) (lf 3162407))) (node (node (lf 12013887651) (lf 954848888547098652) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614661) (lf 116553870311478) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638249672) (lf 1103490771363348516) (lf 15638249672) (lf 15638249672)) (node (lf 3342663) (lf 7453340372176197894166) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 7305676349792728727578) (lf 286731)) (node (lf 56628540203047) (lf 8043735265026314502172) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 1117012562409111606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1062978719843958954) (lf 1103509463195516966) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 352267) (lf 85771235721244) (lf 7453376409769309945894) (lf 352267)) (node (lf 130303739125901) (lf 1053944574500093992) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839151171) (lf 13422592086) (lf 5839151171) (lf 5839151171)) (node (lf 8121147497) (lf 7453151213295266594824) (lf 8121147497) (lf 8121147497))) (node (node (lf 1220629) (lf 123151745204235) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 109962706124844) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869853) (lf 1053962166686400598) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 7674512144379207122956) (lf 3293449) (lf 3293449))) (node (node (lf 846763051944411276) (lf 15033491552) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033746499) (lf 5771984948) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 738667312957390860) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 7674593213570546450452) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3506533) (lf 7010510435711887654948) (lf 1597579)) (node (lf 57727112241161) (lf 1035913683048103964) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 981886979388571706) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943847) (lf 1103489672657010736) (lf 16040943847) (lf 16040943847))) (node (node (lf 774698310208405636) (lf 105557411561483) (lf 7674755355251759988778) (lf 774698310208405636)) (node (lf 4228259887) (lf 6711509032) (lf 4228259887) (lf 4228259887)) (node (lf 121510330785941) (lf 16644636792) (lf 121510330785941) (lf 121510330785941)) (node (lf 1711434936395595868) (lf 828752500516749320) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 47832447049751) (lf 1008911876090232843) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916399583387) (lf 8634031084182186917932) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909938767) (lf 123159932829786) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227925) (lf 7453178237092054122508) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 85765396955164) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021381) (lf 704564) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777063) (lf 1103490770289606676) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522871) (lf 8781559987581718446100) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 8560081973902582349860) (lf 9463472261)) (node (lf 129204361732267) (lf 1035922479140667432) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449862223) (lf 136351925076026) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 1103490773108179006) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 94561624227851) (lf 8781587024572645507120) (lf 1433739)) (node (lf 16040452263) (lf 1053962166686400552) (lf 16040452263) (lf 16040452263)) (node (lf 8120885333) (lf 1117012562409111628) (lf 8120885333) (lf 8120885333)) (node (lf 16577847487) (lf 7674611221371986198536) (lf 16577847487) (lf 16577847487))) (node (node (lf 50031738724379) (lf 1105996) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1116987273641754668) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 1117021358502264932) (lf 794719) (lf 794719)) (node (lf 3440925) (lf 8781415867995595816972) (lf 3440925) (lf 3440925))) (node (node (lf 2885984291) (lf 774704904525938716) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 12482723894) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 909811795379175450) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 6494001593950499291158) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3375485) (lf 7305703377987562766374) (lf 1237127)) (node (lf 59926403964965) (lf 102258474139688) (lf 59926403964965) (lf 59926403964965)) (node (lf 184724396580942) (lf 136352327729216) (lf 184724396580942) (lf 184724396580942)) (node (lf 958565) (lf 1103512764146368586) (lf 958565) (lf 958565))) (node (node (lf 1204243) (lf 119852807651339) (lf 7453376422963449479230) (lf 1204243)) (node (lf 1466419) (lf 954857684640104492) (lf 1466419) (lf 1466419)) (node (lf 122610379350219) (lf 8265123246295321624660) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195139) (lf 8560199052099731406856) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 1117009264881107028) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592305) (lf 1053944574500094004) (lf 4362592305) (lf 4362592305)) (node (lf 7181492323) (lf 134702523547656) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 7674521155976508391444) (lf 3309863) (lf 3309863))) (node (node (lf 55528894275619) (lf 85768618295324) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912455614601) (lf 622646) (lf 114912455614601) (lf 114912455614601)) (node (lf 59930564976683) (lf 1103496268921569316) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391821) (lf 8191264178321450680342) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 8781415875692177211418) (lf 548899)) (node (lf 88859811120685952352403462) (lf 116558702215196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509461699) (lf 1117015860944044086) (lf 129206509461699) (lf 129206509461699)) (node (lf 7315742797) (lf 134702523826218) (lf 7315742797) (lf 7315742797))) (node (node (lf 1400971) (lf 981870486713761803) (lf 8560199068592405823526) (lf 1400971)) (node (lf 130304007577741) (lf 105559827677224) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 119860190019674) (lf 14295916691) (lf 14295916691)) (node (lf 141303956185273) (lf 6051207670890045292552) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801122309) (lf 1105974) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512784544503578646) (lf 109962706321452) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241820749) (lf 1035951066443415638) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 5682272791614206427148) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 1106020) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624713411) (lf 126450682921012) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 1103489670241091596) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260721) (lf 7453277320681902964756) (lf 3260721) (lf 3260721)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7674593222366639472676) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 126454307012636) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939107644646129676) (lf 8265096210403906191418) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 1103509463866605616) (lf 16040943791) (lf 16040943791))) (node (node (lf 385035) (lf 9328754728) (lf 909828291610361904) (lf 385035)) (node (lf 7449468971) (lf 116554004594728) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653364884) (lf 1053958868151468108) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105533) (lf 7674584199774221926408) (lf 2105533) (lf 2105533))) (node (node (lf 84023517546408279781031942) (lf 116561655005191) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816351084699) (lf 1008900880974135340) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393488019486) (lf 128657491050586) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227927) (lf 6272631652368769122316) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 85767007567900) (lf 12819095703) (lf 12819095703)) (node (lf 11953940565911115702276) (lf 14630469684) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 131407143526599) (lf 1103472078725873686) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506491) (lf 6125012669280108625942) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 8560145024297365651492) (lf 10000375941)) (node (lf 129204361715875) (lf 3624304680) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966989007) (lf 954868680830386240) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 1044939575409836094) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 981879282806915083) (lf 909835988728627270) (lf 1695879)) (node (lf 35737416605737) (lf 15033172008) (lf 35737416605737) (lf 35737416605737)) (node (lf 189122443133012) (lf 1117015860944044108) (lf 189122443133012) (lf 189122443133012)) (node (lf 140753999085758) (lf 7674638242969750470664) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 85232590957989897410068490) (lf 116554004594699) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 136350985551916) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025212113) (lf 136355146301546) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211553) (lf 936849886958714892) (lf 3211553) (lf 3211553))) (node (node (lf 87650737709102135901454371) (lf 85767007666204) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 113812943986883) (lf 1116998268757737526) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500754985) (lf 1103475378200330276) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227973) (lf 8560036930209727168534) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188972292462395396) (lf 3473789) (lf 855785095410728998) (lf 1188972292462395396)) (node (lf 11068262641749675245580) (lf 116553870131240) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123159329751240) (lf 13422592076) (lf 123159329751240) (lf 123159329751240)) (node (lf 2007253) (lf 1103512766159634536) (lf 2007253) (lf 2007253))) (node (node (lf 1812127763) (lf 1105972) (lf 8560199085085080240196) (lf 1812127763)) (node (lf 3959873587) (lf 11543150636) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 9150566961834990714964) (lf 122610245066907) (lf 122610245066907)) (node (lf 3285391) (lf 8781587002582412951560) (lf 3285391) (lf 3285391))) (node (node (lf 1946378253) (lf 1138774) (lf 1946378253) (lf 1946378253)) (node (lf 141300197744825) (lf 105559827677236) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007331) (lf 909801899371872264) (lf 15504007331) (lf 15504007331)) (node (lf 3522857) (lf 7010456383720266088468) (lf 3522857) (lf 3522857))) (node (node (lf 55528894341157) (lf 8043618171436002656284) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595131529) (lf 116554944118838) (lf 128106595131529) (lf 128106595131529)) (node (lf 109412288176133265261609002) (lf 1103512761596231716) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3178833) (lf 6493992588950267789338) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 828753601236353050) (lf 155653)) (node (lf 94569074278532) (lf 13423050780) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044945627757707400) (lf 123151745466422) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307900137643) (lf 882796794684669990) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 9731907717) (lf 85765396856843) (lf 999900283486847014) (lf 9731907717)) (node (lf 97318390292645) (lf 128649974431784) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329702032) (lf 981901280421822548) (lf 123159329702032) (lf 123159329702032)) (node (lf 7986798679) (lf 7231754255613330292744) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 116557292929078) (lf 8191291228506517274698) (lf 14161191059)) (node (lf 1387137825643986964) (lf 11543167020) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253801626) (lf 1053958868151599188) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3449251) (lf 6272559594774731063308) (lf 3449251) (lf 3449251))) (node (node (lf 86322065875085) (lf 14630838362) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231151792) (lf 13422477364) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 55531981545509) (lf 1103503963624030216) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309867) (lf 6125057704176870785044) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335429) (lf 3318163) (lf 7453376403172240179226) (lf 1335429)) (node (lf 126455515504774) (lf 10469687324) (lf 126455515504774) (lf 126455515504774)) (node (lf 1053962173398212746) (lf 1117021358502264886) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 15906726061) (lf 909820591472197674) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887797112474035109892) (lf 85771235917852) (lf 7453277332776530870314) (lf 9887797112474035109892)) (node (lf 8707655931444491223180) (lf 13422477352) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933445) (lf 126457259802724) (lf 5704933445) (lf 5704933445)) (node (lf 1153058410180968632) (lf 7453160220494521352200) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 117108525670547) (lf 954865381221548043) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576115739) (lf 981879282807177260) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853149) (lf 136347495727190) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 6125012663782550487052) (lf 3211535) (lf 3211535))) (node (node (lf 516127) (lf 15436177510) (lf 516127) (lf 516127)) (node (lf 15235342531) (lf 1008922871206674484) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798886) (lf 1103509461450686476) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 7453367392674450538516) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3391851) (lf 828759099465662500) (lf 4630585349)) (node (lf 32438747504683) (lf 864785690750451752) (lf 32438747504683) (lf 32438747504683)) (node (lf 6376005711) (lf 981886980059775034) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 134703731900490) (lf 958547) (lf 958547))) (node (node (lf 9961593105864873558022) (lf 123151745089547) (lf 8191246178216592326704) (lf 9961593105864873558022)) (node (lf 11879702695) (lf 14227767336) (lf 11879702695) (lf 11879702695)) (node (lf 6376054855) (lf 128649974693964) (lf 6376054855) (lf 6376054855)) (node (lf 1941693) (lf 7305658325498614562824) (lf 1941693) (lf 1941693))) (node (node (lf 12416360585) (lf 119852807847947) (lf 12416360585) (lf 12416360585)) (node (lf 855786745484361882) (lf 8634058105779951190060) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321423) (lf 1117015860944076896) (lf 15101321423) (lf 15101321423)) (node (lf 3195163) (lf 8560027917512914272268) (lf 3195163) (lf 3195163))) (node (node (lf 6510092317) (lf 1053928081825529884) (lf 6510092317) (lf 6510092317)) (node (lf 109964384813188) (lf 136347495727156) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407143297191) (lf 1103486372377247766) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277119) (lf 6125057705276382412822) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 8560226089090658467876) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 116553870114856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972615) (lf 12885606464) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 1103496271203270726) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 102258474123275) (lf 1044946176573243466) (lf 9731940489)) (node (lf 106114751783085) (lf 15435874344) (lf 106114751783085) (lf 106114751783085)) (node (lf 51133398212635) (lf 15704342604) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105569) (lf 7674701293364533772296) (lf 2105569) (lf 2105569))) (node (node (lf 120409073885339) (lf 116557293060180) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575611) (lf 5771804724) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564942032) (lf 1103458883646619656) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359011) (lf 7453376395475658784780) (lf 3359011) (lf 3359011))) (node (node (lf 11476983971) (lf 10469408796) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 13422592054) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835915977) (lf 1103486373316771876) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227975) (lf 8191147084731138834454) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286727) (lf 3227993) (lf 828755800259641370) (lf 286727)) (node (lf 1368103) (lf 10469605404) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 704566) (lf 50033081294923) (lf 50033081294923)) (node (lf 1071986469458690250) (lf 909818392448942118) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1138699) (lf 837755296490422283) (lf 7674701309857208188966) (lf 1138699)) (node (lf 103915460059301) (lf 954865381221548072) (lf 103915460059301) (lf 103915460059301)) (node (lf 5704933443) (lf 14228717652) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 6051198663690790535176) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 9328836662) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461588500) (lf 7822284272944942678060) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321755) (lf 128657088397396) (lf 6510321755) (lf 6510321755)) (node (lf 3211529) (lf 7231790286609372577804) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230797) (lf 123154631262304) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 1638452) (lf 4765294659) (lf 4765294659)) (node (lf 107598678058756990325784612) (lf 1103463281961631756) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440941) (lf 6494001592850987663380) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3391845) (lf 6272640672762163413028) (lf 1597575)) (node (lf 57727112241189) (lf 1008892085149630492) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 1008916280176803898) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503516619794991923246) (lf 1103512761998884906) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95118293049477) (lf 10469212171) (lf 7453367404769078444074) (lf 95118293049477)) (node (lf 1433647) (lf 116553870311464) (lf 1433647) (lf 1433647)) (node (lf 5704818709) (lf 15436677222) (lf 5704818709) (lf 5704818709)) (node (lf 1007725) (lf 7453178234893030866952) (lf 1007725) (lf 1007725))) (node (node (lf 117108525670533) (lf 12483387450) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104751532957909018) (lf 8043735273822407524396) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 16643981398) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 7010456379322219577356) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 16643981323) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 123151745466420) (lf 1613893) (lf 1613893)) (node (lf 128108608643239) (lf 1103478675661520916) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359031) (lf 7674755343157132083220) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3211631) (lf 7453277329477995986980) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 981879282806915112) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 1053944574500438074) (lf 7449731147) (lf 7449731147)) (node (lf 1007715) (lf 127555697860712) (lf 1007715) (lf 1007715))) (node (node (lf 1433745) (lf 327691) (lf 8781560002974881234992) (lf 1433745)) (node (lf 12819226795) (lf 704552) (lf 12819226795) (lf 12819226795)) (node (lf 65427317907527) (lf 119853479051340) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248936127) (lf 6494019600652427411464) (lf 17248936127) (lf 17248936127))) (node (node (lf 12349259912) (lf 6711509003) (lf 12349259912) (lf 12349259912)) (node (lf 12953559213) (lf 123156845821996) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 136354475212896) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326235) (lf 7674593209172499939340) (lf 3326235) (lf 3326235))) (node (node (lf 158336117375006) (lf 774704902915325980) (lf 158336117375006) (lf 158336117375006)) (node (lf 47834057990211) (lf 954865381221548086) (lf 47834057990211) (lf 47834057990211)) (node (lf 8781695141208057757862) (lf 1044917585177280534) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408193) (lf 7453223278585886048278) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 3539321) (lf 7453250308979743342630) (lf 319495)) (node (lf 26941055131661) (lf 126450682724392) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 1116998268758032448) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 1103512763877933126) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 116553870114827) (lf 1071984267011932264) (lf 14026940553)) (node (lf 97318457409680) (lf 837764092583641132) (lf 97318457409680) (lf 97318457409680)) (node (lf 104576584825608357357961242) (lf 1053958868151484500) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248821441) (lf 7674737322161552801800) (lf 17248821441) (lf 17248821441))) (node (node (lf 6862900449933387776138) (lf 1053958870366240852) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 102259682132020) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 1103472077786349576) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 8781559983183671934988) (lf 3211559) (lf 3211559))) (node (node (lf 15235113123) (lf 85767678771228) (lf 15235113123) (lf 15235113123)) (node (lf 128106595147973) (lf 119852807847990) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093896) (lf 909817292534661156) (lf 136355080093896) (lf 136355080093896)) (node (lf 3162443) (lf 7453367393773962166294) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 7453250302382673575962) (lf 548875)) (node (lf 88858040197222780681601030) (lf 8265096193911231774748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 123152013983798) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071985919098699946) (lf 1044926381270302758) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 614411) (lf 954848888546885643) (lf 7674737338654227218470) (lf 614411)) (node (lf 103915728511141) (lf 12482723880) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107586627) (lf 128656283091030) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264583272) (lf 7674512142180183867400) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 29139004465171) (lf 123154631229494) (lf 29139004465171) (lf 29139004465171)) (node (lf 65425170161703) (lf 954873083708735532) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321749) (lf 14630469718) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 8191020978444014092300) (lf 3326217) (lf 3326217))) (node (node (lf 990878240020267148) (lf 15033171979) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644392003) (lf 119852807847988) (lf 6644392003) (lf 6644392003)) (node (lf 57731273482279) (lf 1103473177566429196) (lf 57731273482279) (lf 57731273482279)) (node (lf 3178801) (lf 8560036929110215540756) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3539301) (lf 7231871364596804927524) (lf 1335443)) (node (lf 26940786647049) (lf 1053928081826021404) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132458639373) (lf 102261292892218) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407411994831) (lf 1103490772168654896) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 774704907479523466) (lf 13422878760) (lf 8191264189316566958122) (lf 774704907479523466)) (node (lf 7449485359) (lf 128649974612008) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 981901273039798348) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105589) (lf 7010501413119470108680) (lf 2105589) (lf 2105589))) (node (node (lf 10256632915856606773254) (lf 12886007872) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276715) (lf 116559775957036) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909938719) (lf 1053962166686482522) (lf 52232909938719) (lf 52232909938719)) (node (lf 3277077) (lf 7674539165976971395084) (lf 3277077) (lf 3277077))) (node (node (lf 10671579287) (lf 85765531172892) (lf 10671579287) (lf 10671579287)) (node (lf 11953868503918561476612) (lf 136347495612468) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805324288199) (lf 1103492969312894996) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359035) (lf 8191291198819703324692) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 909828290805055524) (lf 10000343173)) (node (lf 102815948431523) (lf 1053936877918584872) (lf 102815948431523) (lf 102815948431523)) (node (lf 100949364644900102929465414) (lf 12885524544) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811059) (lf 909831586185822270) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 94563100622859) (lf 909831590682116158) (lf 1695883)) (node (lf 16040583343) (lf 14630469672) (lf 16040583343) (lf 16040583343)) (node (lf 8120967255) (lf 123152013983820) (lf 8120967255) (lf 8120967255)) (node (lf 16577716415) (lf 828759097586614280) (lf 16577716415) (lf 16577716415))) (node (node (lf 85231410240267290920763402) (lf 622603) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 126455380754476) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338129) (lf 16643981412) (lf 6510338129) (lf 6510338129)) (node (lf 3490077) (lf 7453277316283856453644) (lf 3490077) (lf 3490077))) (node (node (lf 6644080675) (lf 8633850931400998748188) (lf 6644080675) (lf 6644080675)) (node (lf 12027736550504384708614) (lf 105558217064502) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 1103509462390210586) (lf 1908841) (lf 1908841)) (node (lf 3457347) (lf 828753600967917590) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1368199) (lf 3391869) (lf 7453277330577507614758) (lf 1368199)) (node (lf 59926403964941) (lf 105557411676200) (lf 59926403964941) (lf 59926403964941)) (node (lf 184724396580940) (lf 116561655005260) (lf 184724396580940) (lf 184724396580940)) (node (lf 958549) (lf 1103509466014089296) (lf 958549) (lf 958549))) (node (node (lf 1543675923) (lf 119856096297012) (lf 7674755366246876266558) (lf 1543675923)) (node (lf 3691421747) (lf 94563771777068) (lf 3691421747) (lf 3691421747)) (node (lf 122610379350171) (lf 981901273710936148) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227907) (lf 8781559980984648679432) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539877081226) (lf 119856096297046) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 12482723892) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024067) (lf 1103486371437723656) (lf 6913024067) (lf 6913024067)) (node (lf 3326247) (lf 6051225691885624573972) (lf 3326247) (lf 3326247))) (node (node (lf 29140078370853) (lf 10469425180) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147913) (lf 136347495530550) (lf 128106595147913) (lf 128106595147913)) (node (lf 61030076604459) (lf 1103503965503078436) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457357) (lf 8560199059796312801302) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 7453277323980437848090) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 9150539909450900865052) (lf 127005338427555) (lf 127005338427555)) (node (lf 129207314800843) (lf 126450683117622) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742765) (lf 1103486373719425066) (lf 7315742765) (lf 7315742765))) (node (node (lf 1663115) (lf 981870490002604060) (lf 8781559997477323096102) (lf 1663115)) (node (lf 103915460010125) (lf 12885426216) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 1053962172994764890) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284712) (lf 6124994647185017716744) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182836931262867980292) (lf 442379) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437512780695877238806) (lf 1053952275511066668) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820701) (lf 1053965465221333078) (lf 6241820701) (lf 6241820701)) (node (lf 3260685) (lf 7231799293808627335180) (lf 3260685) (lf 3260685))) (node (node (lf 990895282651824268) (lf 819211) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14161584323) (lf 622644) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 1103490769752735756) (lf 56631493189671) (lf 56631493189671)) (node (lf 3309873) (lf 7674638249566820237332) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3228009) (lf 8560036937906308562980) (lf 1089541)) (node (lf 10920940892388331929636) (lf 128653330300956) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 100344827939109294114897932) (lf 954865382295502906) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911055) (lf 1103512762401538096) (lf 16040911055) (lf 16040911055))) (node (node (lf 647179) (lf 116557292929064) (lf 1044936280431722544) (lf 647179)) (node (lf 4228243495) (lf 981901273039798312) (lf 4228243495) (lf 4228243495)) (node (lf 1098995421161226388) (lf 14227767372) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007277) (lf 8560027915313891016712) (lf 2007277) (lf 2007277))) (node (node (lf 86871553228934) (lf 1638535) (lf 86871553228934) (lf 86871553228934)) (node (lf 855787295844221098) (lf 94564711579692) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913148743045081579550) (lf 9150639022727563657306) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277079) (lf 6493992581253686394892) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 954848888546983964) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 123152013983796) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526567) (lf 1103473178237517846) (lf 131407143526567) (lf 131407143526567)) (node (lf 3522875) (lf 828747003898052630) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 7305793448880598712356) (lf 11074117765)) (node (lf 129205167022243) (lf 102258474123304) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040730831) (lf 116561118134336) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 1103496271069052996) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 1008900880973791243) (lf 1044943977549987910) (lf 1433759)) (node (lf 11215908654132681343016) (lf 1117015860944044072) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 189124053745748) (lf 128649974808652) (lf 189124053745748) (lf 189124053745748)) (node (lf 140753998954686) (lf 8560081958509419560968) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 102815008792731) (lf 116557561380948) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893667069982) (lf 102258474139700) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 141302345490641) (lf 134699302215688) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244321) (lf 1044936278015803404) (lf 3244321) (lf 3244321))) (node (node (lf 11208532131) (lf 954848888547082268) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 13422395446) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738601) (lf 1103478676735262756) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260741) (lf 7453250300183650320406) (lf 3260741) (lf 3260741)))) (node (node (node (lf 145136138895364) (lf 3506557) (lf 882806693175001126) (lf 145136138895364)) (node (lf 11068532859376786292772) (lf 5771804712) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1008921229322158224) (lf 128656283091020) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 1071984262918291560) (lf 2023543) (lf 2023543))) (node (node (lf 5570256915) (lf 425995) (lf 8560289157077627813956) (lf 5570256915)) (node (lf 12550824099) (lf 1116987273641361452) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 1008922871475208276) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 5534689831825006821388) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 1008926169741606923) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171377) (lf 1035933474257109044) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772442819) (lf 1103492968507588616) (lf 15772442819) (lf 15772442819)) (node (lf 3162411) (lf 7231817312605183361044) (lf 3162411) (lf 3162411))) (node (node (lf 88253503491431971867082756) (lf 900825489059872796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107132035209) (lf 1035944469373550646) (lf 128107132035209) (lf 128107132035209)) (node (lf 109412288167125515646877738) (lf 1103475378334548006) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3211601) (lf 7231862351899992031258) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 7453232287984164061210) (lf 286725)) (node (lf 11074289796) (lf 1008892084881031196) (lf 11074289796) (lf 11074289796)) (node (lf 1044949476249747592) (lf 6711590966) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407411962059) (lf 1103490771497566246) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 13490004101) (lf 85771235524636) (lf 1044936279760633894) (lf 13490004101)) (node (lf 103915728511147) (lf 442408) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 116561655136340) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 7305541231908302716936) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 116553870131211) (lf 8781587038866296668234) (lf 10403111059)) (node (lf 1387172460461703204) (lf 1116987273641377836) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 990912328639266970) (lf 14227898452) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3547567) (lf 6493920523659648335884) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186389) (lf 14630469643) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231119024) (lf 123158724870196) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731139018789) (lf 1103509461182251016) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326251) (lf 6493992585651732906004) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597573) (lf 3342687) (lf 7674755346455666966554) (lf 1597573)) (node (lf 1035923583015338118) (lf 981870487385358364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173196812426) (lf 16643981366) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906717868) (lf 1103503965905731626) (lf 15906717868) (lf 15906717868))) (node (node (lf 9887797121270128132100) (lf 1053928081825431563) (lf 909828291207708714) (lf 9887797121270128132100)) (node (lf 8707709976289488486540) (lf 13422592040) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 46734814781461) (lf 128656283091044) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007723) (lf 7674521149379438624776) (lf 1007723) (lf 1007723))) (node (node (lf 10537312389) (lf 981886979388424203) (lf 10537312389) (lf 10537312389)) (node (lf 34638576050203) (lf 94564711497772) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 15435874390) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 6272586616372495335436) (lf 3244303) (lf 3244303))) (node (node (lf 778271) (lf 15704342539) (lf 778271) (lf 778271)) (node (lf 14161633475) (lf 116554944118836) (lf 14161633475) (lf 14161633475)) (node (lf 108203214755541699262988326) (lf 1044912087619141644) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473717) (lf 7674728321559367811092) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3441003) (lf 7010555471708161441828) (lf 1409392645)) (node (lf 58827831877675) (lf 109962705862696) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 8634058113476532584506) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 111063023444042) (lf 1007735) (lf 1007735))) (node (node (lf 1187979) (lf 6711214091) (lf 7674755358550294872112) (lf 1187979)) (node (lf 12819243183) (lf 1117009263874179112) (lf 12819243183) (lf 12819243183)) (node (lf 6376054807) (lf 704588) (lf 6376054807) (lf 6376054807)) (node (lf 1810621) (lf 7453232278088559411208) (lf 1810621) (lf 1810621))) (node (node (lf 101165137297544) (lf 119856096297036) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953559227) (lf 119858310889516) (lf 12953559227) (lf 12953559227)) (node (lf 15101321375) (lf 126458870415456) (lf 15101321375) (lf 15101321375)) (node (lf 3244315) (lf 6272640659568023879692) (lf 3244315) (lf 3244315))) (node (node (lf 158333969612828) (lf 10469310492) (lf 158333969612828) (lf 158333969612828)) (node (lf 116561454579844) (lf 15435874356) (lf 116561454579844) (lf 116561454579844)) (node (lf 135805189808295) (lf 1103489670912180246) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309887) (lf 6272631657866327261206) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 8560289139485441769508) (lf 7231862348606289805445)) (node (lf 8633913991695749628042) (lf 119852807651368) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 123158187999296) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 1103503967784779846) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 105557411659787) (lf 1071967774337515594) (lf 11879456909)) (node (lf 106114751766673) (lf 15704342568) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 16643981388) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105537) (lf 7453367386077380771848) (lf 2105537) (lf 2105537))) (node (node (lf 102815008776339) (lf 116554944118795) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575599) (lf 6711328820) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668560) (lf 1103463281693196296) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195173) (lf 7674755338759085572108) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 1116978477548339228) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177416278150) (lf 128656283090998) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136355080093896) (lf 1103489671851704356) (lf 136355080093896) (lf 136355080093896)) (node (lf 3260743) (lf 909828289865531414) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3277145) (lf 7010528444612839030810) (lf 548871)) (node (lf 56628003282983) (lf 1116978477548535836) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829174317131) (lf 136347495612470) (lf 58829174317131) (lf 58829174317131)) (node (lf 1071986469458690218) (lf 1103496269055787046) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 106507) (lf 864776894657298443) (lf 7453367402570055188518) (lf 106507)) (node (lf 95119232770189) (lf 102260353220648) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 1117009269243183188) (lf 5704933395) (lf 5704933395)) (node (lf 2023655) (lf 6124985639985762959368) (lf 2023655) (lf 2023655))) (node (node (lf 14161240211) (lf 119852807667723) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 864785693166534700) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869909) (lf 136353669906516) (lf 6241869909) (lf 6241869909)) (node (lf 3227913) (lf 7305577262904345001996) (lf 3227913) (lf 3227913))) (node (node (lf 103914386137229) (lf 1053965465221333003) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033730115) (lf 136352864600116) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076771388835266596) (lf 666609718919331852) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 828753600833699860) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3424613) (lf 6494001601647080685604) (lf 1204363)) (node (lf 26940786663433) (lf 8634085118581622439964) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 13423296570) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648378493358686254) (lf 134702523875376) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 6346382602072256233604) (lf 10470121500) (lf 8560172049193664806954) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 119852807847976) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726246480931749908) (lf 15705112682) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007709) (lf 6125057697579801018376) (lf 1007709) (lf 1007709))) (node (node (lf 954848892909928580) (lf 954868679756480523) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104749883086422042) (lf 954857685714108460) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690034775) (lf 1008926170010091610) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 7231817308207136849932) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 16644137080) (lf 4228112407) (lf 4228112407)) (node (lf 46734412128323) (lf 6711590964) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805726957799) (lf 134702523645972) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408183) (lf 8191264177221939052564) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3244399) (lf 7674638258362913259556) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 1008900880973791272) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 12483067962) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 134706147819630) (lf 1007699) (lf 1007699))) (node (node (lf 1695889) (lf 1138728) (lf 8191291214212866113584) (lf 1695889)) (node (lf 16040452267) (lf 1008926169741606952) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 1053962166686400588) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248805055) (lf 7010528434717234380808) (lf 17248805055) (lf 17248805055))) (node (node (lf 12349243528) (lf 9328951372) (lf 12349243528) (lf 12349243528)) (node (lf 12953559197) (lf 1053936877919043628) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 15435874404) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 7305676342096147333132) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 7822194192156302082076) (lf 1335331) (lf 1335331)) (node (lf 56630151012419) (lf 1008908577555300406) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076843046387410583718) (lf 765696606900404250) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440961) (lf 7674584207470803320854) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 3187075) (lf 7674611237864660615206) (lf 581639)) (node (lf 59926672416811) (lf 426024) (lf 59926672416811) (lf 59926672416811)) (node (lf 1513262256791076940) (lf 126456722931776) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1108019663920054450) (lf 1103509465611436106) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14027202705) (lf 116557561364532) (lf 7453367415764194721854) (lf 14027202705)) (node (lf 105564995960976) (lf 864785690750517292) (lf 105564995960976) (lf 105564995960976)) (node (lf 104576584825608357357895706) (lf 14227783764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 7674755336560062316552) (lf 3162371) (lf 3162371))) (node (node (lf 8043492070650799079562) (lf 14228185172) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864796144299262110) (lf 954865381221548084) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181475939) (lf 1103473177297993736) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 5682272796012252938260) (lf 3227943) (lf 3227943))) (node (node (lf 8338730055520019054755) (lf 981870486713974812) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 110514274869385) (lf 123151745384502) (lf 110514274869385) (lf 110514274869385)) (node (lf 16644907208) (lf 1103492970386636836) (lf 16644907208) (lf 16644907208)) (node (lf 3195211) (lf 7674728322658879438870) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 7674611231267590848538) (lf 286739)) (node (lf 88859811084653856798556166) (lf 954848889621086236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 1035951066443415606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 1103512761730449446) (lf 1941613) (lf 1941613))) (node (node (lf 1155211) (lf 954848892238331932) (lf 7674755353052736733222) (lf 1155211)) (node (lf 97318390243469) (lf 109964048203816) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 1638486) (lf 14698586323) (lf 14698586323)) (node (lf 141303956299961) (lf 8559955857719852957704) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 46732801122323) (lf 6711328779) (lf 46732801122323) (lf 46732801122323)) (node (lf 65424633159703) (lf 109962706206764) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321741) (lf 1117012562409111638) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 8559955859918876213260) (lf 3178765) (lf 3178765))) (node (node (lf 990895282651873428) (lf 15033524320) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97322144410151951708749891) (lf 123151745384500) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029942616135) (lf 765688910721662988) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211569) (lf 7453250299084138692628) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3359079) (lf 7305658340891777351716) (lf 1597587)) (node (lf 57727649128485) (lf 10469802012) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947140) (lf 12482871354) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407411994799) (lf 1103492971191943216) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 774704907278172292) (lf 13422911528) (lf 8560199070791429079082) (lf 774704907278172292)) (node (lf 3154468903) (lf 622632) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 1008922871206674508) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105581) (lf 7305649318299359805448) (lf 2105581) (lf 2105581))) (node (node (lf 10256777031044682629126) (lf 12885426187) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276699) (lf 9150539918246993887276) (lf 105015911276699) (lf 105015911276699)) (node (lf 105784551419033653416149022) (lf 14630551642) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162391) (lf 8559982881516640485388) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 864776894657396764) (lf 12819095707) (lf 12819095707)) (node (lf 11953940561512599404548) (lf 1008926169741606964) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 135805324288167) (lf 1103509461987557396) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391803) (lf 8781587009179482718228) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 1044936279626416164) (lf 11074084997)) (node (lf 129204227498147) (lf 11543085096) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 1116998268757835840) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 909831586588475454) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 94567328743468) (lf 909834889216999492) (lf 1302663)) (node (lf 1450033) (lf 123152013983784) (lf 1450033) (lf 1450033)) (node (lf 8120967253) (lf 1053965465221333068) (lf 8120967253) (lf 8120967253)) (node (lf 16040845503) (lf 7305703361494888349704) (lf 16040845503) (lf 16040845503))) (node (node (lf 85232590831888008332066826) (lf 1138764) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211743) (lf 128654404042796) (lf 35738356211743) (lf 35738356211743)) (node (lf 794717) (lf 128658296356966) (lf 794717) (lf 794717)) (node (lf 3522845) (lf 882806691430170636) (lf 3522845) (lf 3522845))) (node (node (lf 2886000675) (lf 94568469331996) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504854511622) (lf 105559827677238) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66527500755045) (lf 1103473179177041956) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178821) (lf 7453232285785140805654) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 3416479) (lf 7674638259462424887334) (lf 1630343)) (node (lf 26941055082509) (lf 13422215208) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 13422477388) (lf 123709085573321) (lf 123709085573321)) (node (lf 958517) (lf 1044949471014486096) (lf 958517) (lf 958517))) (node (node (lf 1812111379) (lf 123154631229492) (lf 8560199081786545356862) (lf 1812111379)) (node (lf 3959857203) (lf 981879282806980652) (lf 3959857203) (lf 3959857203)) (node (lf 121510733439131) (lf 8634058127770183745620) (lf 121510733439131) (lf 121510733439131)) (node (lf 3252619) (lf 8191291192222633558024) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 9328951382) (lf 1286173) (lf 1286173)) (node (lf 106115691421881) (lf 105558217064500) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913024035) (lf 1103489669972656136) (lf 6913024035) (lf 6913024035)) (node (lf 3408169) (lf 6125012668180596998164) (lf 3408169) (lf 3408169))) (node (node (lf 55528357437477) (lf 1116978477548355612) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107132035269) (lf 981901273039798326) (lf 128107132035269) (lf 128107132035269)) (node (lf 58830516477995) (lf 1103509463061299236) (lf 58830516477995) (lf 58830516477995)) (node (lf 3490125) (lf 8781559988681230073878) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 909828290133966874) (lf 1106053)) (node (lf 95668720124038) (lf 981870486714236956) (lf 95668720124038) (lf 95668720124038)) (node (lf 129207314768067) (lf 819254) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315693645) (lf 1103489672254357546) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 1008892084880637963) (lf 8191291208715307974694) (lf 1155085)) (node (lf 130303739076749) (lf 1116998268757737512) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 14631370842) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812360888) (lf 6272568599774962565128) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182981046450943836164) (lf 1138742) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 13423181868) (lf 16711688377) (lf 16711688377)) (node (lf 6241755165) (lf 15033172054) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 7453160222693544607756) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 1138788) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 136347495530548) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780423) (lf 909804098395127820) (lf 65428391780423) (lf 65428391780423)) (node (lf 3326257) (lf 8560081965106489327636) (lf 3326257) (lf 3326257)))) (node (node (node (lf 872488965) (lf 3309929) (lf 7010528450110397169700) (lf 872488965)) (node (lf 10920940888539839889416) (lf 136349911810076) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1695823) (lf 116560715481146) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 134703329247300) (lf 16040911023) (lf 16040911023))) (node (node (lf 385055) (lf 116553870016523) (lf 7453340386469849055280) (lf 385055)) (node (lf 7449468967) (lf 1008922871206674472) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 1117009263874179148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 6272640657369000624136) (lf 2007261) (lf 2007261))) (node (node (lf 10134659209) (lf 116553870311435) (lf 10134659209) (lf 10134659209)) (node (lf 855787295844221082) (lf 1053936877918928940) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195727) (lf 136354072559706) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 7010501415318493364236) (lf 3293463) (lf 3293463))) (node (node (lf 14966841503) (lf 981870486713860124) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 15033172020) (lf 117111478853765) (lf 117111478853765)) (node (lf 127008828350631) (lf 1103475377260806166) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162431) (lf 7010456384819777716246) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221601413) (lf 3539315) (lf 7674737337554715590692) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 105557411659816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 9150539929242110165056) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 1103509465208782916) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 11543085067) (lf 1071965575314260038) (lf 1695903)) (node (lf 1369121227842879528) (lf 128649974808616) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 189124053827670) (lf 819276) (lf 189124053827670) (lf 189124053827670)) (node (lf 140753462083774) (lf 909828288926007304) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 120407194837147) (lf 981901273039798283) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732412989545260630046) (lf 105557411676212) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1153045214564942032) (lf 134700107522068) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277089) (lf 7453340366678639755276) (lf 3277089) (lf 3277089))) (node (node (lf 11476967587) (lf 1008892084880834588) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 116561655005238) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361843598311524) (lf 792723702625468452) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3342661) (lf 7305703369191469744150) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188972292462395396) (lf 3539325) (lf 891813892429758502) (lf 1188972292462395396)) (node (lf 11068532859376786292748) (lf 123151745204264) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912791167120) (lf 1638476) (lf 114912791167120) (lf 114912791167120)) (node (lf 8121147495) (lf 5460866824533992112136) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 1138740) (lf 8781695121958818873412) (lf 10134659219)) (node (lf 12550824083) (lf 1008900880973873196) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 8634085149367948017748) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 5682263784414951669772) (lf 3318163) (lf 3318163))) (node (node (lf 1946329101) (lf 119853479051275) (lf 1946329101) (lf 1946329101)) (node (lf 869299194305118384) (lf 12885426228) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772442787) (lf 909801899774525448) (lf 15772442787) (lf 15772442787)) (node (lf 3195179) (lf 7305604288900155785236) (lf 3195179) (lf 3195179))) (node (node (lf 88255274378863047984037892) (lf 864776895462899740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044949476249747652) (lf 14227767350) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407546245323) (lf 1103478676869480486) (lf 131407546245323) (lf 131407546245323)) (node (lf 3244369) (lf 7453223280784909303834) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p39013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a768ed80a2a5370a5c8c9472d8e5a031294cc26905d94a5e0348136a52b03fc09752938196037417652918bea105a947c355038d035e06e80d7043d4a3690787fe8def01a437b528b8e4603128d5d1ab042d216e43b885b0cb14a26430873b24994a1e034822b008601ea942d20f0f314a0e2a7847ca50313440e4527f845e0ac43b9527d80d2011403e527b86e60b8a93cc55508e546e61b882ee8ee701a48f588250ee6085400b8007237147ae03487130e7e47aa93bc17703911f1642887c4a37b03148de81cca4eb0dc4939c26905d147368e682e8a4e30a5c178526f81f606a4049832706260554926926da3c21d1a8e2c38d0886007406291c50de549ae4128784a4d315542229258a4cf1fec23947db90c21f6a932c1df054d1fae3e487eaa4c70de417751dba3b60312930c05d24bf0a3c92ec1df0401496e39280c4a27b031489e846ea4b30314239913da27a1c8a92bc0e705d149560bb81c6a4a748440e3525180d2028c03e924fa41e1c6a926c0fb026909261938248a4971434248852f09d948a603a9228a49303749205247812609223dbc8770f6d49168f0875ca48721443c1524181960bba91fc8050f921c821f0c07708b20e641f0523d8f0a209438f523b81ce0a5c1745239858a0bba91bc26905c148d604b80e7052e47f2919c29705d948c6162821ea45f1a54916c6b310ca21dc43a522b8f4e1de642b8778a4530b148d0481590ee2052913c6830d2a0c64118837490cf21a443352258e5603128fdc67705ee0c223dac1d723f646a2384c3750e121ed2911c2f7060d48862eb911ca43f1cc4438870ca43b1174071521b81ca1f92904c67705ee482290cc24b242f03148e2877ea42b21bc3be521390c21dba908c75d241f2184387520180da08bc900520d86e20b8a905c06b018a477c09d5209860e463c196520791021ed2902c09d0849480e33b8307232e1a528f2c77f23ca0b7a900c04100f51c664388718a3ff469c16f51258cb21acc8928858a35f19648d7882aa3fb017405751fb84961db48fcc8710efd47de03691eca3b71c8c43787168fcb025c02980ae8e07014c02a819a8dff1fac06287030e591bc63b587730de21bfc38587e923b51c9e39380c48def031439187270de21bdc38587e523b7476c03f51f5818a0f4c39391f390c21f928f8c773104a1fa28f7c79d05bd47b60eb8216a3d701ec0028134a3d3015c8a551e781460b7438c91e590e21e5a8f1c09d08ae038a37dc6fb01894786430873aa3bf1cec43087268df71bec39451dd87e617223cec6ff0f39476e00483d2a3b321bc39b51d783f22bea8eac06b0086469603d80c5234a1c2a8e9c2d123a301d410f51cf90a21d228e6c371038d1cf63f087588df71bec39e81348163025c05851b5a36a1daa8e5c1a902694726437876aa38f21c43a247e190de1f828e2c8710e49470e37891c18eb207228dfc371087e071c06291bda34a1d620b8c09902e146ee39e88510ee146e609a807b236f1cdc8dac86f0e1546ce3ad91b190e21cc28d7c88110b1082e04d820aa2a702748a951ad8dfe1dca422c877108946ae3b980c50dfe1caa105c2cd04c5080e1018025041505d604c8174a353075c10a4175820e05d28d3c0c50f2a46964378722a34701d416891a183ba087a8cfc07707320f9289ac059226921ce43986b2a33b03ac17647b3813205d2383c7070f65463e8c787b4a337079c0f4866ea33319e42f2869c860b044c0f88304a32f21943d1c8770f451c1643387050f9e0dd28cac2d706e91f2e8ab803a8e131c243e5519380ba08123d6c8810f5946460948196a31f22043d0515986121e9635991590f49463617a82110631217642e86589027204c440874ea3171a2c36d518980c208128c3c81b10521eea8c2c8811025460e19f834105fa09828c0c8690f49160601a80370b0145fe0f682cf04c145f61a786c8a2f70b3412f44858596098223dc47b019e12128bcc1e103be0d0a8bbc33f0686026c0ef82cd04c145d60ef828d04bd44e61d09138a2e7027422f83a1085145c616f876b10de1e528b7c349068545b606580cf0a9945ae23281bd0a991efe43787bea2d31b9c8b3c34d0d91459603b83e0a2c700240028001088613241e881370fce4586428873ca2bf0f8c2dac5ab0b6a19ba8aec1bd0279036e06a80db0075456e359882f22b321a443c515783c2078c337515580ee117c1f0515388c210a28a8c0770d3a1a341f4514f88d2038a8a6c10509411a9637586a4903f21bc40f514b80e20ff404551498cf21a928a3c6790d161a828a2c45b0905450e03880eb0115450603883fb011544fe23787e1227b21bc3fd513b8d161a3c2f35139813a117c210455d8aba156c3645131813a0e6c898513788b201dc1f5839907c544d603880ed07f2022a899c07108b20fcc1f1513188ae1082897c45907e60f82896c6b306ea21d443b87cca257144435484110c3644a627591278d66204c892c88110e5448e3009121859e098a88fc1e504bd447633886950b16446e432882d90ee20b288cc6b30f1e215c43d51178d52144420884f0a22b1714113511388ee11e40715111821e05ba887d10f1a02134c68f510f89aa135c677510d8932126c01d510b8d560bec1aa832a844f0794165822697c71434354852f092213aa5f0cbe109aa2f8a884c2110479) (ReplayFast.packedGroup 6 0x3140ca901d20ea429404881ab064e0af40eb824f0f0a20943a590bb070e05047cd4387812203dc0bc8154832b06540628387202a41b476881ab06e61e3c7cb8141214d48462ac92108f2f15f401d478f82f2494c900477f8f4e1cee42b878e870f0654062873b070e3ab49858f810282407a1c3c1d701260acc1939307049e1dfc4388797255a05041c3927aa55b0acc956473b8566401c0d5832706e61cec7c8814121014c2e11782b324024c2638788610f3249ea983c2b303ae03dc0bc8744a55b3a4c117927a8e7705e439b81c6832b03140ca814321750656062873b255a4c1a0c9c1950d8e064a983c143214d4c0e0bd81791e214bfe0498327049e1e14412871f0e8a00140515237856648da956d2ad25f7050c80f52ad83ae0acc956874501ee4bde0a1813f1f414ab60a1813f02f23e8291bc37305b91d1604981ab064e4bec0aa473b8286420239bc0930ebe1d6c42888710f061d1495640c5818a1cdc84590bf204242ac7f582b10122075c39d8f5f04da05ec1258785104a1c7c05180471f4643de0a290d48e77014c072902103ae03ec0d48091056201b403892b304961e04430873b246e08c404590f707ea04dc26490f2a567014c07292f2a46f075c15892fe8e6f1cdc80e9075214a3f840488327057a075c97b47378e6e48dc95990151fba3d441b9817b260306ac8fe9245038d4ace159809303ae4acc7e08f1f03560c9c136824f0f0a209438f874b02f6028c0028154a567075c04982b3035e0c4c9808f3304da092c9598780a603075c04982b3064e4bde127924d8f02218439d91fca46f0acc83690071fae3d2c04981ab064e03ec136824d0f0a20943a5817b02a91f962278749a12e0fcc84947378e92493480a8fdd0356039415991fd0e6e21bc3ac879506e6071c0bb92370fc949369268fc1062606bc0eb82b306e64bdc959c8612566407a97bc09301ca1d743c081c7049605dc13487e4a56701b439d92f1251305147c0524d83ae024c1598327049e1e043bf886110e21cec3ad81ab23fa3f9c1b981c702f205147b851fd835601b4189924c8e93401c836832701ca0acc3a481770fca47f4134877f10e21e5c1b982e08e933f5c07d81ab064e024c0aa874510e21d6c96640c5818a1d2484590bf204242ac7718feb2566075c048822f05624a240eb822f056201b472b8e5502ee4bdc04152fd87320f1297bc0fb03520244385870f10de218439b877d0eba4a5c12581c904de2f8c2869126a5e7025c13480b2a567075c048822f05621f040bb9289a5fe025c134826b256641623e0c0fb0352024403681570e8e218438780828edf024497e4749818a1dbc83a906d200e3f5c1598093064e06ac07d874902aa0dcc0bc8f9125121dfc43887c106b54a2602d80930566093c12681cf03a609a41009038a3fb024c04b824f049a074c13491fd20711c963c0877f10c221c439d8725260604da3a4c32701260acc3a488510f06093c12681cf03a609a48c990388edf0af43b783131f823f847528fdd012208bc19381d7049e1dfc438879724f51dbe15e876f1d5a40747e0822f25e51dbe15e809103564c2c0d582bd260e4292062d301018a1dbc83a906d1d8e401c7a582b301260c9c01f826d049a1e14412871f02f6028a3dac2b305c11dbe18992f71f81031698087b5260202440d580c520ea41b47638fd71e960acc193806904da09349448780818b06ac048806d057a4c2476c90a51fc23d5419381d701f600fc12787810efe218443886f50ede1c9400e821b018a4c3e1c583cf0b2610fc986d0c307d301dc1f45309857a06ac048930926170c9c0eb824f0efe21c43e0835ea6130af40d593079fba3b441178772a60b47843e153038a660312980d08b217e40848558ee31ebe0ac404881d7045e09b497fd1e504951ed68038ead203a3ccc80a806d057a08bc047826d0f694bf60ad92fba486093a97cc3490681490e9218748a5ef024415e83131fc23a947ee8f1f045e0c9c0eb826d23ca093a3e3c8250f8d0e0635c86c707014bd615e81ab064e46a41af876f10c21f0a1c3d0bb045e3b7a1bfc3870d760dfa979c1af0ee51fc63e487f0a5bb21bc3a151c3811e09dc02480a2843f01d401a821e8e47025496e855923861c8a978c0f502694bbe15492ed81ce0bba975c037078d4ba60fc911ca34301d48d052e783ba0b4c8e852e580720f1a971c1dd040d4b860ee8204a42f485c12751218136448296fc07100ae022a272c4e909ca4492394c72901894b7622080c4a4df01b493752db81d600ac01292d987ea022a96bc0ef08b2038a96ac0ef25a7116c07151dba3b6029a968c2c905dd1cd64288734a59f09a416f52cd86e6071a965c0932415133626684cb22494b263f0870a8dff01a404a86ff253d109604e8424a58f0fdc23f52c5a48a0732961c2b723514b0628f9124a57f03bc95d52bd8fc61fbe43887eea577026c16180e280ff01a4062872310de1c2c03f800723554ae603492b8a3bf03148ef8136a57301f400483d08853027421452b780ea0b140715211810648440e652b5819e038417652b380ba02da4fec37313f94ac61898772a55f0c4c90552ad849e005c0aa52ab8d124492212c45708494aa601f80a6a54f1684317472b818a1cac952c82510a618ba951c0cf05dd4a869078780a53f1104034839307a5)) (q (ReplayFast.packedGroup 6 0x47e48f0925b040e217421f803500720784264812f212612d41f6887e83b347640ec91caa52303a4058437b86f64a420cac19521014c460518007049506560ca814500194c2e07d81a10e2e1c7496e875f02aa071c97fc3230f0b0dc41b7400d855e3d2c136817b250206840498f910f0a03dc02380a30e361c5c38e873325ba48543af811f023a055c12581c90916143c8f6800d0f4220a43a4d1850a6213aa0cac09701ca0652137c0c50e9209bc76352f5807e028c978871a84df09bc84052f1a41e0202383c1a102f2010403d426f855e0d4c1378f9102823f5c383826904d6080c81c51eb82ee02da383c1a11c1a38248f581d909871c2c04141d981f6476490a885d049a092c34484c30652076418c87070cb14b6607480b2a5af074c02192a1049509be03481a11c1a3824157809302f203dc02080810e161c34388871325ba20a48d8875f0f3a055c08f81c90916143c29884eb230a21cc13782de8e9303143a48f4b02f642040a281931106065404489b8a587189415352818092074c3f2c0a3247a092a3a4c09701ca42040cac1a1055e024c0a181451fae3e4403580fb02f21f9481c92df032a20a4393875923c2072409b855909921d223f2c2af04d6074c026824b0f021e0c39991e10ebe047c9408136832b06540df9099088a1f92950d2a101010e7e1cf839d0cdd47ae8f591cb24d645841258711000e0202954c081236e472a94bc05d053e02ca948c69b06414a2e2238470a4ff1b8c8a3527b82ee02c2928c7ad0f414846157826b03a647968f2824aa3cf05f48f3520982863f728aec04904ee45728f8c177015d479e07b8744a3b748c43b89161239547568f883d28e4b06c439251ab80d248428afc2b925fd457604791e6a2a3023c8ed488180da46aa43fc07722bd1bfe22486fe8de301bc378487d834647523a2c2b90e8921ee03692f48493024c1244879888a49e243bc2b324f521d604a929090e3023c928486f8cf24542434c1a325e1218603b92d890bf01dc96b485d83464a5a42bc1a324fd215604792a890a71aac904485180e64572040c069010101f6034807c810701a404145fd8d4e17f22fdc6a70bf517e635385f889df1aa427744eb8d5213aa2c6c6730b19163e339858e82ab02440aa421580da0852053c08f014d092e049824a82af02440ab415b8122056a1eac06f07a90f4e03783d28147023c0514415812a10521e8c06f07a10f6603783d887af01bc1eb41598122056210dc06d0435085e0368216843301b410c413b80d604ea09bc06b026d04e60358138826b01ac09a4413812a104a052c08f014902a604780a8861719dc18543098cee0c22186c677061912be33a84ae860f19dc183424f8126093a20bc095082d1a56338869486571aac19544f18d5213c2276c6a909d90cbe355832e865b1aac196424d812609322c8c6730b21162633985888b1719cc2c5484b90d221723d8c8690f6120be434882e8ff321dc3fc47f390ee1fca3c5c8770f151d4643b87508deb218437a483d90c220f2406c86110191da643087688e672184399482990de4a2a377c86f0ddd1fb6437884a8fa721bc3f647d18fa61f423dec7d30f791eae3e987aa8f271f4c3c9477b8fa61dea3abc7d30ead206e414881a900f20a440347f790521fda3aac8290ea9115642b8454872f215c1cb484990ae21223fac8570fe920c642b88308e03220438041db9102076a421c881108520de44088368f931f2442a48418f922102413c7c9104d20463e48810900b1f2440247df8f921f7a412c82510a520fe412883e90472144411480f90a2203a3afc8510ebd1bce43886f28fb321c43ec476790e21d9a359c87f0d65216643e86b28ff321d435947d590f61aca3b2c8790d65196642f86588e03216432c44558ff211521cbc7d5072d076e3b281da803b1c0400e46fd8dfa007237cc6f900391bd637a801c8de71bcc00e46ef8dde007203dc06900f5492e19381ab05720d62918c06d2585472e07d806b239546462959190870f06841c3522380ea48c28f6c677244547a6354924aa3531a348cc517f813645fa242c09b090945ee04d917aa2eb026c8ba46a58cf21a928aac065228144be03b912e8843027421040b7812e02da059c0970165445603a9114884702742114427813a109a111c0750445088603a8220844b01d411242678136099a12fc09b04bd098604d826084c7026c131511f8136447a132c09b04c91a7633c869c897719ec25d51238136448a1f1c07707c504f6039813c815f025c05740b5812e02d2260c67b098112f633d84bc897319ec25c44bf8cf612fa045c07101151a7e33c869e8d4719e435146a18cf21a82888c099222105be04c816e82db02640b64173813205ca1f2c07707c90f9e03b83e6a17f0e848aa477d80ae450a3b5c0ed23d1089e03a82268e871b94364473185aa48720cac071087e038c16a909d088e11443a440c5818a065484590bf204242ac72b8e55260e3b8c3878fa302824352387c22f0342075c04882b100da03dc0bc804124021c2c386870f10de21c443086ef0e861dac3be87310eba00741c3815723da46a4125811f039215d424a83290d0e09bc28a9124a60f050c86a5253a1ea0fcc879407ba4a601ea956c26904011e3e3c088610e1e48023c2c0931e963e4413680f702fa09349218154832b) (q (ReplayFast.packedGroup 6 0x1bf4062826f20da3b4403682b1045e214c7cb878f2166016c11782b101061c4c3ce92cf25b11e3e0a08fdd202a06a4048878f1052130a429d01501220ac4036835301ee01040d0817924021c2c386871125ba20a48d8875f070e055c08e811f03920bdc195848b0a1e14c43dd881b09d51e3e223844521721b5c85a437ba64e110c03b90b084df1bf40628093055e4ccc03681d704de03a43c78229045e08c475c8ef300ba214c7d9910506f6092a882c05d01d24bca1bdcead02823a9407d805d1afa0dec14e80af02ee3fda14ec29f053a1b227d9c0e9032202c2429c2af1d5a3a4c0bc80f71d720174074809322091e3e13780e926661bf406283530f1e3ab44298f8100b647aa7d4d20710e51e3e13793331f523ecc3c751eba5e6075c157906184963fce3c0920f01053ece02d8fb28f1f1e3c02e8fb381d247c2137d33303ae01b437e80c504de08a41178eb91d5a3bbc0d0805d055e024c7f9824b04d247ac15780931fe6092c16d81c70eb23ecc414426fa666075c1379211032a423c7ff426f84de4ccc15780c51f52068483080cb019a4aca830c1d904d248441019060a56746ac1b88083265a1c2a93bc39922c9409e01c83c484df4ccc0eb806d055e1bf40629027045208bc75c8ead1dde01740d0826ea04f4ccc0eb86fd018a0d4c9598ead204e214c7c0805b02823f040d18559032a020c1348711015e1d7c93b52b3a6663ea48f8805b00ba1e3a429c1d7055e010490092110e161c347ff91c9242a46c402e821523ee092c127868704d2214c17d80af065a05dc3dc811d0f6203d418d478fa4221e3c0bc8f88a057214c08e46fd81ca014c81586fd20ea4074852806d03ae02440a28f9b02f203dc89a808b21820fcc02784ad266e430a37ed02b00a6039437e9015034205140a18f971fba05e407b9025011549162a984c70392491409b517185621664881d171042d40961fc83f3215a42c402784ad0992047c09b91d90e5d1bf681580e501260abc999806d03ae440c0a281431f024acc7e080f50496068c3c0926b23c204dc264902507e644bc96f838b1ffe013437e5103a666075c03680932056014c07280791f5208c489a808b028a0ff41f98fb121f6440c0bc9338a6670034803502b81ca01c404b80c5205641d480e90a5218e01b415b8091267605149998f9aa677111499d81bf21914cf6267813aa67710fc22380e305aa4332815c0e500e2025c062902b20da4054859806d0562024499381451f2e4cce0d081790ab2470641491c0a64f111499381bf21694c9e21f844701c60b5485c52ff8b0e07fa815c05301ca024c15792ff200e409c03681d70116050c7e081a32566092c0ca91f90462496c815844307ea409297fc2af0126014c0728071012e0314006806d03ae05146f68faf83421e0c8fc91cf0ebe3ebc92d520da41a0032936c4ad023d48360eb805325e606527d4c1a1001a075c03682af012603147d480cd019603940748eef0ab23ecc912882924d61d6412792ff03993ea6062800d1f52016c8f8d2f303b109be04b809304de1564912882924d61d6412581c904d247c2137c43f088a110c2238ef11dd63bd40df807704dd3ea60d081d7055e3ea40728e9302f203dc993920c9f53075c03682af01263ea4749817901ee479475c805d220b3fdc6f6510183921d7439992130dea47dc2ba9324a0c704dc93681569fef06843c191f9239e1d7c92d8157039210fc27185310a9e3bc47fac1bf0a993fce8fc925b1f67111422393329f53025c0eb82af00a6050c6f68071034201b415780930f021e0c8fc91e12426473c3af925b23ee10fc2c98faf1f5205e407b81c902ae153c271853123ca3ecc0df90631fe64b7c09b83f3099244027d9c59300e2038c16a8fb31f9a3fdc3b585991fe93ece09b84c90a9a3ecc8804fa99ee203ec09b84c91f523ece1f983e69f5f06847d7817901ee07240ab84e30a623ecc0df855922093ece2a7843f0ab215348824faf887e3eb422284471f5e3ecc0df826ea41b032c06681a106de0dc40e387618196033415787610eb21e74906932ca6434c841b75339809e12b407b9337871a047c99ac7350df14cce77886d71de94cc61cc83e8a65f020401f8f58a65b075c90a824f06460dba995c32922494ca62c983e8a64f0c8c921c1552486093a992c11d264a047a6f6d2f304951e3e0eb806d055e024c3c7826b1f1237b46f880f724020104385870d2392485437791b1042a47dc1278575023a047c3438329264b47b424693238e021e823c7c1d7055e4b5c125878f1f114c8616a86d8a63f0e341e9531d88b20fa298dc0e106dd4c6602980b0a62b09b40ca42a585aa119c07142a1854a1b1415051e583ae0abc13591e4a1371fec2374e0b80ba02ca137c2d501c507660eb8195855e4792006c0c504de065476390811c1a382415783531c163d2c006826d02f600fc0a080a31fae076438b4e0b832a3b1c11d909b046a40e41578e0b211f09a41014e0ba10240e41a98e0b262a3e440a08fd70342383470481d90e161d640e4854f0ab2154c84b909901d2116c03e8045211e0fdc23e5315a62a40e298bd18509d54c5602e9315242a092c0e78206a62b0104989c70b00f9382e02e908100d206847068e091c16024c1a9817702f23e440a08fd701f60764385807d000e0114125908f0f02) (ReplayFast.packedGroup 6 0xa6430981e3040d427616381bf25a942660df8194a0c315e430947858f0a071a7fbc55908dd3f5e1c683d09f5f0de407582c705d209a404b923b028a050c81c81d31fae01ac7c8817901ee0b1c0d080eb00e202449229099037e4b540ca909d05763ebc1254fe1864e0ae40d08053028a3e4407b81792486073c0e99039052e08020ecc625055100360ec800d21753ece07f813c8e6306ec03987309f63164c1f14f9b806e45927b5c1c9014a3d8e38c875a801b076400690a69c8f00fc0bd807a9b3f085c00d83d2937311941f4426f85621664316419585aa453a062c7330e3500360ec901f001a075c15880c504da092c935871f0f061d7c049806d03b206840bd8d9f0392489413c80a90096153c21f846d21ae3b7c87080ed07f211f2062c1d9203e07647ac800d03b203140ca8edf045e0684158826f019a032c07492b321c109be137805b045e47c2387c3990a6711948b2426f9c86391c3878fa0832b014c07281a1001a07640ca826f0a6608c4045813f1fce43941fe83f521c2458c86d4533801a014c07291f084df014c072800d03b248341378231009e022c87283fb21ad06560ec89b90a66014c072800d03b24bcc0ca49b980a603940d0800d03ae024c158806d03b248341378229046203dc045905521ca0ff48aa83f521c2435c8e290da8a6704fc7f3419580da024c0d082b103ae092c8fc925b087e1e048f080fb026e1bd41e6838b21b645940ca83f504624392137cfa103b3031413781d920ea40748528f55056e075c0bd86fd209a14cc76c8853a11e09e23f2c70d0e221c643af80a5038e14448964533828a3d5483a82b7203a05ec37e8f9b008e41d415b81a103ae03dc9218329012201b41a992cf23b24b74377882902ae14cc09b81431fc114ce1c583cd0a66430c864912f218e1b5c22390cc8dfb09c49404279807e1f920ecc26f018a003415881d9202a3ccc0eb826d04961e0490782791d5a08bc22ac03f010109e615890151e66075c944817f008e1bf20ecc45503b23d4401f817b1c46389411781a106a601ec040870b0e1a1c4496e871923621d7c05180a5039209e428b86b30f7a214c7cb81411fba03ec42b910b02a9214e07b8387023a1d8617b832a83b30ac40eb81d9007e367a0ecc22f24223d0c101826903b1115622a8ed1241211547a88ed10ec2011c0a28f968ec303ec22a8f5102f63b440d0806d06a61d841148231208242dc3b590b3028a3e5c2ac81c90eba1d6c39991e1238e0474434815505ea47b48c7832a8f0f10cc052476188aa3d440bd8ed1056201b40a28f970326220c4dc837b81f606840488089204a42cc2ac837b238111560eb81a101220ac40368761045208c47fb803d08aa4304429826d02f6011c125878323f249ac3af925b0e3e0724054846d028a3eb47d8862b81da452a22ac06d0562075c11482311fee00140d080911f663d8c136817b04961e043c1878723f249ac8f091cf0ebe1f2492d871f239604dc0ab81c90152084439284910a2213ac23688190c56132422a4f639ed63d0c0a2876b1ece0684788804f1ec645541fd80cf22c649dc7b24ff79b3e3a247b58f4310a61dac7b381a1012203ec7fb92df019e1564830814526060722830c75d0eb2478437a8829026e0e2c1e691651ec93fde1fd83f51ec647147b2476183ae1d847fb906121833a24752804702823a4a830c14520c2011c4294ff78ec2075c1588d9f1d12214e0a18f1e8ec3075c158806d10a63ecc3b0814503ae4c54788804f226a3d8a7d9c0fb01223a24136817b1fee092a3b0c14503ae068415893031f664184023804f1ece3d0c7b1855922c607247b283ef0ec24b7a830d3151e213ece1359281009a3c42429c0fb03ae0244158806d1b3e3a240a2930310a63c4407691e51e864b7c89a83f31ec63d9425693369b3f05ec37e4853a3b60c5c18880fb03ae068404882b100da4c0c92186ab0dfa367c7b38f1123ca156488046fd84da1f92006d007001a41b2137c0c506a6025c37e826f20ea40748528ed900da075c15b80910342214c86380e920c208ac119904d219643047d98fe100e606ec0a08f9b01ee05e49218329259e20a4377843f0716038c16a90cd08a2430c1f89164a183017402290c107ee0f1401c82069f6703ec0d080911f6601f438591d910521bbc09b843f07160f348b290c2a61b11648b252cf8e5e1d6408e81c724030c1c3d187cd06e9418607481a101220adc0eb806d012e0d4c83080810e161c3496e91c9242a20a48d8923123ee093c21f82fb0d0e48047f0831b00e606ec0a087af01c63e6c40a82d501ee05e408f90cd0dde055c24684530a1e13aa900c09101f64802830c0e9056e075c01e80b304d24182900c2b703ae01b4040870b239220a4377930f23ed214e0d088531fc205047cd804102f201f4388875f23d715640e4485381220adc0eb806d01f6214c1158233209a432c02e91eb008a4304101820704d200e412591f924b610fc22190c307da45928f5c07d0e1620a4377843f0886111c1c590c3219a44162d883e890a703ec0488853008a430426182b700da472441491f7087e110c2c993312185214e15b81d700da020438591c910521bbc8fb843f08860e2c42950b1826e46ec10d4fb387e20fdc86190c109920e3409b8ef3a2c21be2429c59326191e3e22c847c84df)))) (q (q (ReplayFast.packedGroup 6 0x75c193824f0f021e0c90791e1239e1d7c8fe846d092a14c685d800500f912560bb923520aa05e40a08f8888db3f3491a829702ee0f360e3837105e10e5e0d0800d048a03f41cb83cd21aa0f3472b8e5504e605047d14273856e075c049806d01ee01040bc808124861c2c386871106524b748e486ef23621d7c0ab923123ee15d40e484950d0e09cc99243cd856e075c1938ff3049d0e5e15b81d7072e3fac19390c9049e05dc3c0920f250e02047e6803f08d90e5e7c882b703ae0b5c3b983131caa395c1cb8f5f007e05ec04082790f8209d43f24397856e3e443b9831301f60f3482c839724e10f3615b87730626075c049806d00864a1c38591d9239220a4377813723ee10fc1c583cd0b260fa4879439786e20adc0eb83971fd60c9c864824f02ee1e0490792871c8e3f34236d2351e3d0e5e1b882b70ee60c4c3838fa31c8e3d7c0ac8269052e4b5c82c415980b602ca07ec245001a03f40ac83971d590f3e31c86d8872f03ac16382ef06f2407a0acc2b703ae056406580eb01ce3a240bd81a1072e3a9476f8141075e3a4c19180f724850e5e0d082c7056e075c07d924306460dbc1bc8ede82b305647f08ede82b30b1c0ac809f072e06ec0a1817b027e064c0d082b70dfa01c40eb809300da415402b83cf0eb2071c1b882e904d2429412588a923f2038c21f925a879f48542984397856e075c03681a1072e05ec1e781bf1fce03ec92290e2879f01b40eb82b703420e5c0bd86fd00e20f3c7f3802100620b1c15b81d701f6490c1919055040209a412587830ebe1e121e7c1a1058e0adc0eb809300da038c21f925b23f2093c19183ce872f027c163809306f20514174930304d2092c3c191f924d61d7c92d871f014602a40e48047009611b47d291351f59056615b81d7072e05640d0813f26063c4407b924306463d641d7c1bb058e0de41b74159837601c416382b703ae024c036809701c610fc0d08159244a1ca40bb926b0ebe071c93a824a872f0adc0eb806d03420ebc78f8f5901f60b1c049837905d209a412581452606490c1cb832321963da21d7c1a11fc20ebc7f3809700e20b1c15b81d7012601b407d924306460f3c0df90e3072e14c694c824a879f0adc049806d079d0ebe7f081a1058e0adc0eb806d02ee38240ac8269037e092c3c091e1075e3f9a1e7c0e3237e0dba1d7c0fb026e131c87143978f06473c07d872502ad05660388093012e486c0718269087e486207ec245056e075c049806d001a03f407580e701de3ab47718e8903423bbc193817b0e6e490c12790c1039200148fc871724b611b405240fd848a003407e90211d5a1d242988f33034a374c6e882b703ae024c036831302b23e04023817f10d203d439c873f22c21be438c91b123f246b43949311014a047c10d82750a360ebc2468575079e0e5c3ea45318e9214c47ff8053052e02ca298c3130e8a05dc29882b703ae01b4434804d01ea1ce439f91b123f246b408e824b03ea48c23a2c2b703ae486c134824b0f0247843a28749a5f63f023a2c06d062621a4298cf8102b3051480f40fd848a0adc0eb809300da003429881a102f63bc46bd8d7f1dc60c9c3a2915f21821cdc127800501fa09d438b81c90f0647e40528517239e496c439874902b13bc615b86fd05ae3bc482c877d260e3bd27b5c50d0ec93bd615b86fd0342075c7f580fb24860ca487b8feb01f606847d18047259e476409b84c921e60fcc1f790f521de15642198f6a9de3075c8f3926f1ee1383616482e89bdb0b241764531848a0adc0eb809300da003470681a11bda3b8c744832724de025c39b824f1d4a07243c191f900e6153c8e7925b02b210fc27185311de206f48b580e31dd60b242288ef49bdb09140eb8faf048a41b4983906d1fd60adc0eb80fb00a606840458ded0f021e0c8f0875f026e0724264855924a5422e2a7854ca0db075c3a2926f01ee3dc697b8f71028a3f9a7d7cf5f0e8a49bc07b8f1f027e3c427c8c1ab03523faa706c245056e075c7068ee3064e05e41278e930f0247848fe8ea502823b7a706c2b703ae3e447068f5e9f2305dc98c4e0da6060c9c09f824f249a3c7a704c177243602bc02d81791d2509160068e09200e38348368faf1d8e3e447a5803f21160b1c0bd81a1229e430c17780ef212e01f4438870b0e1a1c4413a824525ba1c643af815502b202940e480fd0a22155489450c3801a401c7d78ec71f223d2c0d0817b007e01a404890c301de425c03e870b0e1a1c4441487190ebe029423681c8a1870034861908aa29f0de4840510185761c9a845cfaf1d8e3e447a5803f20da401c8459101200e3e440bd8f4aa297138c0ad4f91801a039c7c890c3858e498c8404f919f2241b4803908b2186401c836908b1f223ebc7639101a1824c4a7c8c00d01ce42047f0800d01ce05dc80381791f22016c05782691f5e3b1c91a9039008641b40e9908b057209243c090cda41e01f2865c1bf06dd09ce286806910524b5c298827322514326860870b0102430e00280070e89430619382b925ba485485d8017049d42ee19381ab02a93ebe803800d1f5e42047a580eb20da42ec8458fe186f23f8285dd0bb028a3e4285dc17d01ee0ae419381ab23ce05540e781d30e9640e49358057255a09327f0c2c705dd3ebe006900720da42047f08faf211542de1b180e2a14b) (q (ReplayFast.packedGroup 6 0x4640c14fe190921f527eed2070e9d3f3612c860e9f8321cc17b9207065d3ebe12c833c9f4b1fd440c4fa385ee0cba7d0c1df04c13e4604a80931f1315bc2fe4f81891613c27b8c06d0fd247cc8d687270026085a7b6c095089a20a27b3c02304013d8e04b81989deb071c7b180a29de3017c0584ee3864e0d7a76fc061040d3ab638c87e29d4b08ec749c3931caf0f4c72ad2c90101391e0bf80a286b30acc1b983589c87011411d80809c4b15e43064e23885e012c0534e0b8a520672704c0451ba30f4c6bdd2c900f921c67b685a11ec9214e01180b08fcb0b2422e86408f8302642a2854101c600a40b7479789f644422b3c5970c5915862b386b90ac11d9e0518f63039116ee075857180b2450203dc373034a01ea249c04b0866029a1e6c0ef05d90e960218080872f15fc3cb431789c61532188c037020604141f483038b761704337427d8a561b22139c3a5074619ba122c09305720c9c90b41ffa36a085a0fec2c706f21e1208ec0e1090103f614d80b2815f212c40b84ea801b091400680fd04e609f485382c7202a0de4057822b208248ec7a8803f02f6080c1348870815f0d4c80a8e231c4a0b5c08e8f9702823f740d480fb015e3d4401f80810e161c3496e871902f6028c05281570c461f92057cf9702823f7407d81a906f20b1c0488e231c4a01b4073923b00b641040e88043250e4aa4385870d0e220c5c18891d925ba1bbc3b3875f026e124c057815502ae0c8c1b781bf072d02be0bb80af04d207f40ff83090ae24c8a08ed0150082020438592dd023a3d440be87c11fba4aa418883cc823b0104040870d23621c2c96e901501ee0de4163923b208205e408e8303079a3f743e0c3af06460e1a1e6c04101021c443af870b25ba476407b8353035204dc0aa815706561eec40d8be3039109f607e90a701fa4054855824504e6003413e822b20820dec7a883cd0f8247f40a08fdc8f8300fc3a4d1610e2f1c4403e43cda0820dec7a8901503563e5c0be83cd01de42cc38b91ea879b4054820837b1ea23e5c0be849504d20f3438bc03f0e0f43343ae4495807e21c21bdc0e7092909f680a90ab03560af49588fdd0e2e3d4401f80810e1a1c643e080a3014a188c1bd80810e1a46c438592dd057a06ac16b80f70e0e04740aa83550e9209f23e0c17d06f51c5e85582bd202a06ac9588fdd0e2e0dea3a4c1d1250e46d410a4717857a06ac9588fdd0e2e03dc02080810e164b748e481550e0e0d5410a81cf03a24a6c820471782f20dee0a08f9684e703f480a8245001a3b4413990a7058e03ac1bc8143028a0dec1748fdd1f2e3d4413481a901f6011c0be80a30e361c5c38e930b23c24b743af81bf026e055c1cbc1c90a5e42d21bdc1451f2e03ac0bc81431fba03ec0d4807100da025c029808b06f6491415f90b5213242e2139c00d01fa3b4412290ab072e429c80a81ab05ae05141398f971ea203dc023817d0f821c648d891c70e92028c052811d02aa188c13ed1ed0efe09f23e0c73923fa48223a4c0470e3246c405181f502390e5e07e90ab001a3b4412290a701d640540a28f9704e63d440be839705de051407582c903262714308862505e10e5e80a81451f2e09cc7a8817d06e24c049044273828a3e5c07b81ab01d6014c0a1808b1fba47f40bc91d9204a1d648f590b281fb091400681d7056e03f41cb82c704e61d24799803f203e0de403e870b242a1f023c2c0ef05dd1d2613982c70e9208ac7ff901f06f248ea3a4c273203e039c163837924763ffc16382b724e64b5a139c1a1056e075c049806d04e61d2411582330f0a3d6482a90e5007e214c06780ef21c205ec3a2827921ae09a40328205007235ec6bfd0cd0e4d35ee223844321ce436c2d8886987da0f8a429c2c702f64a6413c47858f0a0de41638093244a49ac3e0c7c104951e167f080ef06f20b1c3c2817b04f21f0613482ea8f0b3d9c22384451eda1b5c7b4474984e61d223c0c44510511d260eb82b71fe6092c3a4824f06a61aac99787110ebe1c3438c82d71eb200fc723827502f6072405285171c8644b23a4c1d7056e3fcc1258269049e0c8c163837905d214c6065836e84e70b1c29887110ebe09cc11592ed06e20de482a9255246909ce15b85310e16075c90a824b04d2093c35587110ebe1d243c08fa11c8609ca3c0c2c701ce016c057817723991dce03981bb01c51d26298870b056e075c90a824b04d2039c16386fd86f20ba2298c0e7058e4a1c9768379246641521cbc3972042069407e8397001a091429890210dfa08ac7ff8f33007e0adc0eb807d0e164854847824a8dfb3ccc01f82b703ae3fcc9588081049e3f0438591c924620d5480f807b02fe1bf2298d021034a039c8108531045612547ff4531a03e0adc9588fc103ae14c43a4870b0e22472490a875f24624a3c12747498102010437ec1411f0114c607382b702ee48d47ff92d704d202d21cbc0fd048a00341cb80e70a623d7c0bd81d7056e09e413486fd040641623a2c03f08661c9603e924f01490e5e0d0839688db2014239439781fa09141cb822b056e075c006846d0e4a41647af817b10a51c96006824501fa0e5c115846d0a630adc0eb8327049e1e043c1920f23c2473c8fe87250e8a14c40a0817b1eb11d1678f8737807e01f2392d3030a6111b62369059092b0a5c705446d856e) (ReplayFast.packedGroup 6 0x4d348c2891102a647a448640d589ae035426a895c81ab238433885190d5626a431086b30f7a0bec9a680d5065a054c26a897481ab4d3406a8153131103569a6898906a64d347d488e10a3219c435589a90c4221cc8c2854f01aa034c0688097006202648f4854d0dce1b74347822112da02844a143818a9a1b7a13fc38101420b5c13f49a989aa25da4cfc0a11e5523d6311903284033ea418f89af040224b44708ebf01a600c48e8891f06f223d41a68097013600c44cf8edf13520aa247ac0970132064c4578f791ef60c9c47a49a9919e1a0c30b862513523b340fc88fe9d9b15bc46785dd22393afe04b809b266e0a8275ac58b1d3f20c43d3499185ea0c22100c2011259253e1a793269187044c0cd48bb889a1caa441c825244908160bd8f0084030c7c4d78fa9012e026c04c8991040a08044418f79265e4d3446188bb02a602847934201806209a40108201129e026c04c8f3f1ff1253e069803123a209a4063809b03ea253c7668e9f1d7e08d417690689d3f025c04d822b1d6a3a7c74183791d9e0c4c0bd888a9d9b05147bc8886929f09a406980c7012e026c04c894f1e4d373e46785dd133d08160698269018e0bb4102496d9e363c941898f2c91eb025c04c8dcf1ef50816102831f135e00c4134802111ea1ae43638991070a091c3618269013a026c04c8f6f12da184430986d70cd214247fd496d9306148c290896c9d6b08ac1148ecc86ef1e948f642059f520c7c4d78991040a0ddc75a8f29115e3de40a9932f207f4d344c44f3fa6aa22ba794c26901a6031c7b78f2905da3cfa794c2471e513cfe79f8ffba6a63f1e4498153128d3cfe04e809b0132141c28286690c2a1b9c36b83849e53260c9a6896c9d6b09a401080311d6a40fc47ac8f504023fea75ac0d304d2031c04b809b01323c9c7b78ff9129f09dc176900a86ef025c04d809906fa3cfc1bb934711eb025c04c827104d63ca21bbc37706fa253c0a988f51d6a3de279fc37706fa253c1348021006208047fd815326aa23d475ac3271ef5253e13480210062080406991d1012e026c4458883110e07d47fd8fc7064e3cfc136904691eb09a4010803104020df41bb80d323a24cbc0a2934d1222230c75a88f4840b0c7c4d7899126b222bc0a9826901a6031c0108031040a0bb49a88ffb117607dc4a7535b8ade162a9acc31f135e264413480d3018e0084018820505da4d5c9a98946a6af027404c85410a093de67bc817b1ef2025c04d81791e094d5604b809b02f63cea9a9c989115e4d4604b809b0132054c0508ffb1e5209ac793503f84d24c924c1c983115140ce310894e93230d3c04b8099264e064c0cc81130252142c47791fb0f562644355867126a123be47b84d711dd40b620885f89d6b026c0fa8ffb1f8e0c9c8198eb5045e411a7e3d03f1f8e0c4c81653518c461aca9a7c41109d54d3604e80990a464d129a5c56f048e10442fe53498f5620229a3cf2704ee402a7fdc097013602647918ff904da3fea9a2c4970a0d3dbe01080310401373e6e783131ede05fc78d4fa981a200bc09e45a98b5219ba6e7c09701323ddc0bf8f24865f1aac04d8099065e373c7d45343869a025c010809b00624d0610382a8a67f1f5441885889ef3025c04d80991e4e05fc7bc533b854e4ce606980c705dd3a4e2248e92a66f00840188206a6673f842fd498382a6260a988c6ab0ff10cae355832a9ef7025c04c93111ef54c563d59314a65f00bc010812e9233188448c524f85ee456242ac03f00fa493c42a532d8d060bec1849251a4a20c6a4c8c94b09ae25024b6c96d09ae264248ac90909ae2452993c097013214a40cc4f3582fe05e479a532581a6031c176531590da1a527bdcf7b02fe3cb2988c17902f63c2a987c2c525f54c2e02f80b2865718741238873240e0caa983c1eb03da19ba981c66f03da0d0a980c093055e489297dc1dd04414bde96c835101614bce0658480a5af11241c983d9257a105a967c0ef090121a61cc8868a56711341c985a107b14aa607d91c4a53702542258828a51f08ec8435289857a06cc393528187460fa293bc5510a7549d621584331ebd49ce0738289016549c60db833902d949be23383e6a4db0b0c176525583be097a929c5d71951446e88d8694a49b15bc2c75243885a10ac7864d7b9af60f4291ec4210c2948ee40887149cab39541eb52118bea4842919c03f085a029290fc4e70825486e13680a3247a491a90bc5f508294836163836ea413122c89551f1a49e028a8f3c04f24d9479604d82cd01c5476e25691db00f9477e07a80fb1dfd476e90f811ea39b04343d951c580d6477a8dfc065007546d637286d8a2d70abc0e9826b0495458e228859707a5457e07080cf044200940455155836a453e083813ca28306dc19c82cd06dd43de19c917a85e30a6c07380b285d70bc406682ea8f9f46043e750f3979643be53785dd1785439e1c4909d0ad143962b6858a906f20dc41550e38a52158a86dc52709714356080816ca19b125c25c50c981d21202861c6eb21830c7c35043c9905e211a1e0c3c1004e0f2285dc2f50f560c1a85cc523092e12ea85ac6191f2142ce28d83b1087542ae24b84bea14b1f5442485fca0db1ee48c091faa0b309648b750558a4a40960b28502a03f125c2804ff386921b227c0c50f1f013fae09484ba9fcf))) (q (ReplayFast.packedGroup 6 0x26747f08f90a777199c19e498f83f60a024b0c9550d86185c04a808f0126263c31288dd131607ec140878d0f121e448c091850fee10ec1d683b112c24eec25f811306194eee0488095090e125c278897ca77305949ca53b786ca1b6a9dac5d903ee188487253b3858a08929d8c82d0eed04862568120a75f00d40118206a75b077411153ab871a0f529d4cfb3029d4e9e07480b4a74b09ac91b4e5788c60b3c30586408de3395c378495183ae25429d1c6e50db94e86030812ea73f0ec4926539da73a354430f8ce4a73b186c30c8cdea737149c25d525381d60bba8bbc343050a45da550c3b1154132966559253194913ee08784fa832b01c40728194a73315642395397a37604e298cc05307fa251a4e9c0e52631273e4e689d30762273a9cac4970a054e4e0dc90d4a7230e3c2158412a71f16c44cb448583ca12129c6c10f09fe1eca9b7c1b7229d40de81b822f26dd31a62d9822498bf01442c383b69397317c63489cb03f2274a634c1f503ee278262fc9b1138607ec4d94c5998be31642698c6898bf134426a8c5ea71709641515389869e4e1e3738382a70b0acc92c53838c3e1622488c67f0ada244434a512585ea449278dc5a11e354dd60bf93749e5b07447965381a35a085a9bfc4fd02dd4a0e94181cca2eb0cc48ba537da48e49ac980537b83624de62678136a6ef0f0c898537584ee028a9b9c1af25e14dc638c80a2a6df08ac825536d82fe02929b5c09303ae1bca1e1d0b907854da63998746a6cf10bc052536582260522062c0470189215e1898856a6c709dc0535361869605ba9afc7ab0619465e34a919706114d7611782b110524714385800501014d660eb8880a6af18840fd830d26ab3a7c2c851f7856e47da1bec37d0f093cb61148f2ca6a71a2c34e5351a62a26429a5ceef085e3a2a9a3c64b06114d060398148a65f1f9c8f991610e4e004409b423f8f4e1de411f4edd8ade18642c54ecb9dba3b2a98ec56d0b114bc615e92b08ba31e8c18645cd8ba2198c2e652eb80e601c40a640c582fe031295cc17f02f23cc2954c3930825486e0d492a8a4031e8c183516783f618842c840c5814a031408f4e578036001c72b4fef86963fba853c04500fa41a61db87d90e19222e310888a920b241445e4ead9d5a0292830c2f524013f162648fc49c130e347045037a06e08d4839504783f240ba81fd323060d40ce74f830692d34a1416f490592d20844482500d8fb20ed27fdc31f24fd3b761148edc9fdf14947e3c165032d3ef61a383849f5314943644f9f9f3e3a441198f8c9ef708bc11590449ef3007c01582069edf1b049a04f3f8e221f9c95c4359834a0d62796c2b111011bc637882169e570d2419f4f298a4a0672790ca2309aa28b278ec1d11e370afc10b4ecf8a5612e2766c3d30186085a4d4c46f25e21ffa016c027005a00cc01c910d0979267e06d83e2932f119c1f1498d873610824c4c2b50e4d13ee27d87b29307466c8e8497589ce056a4b6c1b305820d7a4b1c2af243504ee0d480fb027525761d4866e92af13f489c4951856e086a4a5c10b0279251e072808a92870d440cc8e0b02021eca4a0cc6f0c6631c2496c4630c0e0ea4211491f8d021a0c60648199092206248cc07300e2052248ac075044200c4071491190ca20b42c44909868e1b2247bc68f0db123d6376916691df101498e840891c315bc2c448af8a521592454c6c50d6e0e120acc6c50d8606640ac8196887b1f543fa843c914b008c97548a18c4207dc16d8282913b017c05b469f813a026c8304275840209d434f4897890e44921bbc67706ed1dee41a877b04791a7e2f4869e912741ac84085f521111a7e34f80d300624744100891f119e269410890868d3f1a7c2ea8201119e26942ed86a5135d1a7e34785d504021a7c6e789ae8d3f1bac34f427f8eca460418341ff83fe0202006c92d001a09fc4d7488b83ee164213ac68b04e9221e30d934a89d3027404c85250a090cbe1978f2108563c72197c42d085e3fba195c2b7105109fe34586eb04021a8213ac6eb0d410356180866e801b247c7d4820111c20354443800d115e40fc33880d3012e026c01880990a26054c17d86ab201a3cac7de82750d661ef4196831323a24012006c8e101aa221c45786710d5600344b1851d131a188435987ab11ea23da006c8e101aa221c00688af12ae080404b809901423cac0a993571311003610088e101aa221c04e809b11421484006824704fe2274445889284ff0bec33882470c3a142c355832b0d660cbc1a9879304fe3f1a006c8e101aa080444388a10a42142c36182fb0d0619c4355800d013a026c4778897113a22a424586130ad64492006c2fb0d56025c04c800d12a2260c4cf400d8d0619c4069809d012e026c01880990c2615ac2bc8221001a229431180a1224a3cac2748988914b40cc4a091250916251a450c2011142252c0508963012e00cc010898d078e0ec47ab488b8822429a443c94f132d03564708097013203544458887069e2422443c8e101aa222c9a686710d56227428688ef0d661eac452888711eb07ec8f648ef8c422292445c88b0a9e23bc26b889691df0bec33886ab012e02641a781990326142c08988ef06121eac47a86b29117153c4458915069e243604b8099121314ac0cc40d591c219c4355851909ae035448c890910e6) (q (ReplayFast.packedGroup 6 0x528e28b850d17d952861618260a91706e4a45549f8dce0d948c18341293b0b3c36d549b8d6e1b6aa4cc11f23660722a4bc6e706ca1b72a4ac873230a445a66ec39b08452c9e5938cdc8f7f1efc3ac549399ba186c66854918a5651faa47c129033952262438657291152360fa8306a91703740df9182a913502425f548783e2480a461c6770eca1f548c0873b06160a0404f88c2a90b07d4a184d938142364aa20c5190a2e282aa1ac6e328694f661a393d90dce5102213c39b084d480688e88650caa4802325c64b2065520e30f8858a17707ec85d54818a2e1434667547f82521302a3ec113217151ee3109474a8f31244275547783f607e4527547583f6340aa39c1fb03f229625dbcb970a222edaa38c343067e0b34130546f99aa144469750a58682090c852546d8cd60cf2a35c1f7283151a62918497097242e41cd946780c60f12a32c1131321518e0fa8ad6a8c350dc8ba545fa8be145c28c8a089383147c4e0545f99aa147c51649dfa8be2e5c28f89dea8bf145c28c89daa8bb148c24b806500c212fa681c67721752cc633b8d0328862cc2a2dd1812861512e5978a4b0c32512a382c7050d29446e30c911b11c151662488cf0a8af122468b545583f607e45224ccd8a1e146c6665453a2b62382a28c50f0a362e52a27c8250fd131f61d88c7ca88f1eaca23544d8cea449aa25c56f03f2162aa24c61d10b1511e32583069997143c28d8515199551162ea944383f650629e5c65b0cba17229e1c4cf1e2909fe33b827e84cb1b0c9e1826508c64f2aa20c365277520fe41f87e8a87f0094911543d82d20db428186650db948862b6867f244150ee17a86870e0150e6108903c96d319fc5b4519586a64652a1bce9f061950d634586d8900f19fc403543383f650c617a8306a78314941a593c092bb0e9c4ae535fa6be1acaa17c4d309ae3462593c619164d50b60fd80a1050142ee85d86b299bb3374310861f165133765a7862319b92c9e30e861b164d50ae02e80b0a85313545084c5998b23182a13c61b0c323352670c61b0c323382a12c7ad0631508e0fc90e4a843134c511541f88ae108a403c5d70d29193e3d487ab100e1acc32784ae9223187c48853ed8c364fb2a0ec3a108be108a9ddd3bb0db9506e2698a20a8331a9c2b78619282f456c2c554158d1a174a5e8d1fb06120bd45e854139a6213546895411908e20bc470540f8ce219cc5e2540d8dc64f52a05c035006e099c0708428a7fb037406f93fca813044c18454078912212aa02c2f50615500e33c86e90d913e2630c8f88a78f0eb42ea88e0a49f1b9c36c48338d5619dc9274645895e201c419464388c60b3c9fe45fda78e190c32285fd103213c29e3c873214a46149e35401a24e3e029ffc68f0ba54ff6133803908514fee26b8d1d89a634729fcc4d3192d4fde17a932313214fd62698bb2a7e706d4083816ea7b30d949ec53478ff21d944329181268e1a529f8c65321494fbe3d08306a7db15cc8524c8389aa320a974c5dd25d14fae0138206a7d3196c36453e7a75205329f2c02b01b2099a9f1c2e705554f6637393d89f473e8c8c791eca7c3174c2e585e522c94f7e51f81191a1d4f76338867517554f6e8c08990a14b1a9c85253cf8ce64f3a9ecc6df0dba1a3c72b53d787e2174c2f453d58d161b729e9c101025d326626b84d119314f4630c8d06a79f1a9c30c93ce9f831aac7e053cf8ade42925b9c6ab0d4e2dca5dac4d709a22ed24a1c52912853a962248ea4a48b069c9224245835609129e6c05b016d048602781209223175c4884f6f8d7a3dba9e2c08f13114a260369288a77b111493b4ee385723b8a2b3c4510acd1f060dc87c08623119c1885171846245c29cfc619273d065604b8194a71718949c5536380924d8a9b5c06d26d525d60d68974a773175c6564e47808e391a124c2b904914e462268874a6db14949e253538a464ee297bc1e7044549362209390a31706e49bf517f808e4db28bac6192499447e07492f681fb03a407e504381d6218227dc1b909f5410616691749ff31b8c9a9494780a6251a3cbc1b90f2d3e46304917e9be31b8c8c54da38596447a6cbc50d0a2e25124b0c51f129110e647e86770c2e025404780931f22189446f899d03f60a043c989610872368c359443992c23e444ce88fd011e025430b80930c4a237c0fd82810f12481c9df892b230a17c40488d97202a410421c805d0a5a02dc2778165130d365e4b08f91133a23f404780950c2e024c31288df03f60a043c49207277e24ac3c9867704ba464c6f886b292c33e444ce88fd011e185c049862511be07ec14087930cee18144b08d970d6525867c88605133a23f404780950c2e024c31288df03f60a043c49207277e24ac8c285f10d8a024421c852d09de261c27e8ff922f2464a21cc095011e185c4aa809311be0a043c887f7087211ac3c49207277e24ac3c98677277a258482193c3130e1aa43595043812602dc02e8555208540969028423092e0e6c25f4265a40a108c01c83a7204a09929e5c6c30d6e1b6436f86650672140a9e4c5a10de14f1e32984f0a78b059428253c38d8a1b0c9e0c1650a0619b41a153bf8122024c7d153bd8d861adc2af4f91934e3e4447e4ed988d20b3c0714eb99db23ae4117904c9db308a41158ed89f2319dc7c84fe183ea23327c8c6a70c2e) (ReplayFast.packedGroup 6 0x44c8ac464b8c96162a21bc56f0d4e12aca258d1f04cb10dc46184d504ca2ce428686a9167e1884a3a8c0a886f186446184d504ca2ce428686a90ce612ac29584370a561aa41a58129232212ec5918151090e525221bc6190ce607ec3b29181105e0c348ba8113160d099646184d515ea2ec44618b3904ca15bc30c84d50a1a1aa43399491075a51243b28b930fee206c41784370b1d0996461826509aa2ed45d04b39967612ac461944b29262ce43578b47288a14ac0fd8129282615bc5a184870cae12fc1d6903322e92d0e339903f18212ce65a184d516712d0e26a941318061a9ca3a4b3b8956512c5dd4b318a5a5302583c3ad0981230e85d8265273e2c1c0a888c2960f143435484e326fa19cc5988b0703f62d0c2488b3a96634df4329856f16ae34aa583c50d0d52138c9be86730eca516c59848c384ca42ec9cf850d0d5212ac295937d0ce60d2c1a18243118615bc68e81fb160e2de45a148c3a6fa2d644618c249a3b4e7c28686a904ca4df4339876523023474a188b069a3b19cc3b291811a3942ee85d8165282142ee2558265217634faa25c16521770d2c19f867b092e4d4c36a90baa88b1a043418c02a8874614277541184ca34fa9cfc26517954df6310861916b112ae2558d4326fa12ac26b8d06a6fb12ac9adc2651aa934f691f846e9a3b2f2ca198c269827177453d4c0fa8224aaa602c2af26f92d5ea528673167615bc5ab8d3c96771d9442c884b103647a460944ab981e34049ad939f1a3a1a9c30c8c05095607ec2698b3a895712a42559460980b19cc3b284d323022ceca198c04a73f303c6808bad09a64d6e1328d4c981f2c9c60784d704ca356c1328c0f176a145433986a70ade1d948c0882f273e07ec5a1935b160d4e7e1328c0f273e50c45fa540787622e7a607c265221e343a598cc25160e303c5988c12a6934d242575323a9ae1e8298bc3b118fd347e68f8b4c97cf4c5c415426584ca350c1328be71a9540fe17a903e97cf09945f38b4d0ade1a9c68fc673183234cc5df8d1f03f60bd42488689264650c29f6cab10a222b3a9e3c6e327aa2c742a648c383f60bd446150c38a56430a425c2f50d12212a9adc2f50d12501a861d0c30cca3faa9a2c5d522cd4c0e1d6858ea55715bc2fd50bba60651c26f4c6a728a51e4e3c988349a771aa43538b44994f07ec64ed03326b5322e35486a71a7531f635486a71a692e2e1678df096af449c8f445a584221692598d1e91036512258ec6e31be211a49ea4b1b88c21532586c8190bf109961328b1b161a0d2c33c86e3163a321a132cb1b161a099428b850d19160994285851716362c34593856f17162cc40b28b57164e2fac59082f503f62e567fc83070baa3ad2598c50d0a2e32d4a518b2505ea07ec59883069717142c2868517161a2e5463e94cc96631e9c4188b3084cb2c6c5868b270cf21b8c5c5826497cf1b8c33c834b17cd322e65d8ccf0a5631f60b28b57892e51a428342658ce60d2c6458b570a561aa43648c9d04ca059424b85490a0e04a48124be58a5605949a24b8b961a2c6c3538673164e1d944178b8b16623fe4a228b1497171a9c3398765105e2cc45c14b89a8662c82598d491278e3fe258ec52b25552c6e5868b1d194e2c7428a86750d4e2c9c5c48b1b17ca1d948c0943103ea2a9a58ec4a30782145433a8b27166231f458e8b8b16ae07ec1018de89663145435386750eca46044178b3107622ee44704be78a4a4aaa5dcc5d51ff12d5e5f38b1d21762e2a598cb1317ba50cc5c04b0d8696522c33c86e306963fe42ea85e50c4e1b24285852b0a4a2c3469d8b3117462cb4a728cf4966319d459386a71662510c69b86a729cd2cc65dc8af728d6299a586c6e30cf2189c364850b1ff217545ab8d0d0d522c9c5868ba90cee2cc4a21876527da20bca254b578d522c9c33a94e916ae2f22a74c48b0cea1aa47fc85d5164e53a4a2185532255510e5938b2b28861d945f88ab323025212a74c6a9173a2f0ca73c6750762514a955c6270d912de617a849125552c3662d8b79161a53963399442a9c709cc1f454198ce65062132c52502ca099428254498d4e512223ec0df08f95386314852d2869537e234854c87031b9c1c054dd8d1e1b6aa6dc461240953668d887e2a9af461427646a5863e1a92a6ac4d1192d534e02f819aa7db104433b86a710e6210c42c881b0d661eac2b993ed0bf218a4a1a8df10a5a0d4c275912d0cae09ac1834b578d661eac5ab8ae7290a308aa68c03500721282a45d49f02ca522aa67c4d709aa2e82a66c5170a2a2e42a4fc365293d532e68784d11a5953262308422a98f146c66c54c58d4e1fe2a61c5171979530631486d8a7e30bd48ac4ccb83be528237cc0f70df132d66658cb4886f104421b843b0aa209c49f884ea8df305548e786f899e7122c88b4cb78d521a9c6984cb5996e145c2868cb4996f32dc2888cf299ef1aa43538cf6a97f0bd4341831899330b6c1ba4c83994632646418c8ea97b52b419e54bb89aa2e12a45c68b06ca525c6f884690a9a0344a4554b9a40a52de230846328692d96341868116c952d653785db178d52ce28b850d172952c619f8341013652b2a57c09901360d02a56c2fd05fe00eaa55c099012e066aa4fc341067e026c333949ea95314ac26051598cee4562a53c3650705529635486a71a79))))) (q (q (q (ReplayFast.packedGroup 6 0x4752af3c1bd0846579601b813cabc72c04af18ae894e32b8c53881fb14b12d9e0fa81f717892c06af295e715c12bae5758b6703ea2c02575c1f903ee2baaaf3c5d715c957962ed85dd1a9d578e6aa85d91ab1578602195b6abbf08ec04155dd808601f23cdc1cb0ebe1e6aaedc56901de57662b1845b08fd575e01f80a2abab03ec09b55d3a2ae3b7aae8c0fb02ad573e1a78198ab9b4c1c12f55cb88c213f44c655c988c22632ae3c1e50b660882ae2c53701e6570e271816eab834c1c8bd5285a50a0b72adfc14d037a4ea2adec45708fd46f615991bcab7716b43374fbf834a3efaadcc313027156de11a8080ab6b132426d55b387d60f82ad8c1bd1f6556be1c9844907a5566eacd95aaab5b032c06f847eab571bb42938563029212ecad4c1bd1295337622b8cdcab4f1bb4ad2c5270ad1568e01b80230789568617d832cab3f1e7443b559d8126024479351a7856a469ca905475807200dca3a52c583464b1409a559b8dda149caccd1350ad1565e15782e2ab2b074410b559380ae081aac8c3510c4a51aaac7c6e90ad156360f282cb23a148e60759238ab17117c1d083e8ab1303bc1f9808a9083166478e877510821782ac3cf7107a6561600a801b1101513ea27862cab07114c318558180d601b418e557f863a55cc0358ef2aafb14842a08502a4030b4c112464ba40219243255201a4021a52abdc06525ca0822abcc44108e155de0328208aaeb19a4281850707525322ab9c319063a06bc09b557188c21082410c53702ae471c410556fa21a12e2ab6c41f0a0155ae374869ca30f461c2765107889611142299106a1bb16842cc90dc8de30ac43785569830a05baab3c069234955968cd8222aac716e44345561808203dc0bc81572a0a01f262fc42b18bd557e1f48039044555760d884c729dd556e2278fd6aab3110c2648fd6a5a703b403881bf25a5555e04d82cb01c55556224839307a1554e1f5870eaaa303dc0d08156aa9f10bc392554d84c6097c0f6860caa97154caa4c1a70391551e083918aa3b701048ed5545835204da99ec1b12679550e1c69541895a0ed29cac523272954fe2bc8fccaa7b19b419f553b88a207448ea55398c16108aa9bc7b72a6147a60a991e8aa6b04644c85533a7b21402a98c2f7065954be17d8318aa5b164c704552b8e0e071aa94c52b22f9456e8ad9382aa4f1e8c35582f70e021fe42859488aa4b0bec1aa83189f5f0d247d755239f9a0964a364fcd8c4a3f329bac04726e9548615a82e29dc706ac77154a78dce529a669c61919a54aae30c92aaaa3f1bb445746438c16190a470c61911c106560df8194a7170d249c5551d8dd2438a9eac6e327a9058e2928162a19b148c866540f8cee503a892c6772249139635484e4a44f19c491348bb812a22ea37dc06b0df54cbe035932ea3ab16848ea8f1aaa37068ca7755198ee21c4479fc081000e085a6bdcf3f22c2217400c80051af5545e02b87caaa2b0b9c17280e2aa2714443b2550b8dca1484a8553d58d161b6416a93d48c7f1a3c31f86daaa2304648fd51478dca451aa87c6db059e2cec1a0810d02dd54361b4836701c522a637283670db60b24454550b8a821592a53c347294d33866708d5aa7c702ac9f155098132027428355078cca199c08854b381ca02ca5dbd4b3176d54168e3870caa070d3c7055501892e126c3d954ff80760584a5854fd8252158c0c984fb097553ee28b8a62a8a3299c2088a62974751445d18511172153e609490b88f9f07d43e754f784d60dd2a7ac09901360d0aa79c6bb0339019e0938066a8230274a79416382c650427b3c2c30592183a23ec0cb08f91e1e02587869a5706dc3d94d17806a3d9a605cd17181634aaa79c39b007553c609b8011105153be07a8136a9db0b3413354eb8bea092aa74c3a70841539e0dd894a875719b433583aaa7bb19dc9ee54e585a20882a6bc46507c53266267921a8f9f32643e791ec81b7149424f816301b6515ea64850681b71494a2c85030846058c06d4cfb967e515c67d4f7b82be140a76aced51d663dec81854cd83ea08f2a60c1f523d9528e085866ea92b017c96c4ed5a92a3b52a4ec2d304414d76036935ca92b08d41148ec2a9273b8485e822f210d522e295910d0076049425d4fc18cee3f0276ad0711ef63b52a3ac301073d51ae2949402a8c3040c082866ea8b74df483882331da951662928500a8a70e6ca25c463084151260eb82449a932b741088d48a88b02ac0cc541381c602ac4a15411893e140a9cfc35520c14df6118823b1d854d6e0c2814ea6ab14a43a150b7a42a1d621b0c361216d4bd6312852911e9466682a936d093a108a8bac2c90db5445e68684d31a5142ee2328406a07f177452b50338916143c5ac4feba6aa0c1a68fc27725e9347633284b887570eaca5649638096258a669c56f0bf130962ee8aaa981710446644c038a1e30425d8ccf90a2232f25c9c5dd15392de65ad81fb17952d66a6b88728f271e4c1414b578d1a1ba48cc4b47968e143c2888cbe968f33ec28d8cd296870ec463c4b3f8916516259dc36b293a0cf2255c52b0975099613284ab1a85206640c9116895712ac1328b3989aa348a3fbc2f50fed12ae9ad826584ca19b42558b078a563faa3fbc7f709752bd62fc881909dd10de2888cd684cb099421b8d4a91871a9c28894948fef) (ReplayFast.packedGroup 6 0x16be14b94948b5316bc2d4566d87da4e3ab35c35101560672b34c4bb160e4352623c6a7188d3e561a48f94accf35c41b98d749ef714947bd566589222c32623c6a90d56311ab31d6631f5a10bc7895663886610ac7885661864e093ab2fc38d22c559760d184c90271596e2219398acb3009c1f15657888e2d22b2ace7b1cd216847095653899200f2b28c065078d593e02d812eac8f017c33d9646ac9b10acabc85f52c971ff43f78414ac93018c097564787360f1aabcc42b2af158ee33d802525c92eb615f823300fd2e9633c867b175a2e9426884d517552e965d686792c762e925d6c679175a2e942698d4503f22b725d6c6790cf6134426a8bacac8b2b0457184d31595590e23383e89cdb590c2cc859b1cd9590e70b85971c0d59062698c92ac77134c5e04471a47e11c2a49c45310f9516e33c83211c954ae68e2932f1f3f00641e84eb39d66415c843822b1dc13ace7cf8233045a3aca7cfd03104723b0a7cad16f036e0cf275ed45b292513d60dc84f502e13a5e7cf8ebd1d2e08bc7ca4ec1821a05b275ed63b04623a3a757cebd1d824ae47578ebd1d824ae47584a9b94be515454d4ec19d7a08dc11c822d1d813abe1188eaeac7f188c140542d8c3e50b26e7c059011513ce27995c89187186c46149af9b9e26bab1ec09701364b0a586c4110c362c34275563b846608ec7c6469f8c4a1a7a7bac6670cd61722102c2051ee94ae6119823b047240ba7bfd2b91efd034606980d1001a0dbab1cc09701363c14780826b1e0d585e78085871e1958560bd81c8abff47cc1e955f981360264aa152f98136026497c5543868e0d024d7cbb9135d546e34785792c2d0c2e17782a0847f08fc1855481807200dc18054778c361a9c33b84910822212c42385f8a8c71a9c30d851f0ff14f9615482ab27ca4aeaa03c34905120b1c1a181b701c54ba63588d318bba585221bd481086e34c2779c25906924e2c17cc2a901ce02c208ac2f9022a0c22732c3b111c13976a038baa9be7198436086bd0136025ca7a82a70019371e33086c10062026c010809729ea3dbc0064cfd8b2617a2675c61f0c952eb668481f9158d2e86341931528612d2603e8a2188da1c5239cca69177a07dc57c403d9766044c01e81490e724554aff4959a8ee518c5a44739aa861ce2408c655060d1ce633d8cee82430e14190403da5d21afc35a803d095a04847258e5f028644d46e585691cea546c0d1855923c21d748f581771441048601e84ad0d7e1ad409083fb07fa38fc72e8569028615646e3951b03462eb48f081190eba47aa090c6790bdd00f601e867b157633ac0fc8ba0807b00f497481211bee37840a18dbb01ea546c39c8741236220444ac89471b22011c0bf811e92b30ff426d85591be504869748e6512b2392c0a18dcb01ea546c39c87410fb246c43f5881109b6156473a913507e6397c734838d02420f524acce6500ae081c0ef81cf04061dac67e89589ccb015c10381df04061b0435e89470efa0a9a4acc3fb12b2050c71f8e491c8237262ac844309b63f5c674c7e11015256633d895912b633a42ac8e5d1cca3724027838d01ea3bccafc4cfd8d821af41fa9043128e0a9a01ec6bf0d6a153c2b4963901da33f496f8947011637846c8803d028605fca4c8dbaac731afc35a85690a9e4ba433c804d19fa251c2f78e4b1b4a050c0bf94991b9533f697483fd09b6392c405814323b2546c6e54ba58cf633f455f81f9174958de9649554ac6b03a4ade522da45a201ab0ec6212c3958ce8d78588a7031fa40e882b1270158c60e8962f8562085ab16c8110ec533c62028cf11de158ae1f583f11cbd3ab6aaa842d1d592f1633c8bc5023228e2b14c56d267d37a630c8de89a17341c2eb8d0a887b187c21e554382322892974cacd0cf234b42ee8d2299e303a40728406824319e433d84ad009e0e341dc9543024233c455d856d0c3e19fc9745627809e550a510c67b14422eb408c8ce895eb186c208851115e9533631285790c1d169634385a4a45748aca6656258af218cc30756238202462ab10c67b06a209f2b0fc3a709f210a2b0ec1fb0c95586e4c185d2ac3309548b756178c661722813c025204d260e1688982ac2b07e4325552f8c6650d283cc46908c23892829c68f0c66172a765c2112a5d3af68298ecb1d79414e83c822f0456414a83cd03d046a41e2751c06900d601bc75156138aaa072ab08c069055e1ca28aec37305664572b07c6c30d8a0662b06c039006200ac012834b2979582e0ee8edea50b578411a9284ac1319ec29186c8a93303d40d19498ac0f1484294816eac0b1b0c36382a6aadf14acab754b380a652ca584c05d25b12bb65848aed03f2290a5f3c50f091615bc1d8938308222f9ab01c06309714d3e248934eac03189412c8341067a19ac086918b0c2512fe29584beabff1b0435f8196abfb05fc0bc8f24abf70af410c53c988a24f22afcc4c92a3541a6022838f085e41a404055f7834a1cb2afac64108d21b72af9c2cf04cd57c634382112a491c2688583550e1142f6af89057217a08a484355f1abe208dc1169070abe341141189030abdf1b9ca8686dcabdb19d428e87f89f73166c2d08fb89e5f05e40bf8f2e9eff3dfc7874f779eee3c0aaf5d30d2bd3009c0454f7d82f63df27bfc17b1efd475622891d49eef05ec7bb51d5871a)) (q (ReplayFast.packedGroup 6 0xfa411c85c710fa466c22696c51e210a9606e82bb1e0a07948e8426f80ee26bc07191e5055a0b441638f051e063c1c0eb82a5042e1dd43e4826f0bea54847884e558b2e3952015cd8d0b8a16e42e38f190d4a3c5c8cd8e7f0056539c77e402b83ba3c04021823903ca3c1415d809305a200c401586fd01c610fc2328f150362559a37ec1bf29263c52352c1e503ba0b44018802501165b7c78785b907be0fbc78b87732c2e052c35286fd14a15b7e0f28f051e320aec01a859308a25b7c1eb96e12dba3bf2b70c1a3265d5b7e01a96dd2d815b1627c923d2c3d5b062648efca787079478281dd1e0200c401596c50b8a5b049e18f0ead8b00e4b2196c51e1d5aee0f28f0503ba3c0401c803100560aec78c96bb21323c542678f0f0b8a590ab5dc2bb1e320abc78396c12d755b760dd813cadb7118478a56d9acb620143a056d788820e3c20a56d585a6119c32056d387ea3c5a37ac051071a110c03787ff23e655647eb83d31dfa13142c98f15044e06f4782809303a61bd4079813c907f3c341c6883ea54b0fccaf49132a4630c4c91887750fd613249d548419e02585c42042a5935e166c2cc8f0f054a3c62165c59305963c141628f0705a63c6403582ad254a4c02b68c37303995b3e1658f0501260b4c78c806b055a111c39556cd864e056ab65c1af00d60c4c85887272416484c00b821aa163004400990b0a3770b44a388f0282770ab416282c71e063c2c0eb8313043646ec09d559584565652b60c5c51e1e16cc78b80cf0196033406396c11cfe03b4b538f131e0e0abc135823705be1e7cb64c8052cb55b062d98f17008608e404087132d821e7478382af2d8f09ac16f56c181de3c4cb608443088e3c3c2e28f18ad8b133cb61c6d71e29528e09e810929455b060778f1300860204b5fc715100a4e62b5dc0ef1e265afc0758e7f01de3c4cb5d8f03019a5b0c78796c104415b0e0758e7f0346024c0348d7b099e577478a870b241e20a4b4f82bb2d723c2ab60c039019e0fa2b5fc44108865af6788958b1e1d5aee04981a3056e08ac43e92f1088a111c7858f152d731b5c78c56b7899e48e2b5ac2d708d65ace04480f0ad633c4c07683f11cfe577c78b56af888e3c4ab55c5f104cd56e689a8f0d01da022c96f96ab1e023c3c11496731e123c1c3f381fd22c256e478556ab80ae3c041148f0701d608b478b80272d565ab68978f12ad575aac3f654f18ffe1fec8f094f0ad57110404a83f50ae2022c9218027271e3c64b558f0300da0afc78481431dfa15640d1913cad570fd42dc915f07c55aa6010809d018e26bc7888f1701160ff478983f523723c3ab53c07101d6038ab52d54709fa382c1a58174ad4705dc0b656a1834a0acc414569f81260ae439352bf85620adc78392bf1e095a76139912ead2f0e8489751bf873e46fa8dcd1b92d2e3c1a8dcd6770b76490c075806f088202542ac8ff70ff62004414875f055a46e40e6569b8ff621e2b4bd69703465a66b3a8efcad2f571c0378095088220a43fd965aab8f0ab415782b1056a3c1478195c71e3156261bc8f08a5b7068c91cc13d1df91a9601281e503ba0a8478292db2b123c4c78481431dfa156403581a324723c5c1b886a5039a1d641bc80931e160ae4af185c510525a562238f18a47307940ee923905415a4e01881dd1e025a3c0f2802501160fd478b83ef2c2e294495b83f31e26156456b96918a8e1582528cf051e023c1c150826b14a15a3e0f28f0503e2033c0758f07054209acb4783f507de3c5cb0b8a51846e2942b47c03922c95a368b280cf01154f0e84c93c2ad17164c111483f8b2e585c8b1883f0bc150fea1f808aad134684780568788c2587ab42d1cb1dfd5a0e1c9838f1e1e3c34b40c3ef1b9d4d660499358acef068c0d096771df959fe04980951e0a3c4422b91e4909f0afc22885a12cf647fc427567b846208a41178f171e0239fca38876b1e2551c615f85a108a2596c3ff880323e620941e983d70c5a0e2c1c984c52cf547fe2d0845123e6484c1e9801b1e3545c60d38262a083116c03880ed213226bc78b8f2d87fa11fa131c59904620ac479680930122004c7828eff22e2085c19c82cd04d21dd413187c90be218b2796c2b100da22049128f2d23fe073c0eb88251e0209a4782862d208243dc8bd85f1066a51c25d6c59903fe2eb2a90c45f00ee166411882b123ca3c148fb87750f9218b42f8941ca70b443c57452b181e2069484c8f0a83ff000c00981fe8fdb42fc788456789f21282242d2b11df90b8615a844300de59fc3f69521046208dc7818f0123463c2c0d282e122c60e2c00a83930e5a4e1478887c90aaa159c78a85f129910b86b3f87ed2a4208dc78082311e06468c78581a5056a0b84134844300de1fa48f988250e4e159c04985f1090a3c123f6c7ed046208dc7818f0123464b861b98f0a8fdb165c15a84430fda4b841e947ed856a165c22187ed07ae4b8695287e88fdb0ad42cb84430fda213e427862e8fdb0e34786801b00120ad4b3f82df04d2165c221920f242620f404082170bc639fc781805925c23c041358f05090a17c42b387ed0ff61354239567f8b2e0ad4221967d8f2a1fb4317567b8be23c44a648f14acf30684b3bd1551dfd59d60a18f08ace716841c6845107b159c683695308f3748dc1b981a50f3559be198835122f5) (q (ReplayFast.packedGroup 6 0x1bea109c02b1e06024405d8eff036a06dc0dc8efd1e163c5426396ca841f1c540ecc80510f10706393920f24f9035e2c981c11e1e04e478980d71cfe083c1fa83ef1e2e3c342ac81d903823c3cac581391e2600ac781806d033e03747889663071e11bc3ff87fd0ff61f6c3f7882918be105415b82b11e0217c47828f0703be0a14130420f83823c3c06f83e681af0f840158f03057a084c1078f0b151e035a1f0c59303823c3c0158f0301be0f8478688691e2e08cc43e80030df90f860158f0300da067c022927d0dfa1c2c10891d9105202440088eff026a06d477e41d9812a0762152c07d00120f4a0e0c1391e26110c0e08efd036a3bfc048819f00563c0c03681bb1e160af43948823037a3c5426293bc838304e478996d9038104e609c8e7f054a1d041f08efd03823c3c1f995ac838300ac781965d03821a921f0c13906bb59d473f42a58fd656b41ae8f17027239fc0158f0307e60fe47878f0d0b364eac26284c9054a3c521aec1391cfe0ff4ad642a5837a3bf20f4c44f0e923c3a09cc02b1e0601b40cf82a51e2e04e478581bb036e06fc77e8eff23be3c5404881e906ba3c3c3a48f0903fa0f847838f0d056208bc02291a48e93114c2258f1922963c421aec1391e1606dc77f8091037e3c540dd8efd23be00ac781819f01ba113c267937b26ba32648b08f07056e1c4478292870e563c020f4c3f707e23c3478780450e924dea09cc2a51e2e00ac781819f01ba0af409c8efd036a06f477f8f15012207a4783911523421d641ae51a180563c0c036819f253620a47888453089e3c6478783f122970e849c7511586e21e120f4c1391dfa06f478a802b1e06067c117837303d20d762a981cc83d304e477e81b51dfe02440de8f1500563c0c15e806d033e1d643af88292a32113c2c981e91e1d04e60158f030626067c1ae91fd02723bfc0dc8bad898e3c521aec02b1e060c4c15e819f01ba1cfc3e38bad045e3c1c3c2837106b92eb60158f03033e4bc2395c28507990a96152802b1e0608cc0cf872b1e1e166cac382bd1e160704547d1b701051cae3958f11012a0a9443ec02b1e0608cc43e8f1501061c2c90791d925123c2c0dd81b71dfa3bfc26391df2a891cae0158f0304660a940cf90bf07d63c34022872b1e321bf415b8f050c16507237ec02b1e0601b40cf91a501223bfc0da81b70df91cae11982bf1759130e9838266854b00ac78182330e563c6443e8f15089e3c3c15284c290fb00ac781819f037a06fc77e92f11e151cae061802b1e06067c2298f15037a06fc37ec4851e151a961898f0a854b472496e91d9018600ac78182a50b2647dc10b82191e0a073c00b86a51dfa0c4c78581bf1e2a131c42e46a5833e037c06e81b5037a3bfc78a844b1e220e84305846d84ce10a4191914a854b00ac781819f054a3c2c0f48f15037a4bc477e42a5837e3c540f4c44b03b3562c78841c1833e06ec0db81bf1dfa477c9bc8f1481af06ec0db96851df900ae01581e91cfd00ae0e080d7036a3bfc0dd8f0b0056032c06e80810e161c4c90a879d23a256340e781dd1e0a3c049d2824925323c1a0e0c0dd00865a2206bc1e91dfa39fc01582a51e32035c0ee81e51e023c1402180810e161c4c8ec879d08da3c2c0e093a503b111b60cf81b72786477c09b42a580561a920f4c02b2b1a03748e881e701be5a4c78781e91dfa132456641e99e0a06ec0da81bd1e163bfc1a28f15064e1314547402b80563bf4b3a81e880575634782809301ba4744012822500d6032c0f4808b054a17141f9802b1e323c4c78582bb088e156423695f6854b03748e881e92b1a3c1404981dd1e0208942c9819f1e1e0a942d98f17046e3c2478384c90dfa3c4c22183d725721f9c15c91611e1604dc0db91de8dfb03748e880cb099208942e1958d1e0a024c0ee8f01039e164c03580df226a3c343c2838d00a24eac1bc87e30de6477c24081b927450a96787958d1e0a024c0cf8f1908a20aec6f641e981ba08940f48f171cfe01a40cf85930b6616e478c8f0f08a20a9477e81bb036a3c2c77f82c101221caa152ce7f019603748e881dd1e0208d478382ef1cfe3c2411a8f0706f20a920f4c1e91cfd076678b81d91e0d14ee262955b0a76208c3f346a58c52032c06e91d12b1a08940ee8f051e02024c15d887d0dfa1a9473f487dab1a3c1415d809301ba47440ee8f01044a067c06f887d2d263c3c2288ded89924ae243ece7f038221f478b84510b723c3a152c1c11e2e39fc785819f01ba01a48d0958d044a3c0478285b90b663c3c78c84512d3e483caee41d981be032c06e85b31bda0bbc3208227069a07620e0ce7f01ba539c15281c11e3239fc785819f01be03740348d8d24523c04021920123a2563404085930b8617140e78f050e16483c8cd8f0f05725a7c90a8e93089e3c4478a961f037217c4b308efe854b070478c80dd1e0e39fc11d8f0b06e60acc8d08f0100864a14134826b1e0a079488a822704c23c3c2c9860b1d263c420e0ce7f1e1603740e08f07047621dc3cc91a1241e578478041c19cfe070477f81b9054a0374a4994e784725a22a49cf1508a648a4780887d2b1a024c78247c9850a0bb20e0c2a5033e39fc04881c11e1e165c22886f703d3035c11c81dd1e01070609881510382024415280df0c5239fc6c680d7007207a40ee81e51e02) (ReplayFast.packedGroup 6 0x42c08480bf1b1a1ca43c1844308823c3c78883032b151e0e01b810902160a9438881071dfe06ac04880bf043e3c0c0368729005e00a4015843f01c61e0c78a877106a600d46c68f1325aa03b47838e7f045e265c78784491e223cac2c991f71e0a182c1304f2b8c82181c368866e932f363418196b1132d1e0e6c68445089e3c4c78780ef0606265cb588f068b7f17c41308f04854b3c643c181071dfe024405f81ab043e3c0c0368d170e5a1fc49128825006e0a9478a85bf0b4216647878f172b160f948d08f1107da3c4c273924d1e1916fe05f95830be216fa152cd17006e26e47878f09043e3c0c2d0806d020e3bfc04880bf03561c9c90791f302860a9473f4d1788a21134b5e47838d1e1e0a2dfc1071dfe06ac1a9821f1e0601b408480bf006a098478281d7064e16fc124824f1e1209a42fa81431e2239fc2e393590456345c78047839e32041c77f81ab06a6087c781806d0122042c08480bf01e600dc01a8d8d0cde15e41308f0503ae0c9c2df824f0bea3c442e38729239e056c27191530dc1171e01b843f084516fe04880bf01e61e0c8fc91cf24b6056c228844d09c63c3c8b98f1084c3099c7958260866316fc2e3866e8187105c19196aa817f0ab401a91d1055a03cc01b8023005200bc0158f03057e0af415882b71e323c2c7838f05017e5a9c73f921d064652b419c83311dfe030c8bb8f010dae1904021822b1e2a1b4c914849f08523c44943950512e948a62c98d8d0cde0c0c7878e93125a3c42061cf03057a3c2c15f8f192d863c0c15b8f05057e3c643058f110be20af4785921d06723bfc19182b11e0e00ac01782ad017e5a9c73f80c301e6139c4ba87470e9a483c3f88417001201f290ecf0305623c1c015802f055a02fc15e8f0b0052038c15b8f05006a45ec173836e817f3c0c15f8f1908c63c442348f150052487478982b71e0a0af478580c3017e0ab407980350c72099c19183391dfe139c4ba874d104e155429c521d857e3c64015845d257d486e36986090cdd47f636c86630c19477e034844503814756223846b1e22598c3cf85f5071e592a8d5c1a724d146861f8930ca297111c228844d1e263c3c788809d10bd445622382c10e4d1cae38587e10e1a07f41f883f71e163c3c78682bd071a1cac78281d726d603cc88a82c91e3211442d083d2a22b1cac78281fd1e161c443af870b242a00ac3c283cd06e209a49238249034a0c8c77f96a3038d1cae161872a90d308bc04046f59e1e21a42c985a11e064c3c78086f510f121a6787838d08860f4c8f987ff10f120fe7868f0f071a110c037809d005611844348f19107e01c407596a7256e4aec1638f031e0a3c2c2d081a52bfe5a7a41fc09d10d23c647878f0d1cfe235c2c9883e91af110c70448699e1e3c34015846105925a9c73f84432a5a110c0378e570dae3c147858093034a0ae40e045e18bc2596c78745e18b8221e478a45c19e1a15642e083f510d239fc78c80452cad17061d0855908d636342048473088e3c6489c85e109f23c04b2185c122ae564a434c55908d6119c03b82d707ea16c44348e7f01e23c3493e87110e2a1d7c402879f013a4ac484c92e103991e7e2358f112cc6110423745e188d6119c03b82d703e217841fa85b110d23c343cf809b013a58e4150966311ad1e7e23582d70f3d1786235807705ae3c5c4d785e10f3f4ac488a45e19e2e08dc4d781f100ee0fbc78696170bc23c2cb5a90988bc3156423588770f321e7c41e88050bc211d42c9958b2cc5445623582d71cfe03c411a909925c246aa821c46700560b24b538021135e410c78b4723898e01b404a81a7088a156401582b10e461cb490d91c502ee209cae28efea08303ac9314fb987fa03bc01580712d5237b478c808b004e16ec786876b1e023ee478181d120824c3478750418e923c540d391d52cea3bf426795b89f7303bc1fe943e9bdb0b2490e4c5f845208c4780876b1e2d20fe2d0883e948f17d4318487d857653aa41fd3b31e051d26076845b0d4a3c3c038802b0e923c5c4d780e310fa3c1c41f904105a60b3c7858f031e0a06941b981390b3647dc3b8875f250520fe7838f1701da3c3c78c913525be3c0411b883e90fb01c422d80ed00563c5c4d780e31e1e4adc1648f031f72173409c8aa88e9303b422d86a51e1e01c4015876b1e021d2478385bb2d523c3407192b7213a0e341648f031e163c640d2953b2cea3bf426495b88e9344d43b580ed08b61a94787807100563c341c6887d1e2202740718f092b8e0b5c78081431dfa068c264893908a23c6416982cf1e063c1415082290e9124e699783d090fb1a9478795c7012a112478481431dfa068c6f6474984d6291a37ec02720863c1cae383a11e2202541cc8f0d006e00ac78996630882156423789390ff64b6c41446a58a660e841cc8f0d0d4a598c63f46a58a6603b4af443e180560ab415a96a71e0d084e18993972bf504e611682311e021df478340d7a4fa3c32015c02b1e0604e478980d7088a3c540df8f0b037a3bf418981b923be156435292c481af04e4789819f01ae3c2c0dd81b7037e3bf48ef8f15098e04dc0ec874081af04e478980d7042600ac781806d033e0af4394875f07c23bf40de8f150aaa0734352c0cb01ba0dc41b982ef1e0d0f860158f0300da084c0cf82bd0e4e484c189821b002e)))) (q (q (ReplayFast.packedGroup 6 0x1db4181859323ee59d473f82331e2e0c3c2da8f0e861f3c0c036845124b50c0e12780c303563c1c1628f0300da041c77f826f012202fc68b925a854b00dc1f4424f820e3bfc06181ab1e0e0b1c78582c31e0a0c9c1628f0303ae09bc07080bf01e600dc8fc91c7049e056c2f885f509c610a478841ab818603840858109006e36340d58f03054a3c3c19883e8854b06ac78196751cfe114401a810902160a940838eff04de024405f80350446164c37b42a59b1a08ec78b82230b6e56ea0d5c0c3019a008c0d5822f2cf608c473f8f0f10c23c5a0d5c26f018603840838eff012202fc01b81ab1e2a114c1528e7f109e3c3c18185930b325b4c1f1430380da48943ce93591e0a0b3417441ab817e00dc01180350356111c228844d1e263c3c78895532d2e46847868e7f1e2e390c42087130f3a4ab416f41ab80da09bc06181071dfe02440858109017e00dc912879d235a06ac174c8771e150a96137806d020e3bfc04880bf0e4e030c0708037054a47fc78742a587d2164c03f41ab81c203341668f0503ae3c6c0d58f0e84df041c122c1a11dfd06ae0158d8d04de3c5c2da83e881870ba478782a51e2206ac78c821f006e030c2238d170b8e3c4c2bc91a120a5030e0838eff03420c0c1528f1103563c6412280c3043e3c0c0368091017e03cc01b80350e5248948e7882526b218c478285f108d90c0e1748f0f054a3c442c9958a85d306ac78c8245043e3c0c0838eff017e168422882e8854b06ac78c8245043e3c0c0838eff017e11341528f0f0b420ba60d09586854b06ac78c80c3043e3c0c03681071dfe02fc01b83e90b26068445d41ab848a030c0d58f0b043e3c0c03681071dfe02440858109017e03cc01b80351b1a1b4c36b866f1e2a06b41528f110896139c394872d239e1fc44ba832305d2099c78293590b261902174c5f10af23caa122c02f018606ac785821f1e0601b40838eff0122042c08480bf006e363418a8f17048a3c3c43f83ed07e20fd47868f131cfe01140d0807d23be1c2c78a88290dae5a52122c02f005200ac06180e303563c2c10f8f0300da041c77f8091017e03cc01b82451e321684b3d84511e0e5a9c0778e7f1e2606847848729244a1bfc1d791cf104a3c44191815b09c618c42f88428848b00bc10f8f0301860c5478b81ab1e1636341228f050212042c2d4921b0c81091601b81070212042c061802f1b1a087c78183151e2e16a44cb81ab1e1601b477f8091017e03cc369866f0dae3c540d687290e5a473c41187f1048a3c44152c607084509160d68d8b1b1e0e4c2738975082e104c0ab83290bee17cc28f84cd0a79030e0d58f0b043e3c0c03681071dfe024408480bf01e6362c6c780cf087e030c7828245054a3c3c1748f1908d2118c78a8f11035a139c1c987290e4e1cb48e791f30fe225d40ab83032aaa105c20983290b3a168c18742e9acf63c1c78483af06f245bc17442a5848a087c78180c31e0a075c21f80cf03563c2c03681071dfe024405f80f308ca117c2338f151e223c640d684e70bea1cb43b787f106464e44b418e7f045e3c241d78f06848b087c78180c31e0a041c77f810b054a3c3c232845f08ce3c542848f111e3206b427385f5048a2b4a152c21f1e06030c78281d7087e01b40838eff012202fc0798d8b1b1e0a9478c846908c63c5478881ad09ce0e4c39487270e5a22048e791f30fe216742d1897502ae555420b841306520c3e26585f325810a960eb843f020e3bfc05f8f1b0b421dd49ac87eb035a0c0c78a839308c23c42061d679087e033c0d58f0b043e3c0c03681071dfe024405f8729244a1c9c39691cf235a47cc3f880c31e320a9422f8f0f0b420c0c00d8f1b2cf63c1cac482ee860710fc1e942a5820e3bfc04880bf087e087c781806d0e52473c39687f101863c6439391f301e600d4788824504ce0c8c4ba8f1508ca3c3c2d0839307a509167888f19087e024405f806d0e5a1fc4393920f244a20942f8824509ce3c542328f0f0b4218b2122c43f006e008c20b8393071e3c3c78683c507de0fb473f8f170466020a061c43f01e600d4233846908c63c3c78a8f1109ce25d41c980c28357087c781806d020e3bfc0488109017e03cc01a835303560a943c191cf048a10fc233846908c61cb47878f151e221fc4273897507260c9c2df8416848b1e0c8e782a5020e3bfc1a9821f1e06042c084802f006a36341228593060616a47878f17062a13941878f0489cb06ac05f80f3006e075c193935923ee056c224876d09c63c448fc84290be2093a18ac02b046208cc78396a71cfd0c3e3198260848b1e0c8e782a5020e3bfc0d58353043e3c0c085810901e600dc01a899724520914788921d04c2454c78284e32d99091601b82a52452041c77f8091017e06ac10f8f0300da04240858997244a49ac3c187c5239e0d4c07980351b1636348b982611e0a1b440eb83271dc60924337824502b60c54187856b0c3a13928b9c06d1b1a17c4368866f0c1245ca914c2a5020e3bfc04880bf0356087c781806d006e042408589970e5a1fc43c191cf06a603cc01a8f1524523c442738975064e3c1413085f11e57105c1c98f2aa4533bfc211921d80da17c43059173a8923c124cbc9971e2a113c795d6431e1d265e6c696431e1e3cac2248f108f070a940838eff0356087c781806d0122) (q (ReplayFast.packedGroup 6 0x13f4788809503fe3c6416a8f0b035e4aba0ffc0d71dfe06ac78a84fd1e22138c0d881351e0601fc78780c31dfa02fc2d096cb25ae3c2c2fa82cd1e0906c603f8f0f01865b0209ac21f026a030c77e82d11e1606bc16541ab83563c0c0618efd036200d411182cb23a106ae0618efd03fe0c4c0d58f0a83ff01fc78781ff1e3216840618efd0362133c05f80f32162482a0d5c1ab1e0e01fc78780d71dfe030c77e80bf01e63c241bc91411e0a024c0d884cf238907fe0d58f0701863bf40d8807f1e1e133c05f80f3059247140adc0d71dfe00dc01a8093012a3c140ad8f108357030c77e81b100fe3c3c26780bf01e607fc78c91c5006a024c04a8f051e2206ac10ac60b2be507fe0618efd036201fc78784cf017e1684b3d813a8357035c77f807f1e1e030c77e80f306460ce47858313267a4c141ac415b88c6182c133816b085104ee7b8958507b1035e03f8f0f01863bf405f809101ae3c542278c9881af035c785813b2d71035e0d58f0701ae3c0c0618efd0626056a0d5c13b1e32035c78180c31dfa06a4048807f1e1e02fc0798029005e00ac16481ab01c603bc789844319321bec1818f14835704ec78c80c31dfa06a4048807f1e1e01ac05f843f08c611a43968f111e2a1fac1c984cf07a1056e0ad80d71e0607fc03f8f0f01863bf4014802f005610fc22180e31e2603b442b8e7e82b704ec78c80d71e06030c77e81a900fe3c3c05f80f3006e038416a82cf1e163c141898327035607fc0ad844909c63c4431d84288277035c781807f1e1e093c10a807f1e1e035c78185a101863bf41618f05099204ea10ac07f1e1e035c7818215049f213c783421581863bf406b8f03042a3c241898f0b00fe3c3c22881a9017e0244035872d0fd64894412925b238e1684079803700560de41b783230c62056c2f884e324a639fc1778785019e3c4c214929f1e21085603f82151e1d035e06b8135806a088a06bc03523a6164c78580d71e2e16b42d98134842b11440ffc0c31dfa02440d480f3017e1bea09ac07f1e1e3c6422880c31dfa06a4048806b017e03cc01b803523a2563492d922501c23c148e38825064e056c271923d08520c3a06bc0c300fe05442ea80d705a6087a06bd5071eea1724334811080ff030c77e81a301863bf406b824f1e063c241898f0b06ba39fc10a81350b2601ac05f8037004600a4017802b1b1a0ebc0ff8f0706f20dbc34794ad00fe08cc1158f171e0216ac2d8866f1e32043c77f8091244a209431885f105d60d248bb407f81863bf406b83131e1602fc09a8593042a0d7473f8f0903fe3c1c1bc93591e0a450477f809100fd07fe1ae8e7f042a04d42c980bf045e07fc03f43af858e0b347838f05045e4d62127c35d1cfe085409a80d701863bf403580350b72488cac691d11e2e3c1c78282d104763c2c0d7824f26020d543ce959686bb04d42c980d701863bf401a81a3075e3c2c1898f0306ba47441f996cf1e250ebe1ae80c31dfa068c10a8135005200bc01583df07ea022478b80e305aa0b1c1688f191e0e098c781435d806e008cb464331819e459210ac21506623c2a10ac2151cfe030409a859301ae030c77e8037006a0c4c78191d12d9e5ab2198c2151cfe10fc01b8029005e00ac19880e305aa3c6489796ae8663022407686a51e26111478a4303862609be36b8f0a842b030c03c8148826b00dc1f480c31dfa02fc079843f08ca117c78a8f11036202548e280c31dfa11945d640d781ae119478a80c31dfa10fc0d880f3017e117c78880950df5035e01b9165026a458438882151cfe035c781826f1e0e49f4aef8f0d2ac63c5a137c035005609bc162833081af085473f813522c21c4439f91ad01ad085609a8741100a0fcc1f78f131e1a15643cf85e11e0e09bc821969481af02fc10a82331e2e0fb406b42158102001c10a413581863bf40d180c31dfa03cc09a42a5919a559a137c0c31dfa01ac05f8037054a0b1416382c31e063c2c78281af012609bc39342a581863bf405f80f3005e00acb538e7f034604d437d916100061c5a127c24f1e0e0a941818f028663452c78c85c504410c0e162821e854b030c77e81af012601ac05f831306ba10fc23284670e523c5478c87c512d9093e0618efd035e01ac05f8037049e3c0c1898303087e119423393011e2a0ebc78c424f849e3bfc087810d006a363419882a501c208821d7c7c712d90a966c6824f1dfe0434087833105490d760618efd035e02fc01b8313060709bc3e1835e84df484c9948950849f03cc0618efd035e093c0ad84e3060609bc7818313006e0fa42c989510ee21f141ac430388ca117c78a84e71e2109be05f80c31dfa06bc035826f2602209401b83031e320a942c99139061f291c788426f806e10fc13783038b8a0fa2137cf19089a44e4788424f81863bf40d7809300d602fc01b8747239e483c394843f03563c0c12782d31e32111c789826f07c644dc89983f11e1a39fc7218f1684df0b4c78c84471e2600dc2dc8f17225e577c73f424f887e00dc014802f0056038c1f485c51e32111cb58916483571d2c3e3926b0e8e484c0eb83130492085416d924a8187030c0d58f1905923c1c1698f03049e0b5478580bf1e12050c73f93090105093e117835c835709bc06181071dfe02440858109017e36340d58f0705860b147828f03049e) (ReplayFast.packedGroup 6 0x4e47878451226a3c341c683d30fd246b410f8f03057e08644278f072cea3c2477e83131e160b1c820421981da02fc78b821912a208c41168f051e0e3c0416187c8843f087c1138f05017e3c5c9d993ad1e0e0a84780823704d6294a10fc1391e1e114405f813b1e2644d4786838d07a647cc037862900fe00ac2e6821f027a3bf4ac691a303463c14b4f8f0a843f18a405f81390b9a563405f8f1702763c4c89a96171e0204e478784511e1a0e341e987e323f203b44d7802b1e0a29440e992b7058a115c78882ed04d221f209dc13b134604e478780bf1e2e114403789af2cb61ffc40291f307a60f5c1c984c509923c4478a8efd043e11841f0872c827704e478780bf1e2e0b8478380eb08a218a44d7802b0b9a4adcb2d87ff23e60f4c1eb8393098a5b6c7884139817e3c5c09c80cf08b2117c7898f1102763c1c13183df0efa373c921961718f5098e09c84591e26119478a85550ac2351a09dc13908be3c4404a84651e2a069c22c8f130aaa10fc06782b502762b9446483df227a373c921413b85ae033c07080bf1e2e08c411b8f031e0204ec1ef92de827302fc78b826302723c1c11882371e063c0410dc1dd2b2504e613180bf1e2e26bc1f08071005603ac95d96a7256e3c141638f030126075cb3a8f0b00da04e477e81a507e60c4c789821b24264452131c0bf1e2e26bc01582631e060b2c78380eb256d0b2e1318f032d260b2c78a91d31e1606941b983031e26111c46688c9234d0b2e05f8f17135e0f8416591d31e150b2e229967d10ed098e05f8f17135e0f841318f15034e0b2c785830f1e0e0ba443b430f84c63c540d38453017e3c5c4d783e100e200ac07592bb26b23c12165c453017e3c5c4d7802b22e23c1c16396a684c759dc05f8f17135e0f841658f0705d221dc7858263088e3c4c181c3f30d490ba603680bf1e2e26bc038807f0f321e549098f6d042e3c7478881cf1e020e8402b803a859702fc78b89af07c201c401580eb25765a9c78282c71e160b2c1899698859747dc3b887c50eda1fbc075807f005621ec1af8eff06461ecc27184fd1e221134b418874849f0ac4221859b08e61ffc8f992131b3d02f605e81a3056201b405f8f17135e01c49348f150d4a02241f7824f088e110478c8f1121321704785959f1005093e158806d24b102f61588095017a004c78883a108be11cc3ff92132652085a05fc0bf05963c641278f0f07ea1bf49c7424f849e3c1cae396751dfa02fc78982e38886068c26481ff002a4ae2165c24f1e0e571c05f8f132cea3bf40d1806b088e0b2c787965b099253c2165c3f505960b8c78183f50fda093c78380bf1e2659d43918efc85c70fd42dc915f07cd093eb5482e3049e3c62171c0bf1e2600ac82182451e1e46e4788424fad52093c2dd8f0d017e3c4c1fa8f0f0dea46e478a883f1e21093e2dd8f0d2cea3bf412784c9098e3c3c165c6a51e29093e05f8f130ab2111cb3a8efd034632442b086a51e1e46e41c689391e2211841f040bf817e3ee478340bf817e0ff407695ea817f571c2ea80bf1e320ff4b3a8efd0e923c5422981a31e1e18ac267802500b24cbc7869673071a3c0cb4583d8848b118c16496a6843f00ac0d381a11e2a3bfc23096a509fa15320ffc1a3099224e20f4c443263d06c6221846924f23c520d5cf0f1e060ac4037843f00fe00aca388f1908c611a47888f15012a0e4c0d3872723e65adc1e8413b9e0e119c22f8f191e2208840ee81e51e023c1411b921081af11441c68938817f06c478b85b11e1e164c05f80ed1cfe04ec78381ab1e0608bc15880830de21c4c06b879d05c63c541b9826e836302fc0768e7f02763c1c78b8f0903563c0c11780830e261e740d883f107ee3c3c78688771e161b5c78a80d7034e154c29d41b1955217b418f8149152e29840988a7706e60bd4184868724a106ae0668c68817f117478b802b03623c5c784813b1e0e06ac0f48e7f056201b422e802b01061c44389875f0f3a07fc1fb8f0d008a087c43b8f0b2682038c05f8099048902fe22e802b01c659fc05f91a4843f0b5417441ff88ba00ac24188b7116a153c07182d51e160694b6841e98c560ff40138143271e3bf478784c9154906ae22e802b03563c0c1178c5f1cfd06c678181ab85a616cc48a415b873259b209dcf1708ba03bc09d847f0b663c0c7dc8e7f0b260fdc78680451e1207f4785807d057a1c2c39591c92b2a3c0209dc2c901de3c5c22e802b0fca24547818f0906fa07f478582ed034a0af4312847f07fa0fdc73f8f0d008a01f43958f01055208ac95d8073090904d60d3929a81af113c78783f103d1030e0778dec817f01fc0188021006602744d78f111e2e112478785b107e2267a03fc03700fe3c3c06b8eff017e10fc22784491e2a3c4427e8420817f07fc09a8f1902b606c40618efd017e03cc0d191c4826b06ac78a81ff036201fc78780c31dfa02fc079802f005604d478381a31af639fcb5384611e2202548e2413580fe3c3c09a8f030b4206c40618efd017e59ec0d1813a83ff06c409a8f0300fe3c3c0618efd017e07fc10f8f190b425b2c78582c7059a3c1c782967b237647dc78987750fd64accb398f1122623c3210fc1b1026a3c0c0618efd017e03cc16a82cf1e163c140d78313259507fe0d881351e0606ac78a80d71dfe030c77e80bf01e6))) (q (ReplayFast.packedGroup 6 0x4f6c3a94eff84ce0a8277ec2bd057241aa773c92d0a013b8e33386610cda130a765c1092db905ce0b985068247048c095803a9cff52bc8c14e0d834258523cac5790f2937b60d095608b7b01142de4d9f869258026c7c511269d3636049961081b700d406d4d8b869e4f8a6bdc51d1fcd345e117928e99d311249544ca788565b5a241c0ef0905204637687f08dd71bac4084ca58dda438a64ec5c52da932660778e0c992315e48294c6988ae432262fc4c52ab5303e0bc9550975b01d4aab46ff8dca1bfa554c523203d2a9e047959c82eb06d40ba4aa581d23bc2551c52709812a869eb85ee952f0daca874a7780e2545a2fec6a90bf929861a594fe94a3186464e464f8cea193a523c68d27c1036e01180da933f14a4a7e461d8c3a329a425c6771095263e310898e932f18646074975868e527a4b6c54b28792546101820703be581249cc3eb0f1d0c3e27e830e8f9701843e5491583525752484c26d2bad22ee02f839b078922de0db91e4916b0b3c3058fa08a7314e440f87589103149c374855e90f70b4411248758d0e3b2a430c4092662101a427c5271083252c7d984ba86071bb4294834f21ce0c0a41fc3bd097120ee289815316b12066294856890231a3486045a58ada16923f8c5270ac51fb60f18ede8f9315a489a81488907117424147c78d721adc30986110cd21b2c28047c58f8a038c2a595ee8f8b152431c924e8f87028428f911905051e7e0fa81f717851e563198e250c2a18946d147938ce619d4643457b8af215ec1334783812648623bfd48104e51dd6a1b90e48ee341ac193907a8bf3104440c85f88edf1a0c3b6c671245d1d2e0fc858b8cee1f5435988310f56162a3a4c62103f620b43d1858b9022162a3a0c52b033a064c1a595008e574c5c64646858346072232cc56d0d0a1962391c2f71fd51c5e2d992008dff1a3c2a2863d0db105ce0b681730372140209dc44d02751bf6774842d1dcd1bee1978fec8def09cc8b246f585a2432a352cb8107622e0a315caa715422a8a2fbc433085e43d22f9c6ed121117b626d880b101a1f843ae83d1018207222f1c44f0aa613141e88ce909b5178634786dc8b8f4c8436e45c3a27216fc20045c1846a01ea2dfc457084116f6383954a8b6f47ac8d991e68b5b03dc8ed45ab8896487a2d1c0df25e516760cc805b032d14f6030805d033514ee3b2864d0b111426080816e89cb016c94844cd80b602c2265c27307c91216a29861288db150c7bd442983f20d7c1864417867213ea1f1c7930b150f86312825906920aa21ecc67722590f5e1d89382875f193488e437d86a2065a1afce9f0b190d769d88edc86b34d8419e431599a2187c69b430f83722c6a181c6ed069e0e0a05fc075017d0ba613d877f060d0b863d29484859703ec831427d8c4a0964309426f869619ec13e42638d5219d4819424f820255a2122c17f22b9087e1a7838483631ae4a7941ab836e064a09dc38f242d04e665293b9196500ae073828924d900560158015029102fe0ee91be80ff0114040402b80fe00ac09e40bd88ae4b1a045c3cb0801005609c8593002a022c1228f068117005409c8593017a3c3c0458f19017e3c5c4d7807100fe00ac09d8f1308ba44d40718f0d05a60b3c16a8f031e0a3c2c1189231247104ee00a81390b2602f4787808b1e3202fc78b89af00e200ac221813b05a6038c23181b11e221ffc1c995fe802b02fc78b80cd01d63c1c0d58f03002a08dcb4440158272022c78c81ab1e06170c2de802b1b1a0054a518efc802b06ac78180eb1e0e03b478980bd1e1e110c09c859300de01c403f81a3043e11cc3ff88030ff647cc3ce83d303d20f5c43b801507263c3478588291e220164b5d9410843f04e40458f1901da3c4c0758f070b2602f478780bf1e2e155478a821f056609ba10fc1a3088601bc10f87e1105200541e9421f8346110c41d85e309aa4cbc1eb41ab817a3c3c05f8f1701da3c4c0758f07019e03344d78315043d04e605e8f0f017e3c5c4d781391e0606ac06680cf01d603b418a8f071e26087e2ac824e835702f478780bf1e2e04e4781859b01163c644d78071005604ec10f8f0682773c0c05e808b1e3202fc78b89af00e200ac09d80e308ba06ac789413b817e3c5c11880bd1e1e166c0458f19059e0b547828f0b027647da122c0bd1e1e022c78c80bf1e2e26bc038802b043f030c164824505de3c4c0718f1106e2110c23483931e2a0f4c0d385550fce08663af81cc8273022c9008f18817b02f40458f190272119c04483e6817b022c78c90431e0e02fc78b85c51e0608c409c80ed1e2659d477e8559017904e60458f1920863c1c23380bf1e2e26bc038802b01c60ab416982cf05aa3c0c7828f0b0462075c09c8593042e04ee909879910ed04e60458f1905aa3c2c0d282cf1e0a024c8218f07017e3c5c1698f03046201b4156813b1e2621dc3ca882908823c441d09642811702fc78b89af00e201fc09c85930b32165c7818f0f044e3c1409d8f13088e022c780805703ba00ec1c5839907423c34b268f10811702fc78b81390b2e3c3c2cc8f030b26022c066968f0441022e05f8f170272164c2cb8f0f02763c4c22385991e06089c78282bb135e00ac04583ef1e1a156423991d51006117c3ce92b71e0e08dcb63408b8116457cb2c413b81da4a9209cc13b1e26) (q (ReplayFast.packedGroup 6 0x19e43718ca08ec30f043b0865d0c1a1b5c3198b438272179c7378dd51cf2397c2738c9b168632123b0c25706a6090c65086e5196a31fc3c980b7171a32c443992070ec230a461684d7186132c630f8ca899431b24b378a04992b0d248ea47c784b251b413e47839ece495a05bcfd3066602dc65194d51919127e1a58fa8872f007c24f956d00750cce2908f2a816f3f4c85c8fd31d8e02dc816801f0d161b8c29184970d3a4d3433d90b128d219bc2838337207237c2104c01f072d02de7e980b702d3148c79540b79fa6148c24b8169194202dc2834169803e3f4c9a68c952162148c24b8ec70d8a328428383330c2502de00f8fd3269a3254858812b1d8e05a40b284970cf61a9c650827d196219bc17e833706763ecc3e3861508f6411c31980b7041204e42f382211b9a39dc6fc8e2b1b4e396c7388fdb035e11040e982b904e21e0a658c01f1fa632845548549269a42c40958ec702d205ac35786670d1e1b543688fb307ce0cf4306825d044e10e489d8139007639f470a8e5b1b9a39ac1c582c1035e16848b84ca1a8d23f4a64ac6a71962328426a8c94a0e718cca9f50558a8246d2823c36b0c761b6a81cc6330bd540b63538cae9fa71aa464f4f8da92e199429095329ef318cc47b4f2b8a82452a784c6250d913b1e3558c2e9d73007c9e0905504aa127a748c5790c66183c35b88f69d0b17ac7fc4dd98d5244a24d5c33902e1232e2bc86250c2a368ca0a46fd8dfa3a1200fc01f11960c7c97548fb85ea044c8cb48cb91f6232a4d0c61f00e5266e376834f0711261630d902c923708a46b748fb91f6246a4b9c6a90ed925be7c68e9104563e1a4b2c51f0ed9254e75c903920ea08d4763493d8cf62466293874291f7246408989ab127a21943d1899111f524f634186950bba266a49ac523215524161158fd291d7110c1e848ab89c6108206cc4e302ad03261aa94f7221501de0cb911f032501d62f48eae803f007c49e40738d52544a00fcf79003d01c617a8f2a803f0364064807500e20bbc4b78077003e266c03983ad219a22ac465895311f6261428f861f0d521d2a45ec2f50d524562039c99b25d601cc038814902260c844bc88cb11f626842b6842880ef3c2449a807701b2032403a8dd911d625cc4bc82ef117a259448290469bb301c40398993825205223a0c741160d24d6975832112f224d44cd49798bca3fe249ac2d700ee246c03a8071126a25be2ea8978926b19cc03a896f119623ec4d0895329222c1c0fc821105ea1a1c2b6861f075a121c6ec963280ef01dc48d893500e601c44c9920b0bca052408988fb1196268417a89910d0e08443d083732849264e7fc920a92f33abc4654077919625e448d92eb01b2032403b807500e60bbc190899316ae41cc4d0499389a2264a839c2111fa6132483951b78dca5372014d1b71229007e03980710052007c908c12f0291482e19092ea9e133c24975515b8c3e15b48ad51ff8af247d631993fea3df09741a151df80c6534a8eac62504b241641a086610cd61b243668fcca223125c88851d18cde0cecae651cf8a924e528e2d50d270d46ee33f868315053b8e3068613059e57324acc2cd1dc5238633d9461096a1f2a1e4c8e10792334a39cc9590e7108168dd8204a37f05ec0bc80149f83054c7e051bb82fe05e479144a18a42149c25051b9a35a392a8d9c6b50d820e228d6ccb3184b309465451a7a49e0dba198c39907de0cc28d2c7ff08e53cce04780951e65463e27c846129d10d161a287b2826b155409a462f888e0ad4317518786920cf28c1c2db16b545de220842d08de48fc05351738126023c04a8f5097271a445c9443d8a360ec421e50c58992131c862517180de11448fa46fba2e215321dcc4ad009e0ee224fc49f0df53fc6294837c8df7127401d432f865e1bec78f84331fe145c637286da9593134c26b8ac8972731ac5c98c72a2bf111c239515d896a45328a5c6e50ac544f613e84631f9944ce02e82069383145c4e0512daa22341a88ed10f2996353288cc61f1f8140ce607950520653eee0d081a31f753a660d081a31d314456312857f04ae183a547ca8f026d3efe0d181a11f7d3f0e0d181a11f8543d61a4825925850d6633b851d02324d7a1a2c359068928c65188a0d0a323362873c4632a713b6604d8ed8a1c7131c48a4135888204d484d50c1836e0cdc7604969847625a472150b18afa15fc091506386ca0d1c19e4fdb80d601b47ed4a038a3e146c501505380b20f1a301c6690c06141a704c4511c11410e2649554a083064c0ce85251a5540ce02080809513024c15787268c9f193c1844a7f94fe2a2426b8a7a9e9f024c0478f4ea03f33a495e95549fdb1b9c1b2821e87c7188416d81f707c513d627d939309ea12ea7f5c6210c3e2caa7f3c6f70ba53ee63d695f096e31aa43558b709eeb19cc6f44f719322463c7824f2b8d06465a78ec671268d3c6e3198e249e3319fc2ed86949e2f0c840a5473f86aa0bec99683090f421eac3d187ad240e21b43e694bf2b42489c1ba82b1034203ec09b91ef0e7d3c5604b82a09e271d747064f11806e009c0974c37986e187c6274f0f889a4542786c153264647ea783cf070eb93c2e8c395a09e131a441904f07a3c22452518c5170a3e28c2782c3552b41084e0d7821294a307e45284f03977a27840e28b7a9e03) (ReplayFast.packedGroup 6 0x2e34555883b0e95322606a82fb140a3224646c5190a26328c0b48c9e991332cc65491ad016e247c41d876c98633fb41b295f91912573c0d5c15d170903560d580d5069e0bec295867b0dce1b246468627291e30c47f64c8d81aa06ac1a782fb0a5619ec37386c9291e322614d8fec990314ac0ce4c7f98fe3204216842b1ead320686b84331eb11bf637e934b085610cc7444c7f9eb6438421790d8985f03445c148bb8a8e190436f40d585f606ac617834f0a5619ec37386c90c4e04a41a7852b0cf61b9c364819d01aa199433184bf204e017c45d930b05e2033410f825f0da6185206ac52b069e065c37380d5092e126c63f40d58a560d3c0ce94ab0cf612fc81395a300be082406a4c2f85f604a46174c7f9a5613ec36e4c2f83560d3c17d852b0cf61b9c364837d033a0a6c1c2836917d354045834b1f8f66573a58ac5450a8e0d9c58a4b198a8e2e120d5c2fb03562c643718c2f04de185c05b8ca9194631fc339851719022c7c5f48765230250cc5c64c81985e328c17d81ab16321b8c63f8517195219cc64b826f0c2e02dc3128caf171a15bc3b28b0717d2121c4254c2f83560bec58c834b0a5605a46548c97193e452c2968c7f171a30bc657959117c930be24880b70ade363c40b884b17d12c6617d81ab06962c645f28ca31966135464b4be5825214ac372819d0ad25254a544b1999660bec64b872309aa328a58bc52b02ca2f948e78c9520491c8e094852b0dca158c2b4966b0a8a11fa0d5c2fb0a5606ac583812929223fe424c83ad0baa2c5c58f8c2f19522e3431081fb0e452c5e1a88b1709f62c625c3d47507892c5e34586e3281a31e42e341aba35a06ac17d8ca9160e13ec6598c8105f614ac094849929522c5c1a88b19a3be0f1258bcb872c3a2c6426a8b16970f52ec5c341ab85f604a464686650356126464494a8991b2c1c17d4c8980be0f120d5c1b10b8e06ac36e4c85a5de0a8a640c2fb0dca267a63dc6690cda3f9a457c8af01c603a47054c79836e065a4cfc52b133e2c1c09494a90ad2158c02f84fb00ed31de1b286e7292e537c36d4c758cce418a618c6e70056039c83182ed0cce411a257cca50f26151c2574c2d8a823e323c9c5290f252386340876c803f007c4704c2b803e3b62614c01f23891f2e00f87ca8247007c09148b7803e22da181c01f06051f1600f87c497cf007c8f140c3803e030a5efc01f280d2f7600f95ee9773007cab74b8f803e52f25c2c01f2a292e0e00f950c94c3007c53043ab803e0eaa1b0c01f06c12d0e00f948a962b007ca094a03803e52b24cdc01f2961232e00f92ba9013007c8f2472b803e4262349c01f213912be00f92d481c7007c07143a9803e444a01dc01f00750d6600f910c864f18841ac42fb991a0bec654872b192e28145c681190a3a122425788090f5626445f442fb8d260bec1938ca90e562e341d49591163e2fa4a1987a71ff220c49a243a998fe32bc1d48c9f0a824db4a5b9198918708247e6483b8c3e31fa1acc1fb06b11e4e37285688ec3007ca8f80c313350bee17d8c8d06661a4ea6a8ca2879f07e42b682f528764fba1e4c2672be60b3436d4325923e1db217dcc7f193e32a419282fb191a0ea65dc83a885f70bec65743a9876210445f394e107910c9663f8c8d05f64e743c980b7185e32a464f8caf196615bc208848b0762146c6f488c3279e1a4c99542fb98fe323464f848b195230bc19283cf07521e4c17d43a98d1619e4a97857909f606e48e6866e864b0c9432f86650cd219b41e786e307521d84a9786331e361e54465827308ca291a3b0ce85079f0f3c2f7859faa36324489c8794879f167c63f43a98cca53a48c783ce864b0c9436183a90ec215e478d913916851d8663f8c8d10760ea619286bf0d721b0c1d4868f0af218cc78d86db2272586a1d4cc7f02720c9465883a91912323c33f850b16290ea62f38139078232a41d89023193e30bc6598153140a135c2948ca2864b0c9489c8761296e10841d48b43140631fa5a1c6790d1618cca0a89831be1280e646883b993e1e4c2458c2f05f632a23b0cc7f064a44e42cf85ef2a35167e64f8511027232c405b8b83064f4fe46594325864a0c9c1948e8485f732b42b680b71ff217545f483d705f61a1c8d74327864a31fc19483c1064e327a194c5790c661852193c51119621e4c05b81390bce32a45c185f1016e122c1d890af171e408c87d840d0ec20c9c19490f10dae185487f856b0afa0aecb1994d721f2167ca2795ae8ec330c42698c2a864b090c3b083250cf21b8c3458df1281a4c1c31d86010a5a097c364835118fe327c5018cb10f2628145a180b7091620ec6174325864a320463a84d318ed0c963b08c9f064a1a3c319949b1e350c962888cb107821e4c05b81390bce32a41928b83991e32245c0c67f0ed90c9624583b121e2408c05b8c2f196632b4192867f0ada58ca58ac0b70ed91d86121876118fe327c6588b14968730a47e08b82962b147c6178fc117192c4e074847e8ec30b343b086bd0c4a5734347868b22761b5405b8b1518f231d45898c7b17022f74287947a962b327c09c83c1016e14445a18b8f170a321c58a947b17bd2e161d88b84971f43f487d84e720452e1664984d319552d0e5c78b8309a62e123b0c2cd07821d8412f954d03d61b5c319921b0cf22d0a3b0c2570ec2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x447c011813c908b125ca2b9394872351945e441f397f62d8c9748a7a822b1a0c353876c81f32cb4590401d8d061a5443287a313222e8402688630f5a0bd4ac088450d4e19c430c856f216a446c0f980f92bda216c08a9227072200743ef83b481f3013434a8865108a1a9c338856f216a446c0f9885b01f20e4499a91e68e0b018492e40c9a86201dc0648705290a2c2a064ca5501922a4a5a7cadf290a2d3a91ccd05158648c60fc94308e0b1a0ca188705045252fa917c2db16812df61088b7c95df515454d81f715dd3136a198c4ca45b277c3b74b9993c2518c5cc52298c362fca5dec0ab01c527a628b876e87cb2fb44f4807313dd0e8e26a8bbc82cf0f941d184b8805f00bc0b352278cee518a502c6e51409487e1a78196985f0d946174eb989d23ae290ec34d28890ebe32383aea3ab11148ea43a788c20e9a81cc667207148663768818935706dc4d5515d8a52563a3e3c3490f8d0e761ce915c8c071b0c30140db806e036a799c0911e65256619a8958a42f19dca93520b8cee48b2903c6a726651216242860e8a7719cc29d51e58882593272ac4511ca92f7e04b8bde952f037454b51e38096553a410c1ad104117e630d85f88b83010c2e046598ce619621d7c6ad075d1e060d38780a3ab069c93b43a7874e5b128e7d5012cd12c362888b0c9de7189477951c588c2579a8dac2bf2791435633b943a9fef110c7fb4e85834e584a378c22f0de10dde3558376971f52bc5c74c4d81923132585c3551615285650a84d7285131ee3328c7a82e705cc21180df21aa3a1281cc66d207255f21cfc39f235f018c1e34c298c7a30a28d3c0770ed9443668395ed146d289e2868519144d333e289851f199d43f6a208a2f0a3e335a878c169188d162633887650eda20bc32486810d061624603509986ca0bea7c6c5292a060404ae74ce599ca52427b3c1290a560df2612d4fb14d1057e065815e80ef01dc87e46af8a1e3e3203bcc250d221abc2948f67292204a41df8ce51e2e45544208077037a1582672c1290dda206489a95aa9893352c28b8ce494fb341c2ee8ac48fef1a0c53e46afa1de1fdc7b390fd0a4e247c87f86af0d62443244bd09918911fde87e8f670a4e43fc8d3891f273a225c3fb849721e1469e1998c8aa3331bb42b44f67a1b217747b345e18dce0d942f0517d8d4e354288bc6a7222d2e4660f85d7184127764ee89bb0a2226fa4eec51f0a262aba28ec51d13ba146c4ed451d8a3a147c5c85171a2e2286428d8a0aa2e3147428f8cbaa2df4fd45d4513b89a62892894c4d31819305660a851913e52ace4e1851f1565444e5f8851f13e5443644b910d19bd225e17a86710bba2b9c4e38ab70ade147c44b510d8a3e28da87fcc1f0bba2a1a44bc8970fed43f687085dd21f72b6c26a8acca05b40b460c50f988b611748d350f1a73a149c3388cdf1a46354469b849108223764296914aa1c32ce46a150d99a0e134c69150d7a99e2efa694c6810d06301a663ccc70c3634a2858d11122dd2fde0a780ff02992f4e17a8bd294372fdc65e851f143542be1df8061098142ae1ac883f897620fc09141bb837a06ec36e4f778d0619fc60e4ed9880e10241ee83c69337509c6a04167869200dc0118b8f133609440b380e2999b044c78b4c17abfa3dda604c6ab0d4e2a4a564cccd1972144467a4a179592285a5b4c68316d12ff633f8c0897df507466e8404942f3b6450b4ab1982e135c5fe49f193e2146428f8bee93832704558851913752b2628e851b14110d861a3836093e327a428b89f0945f51045174ab587be1532556caad0a3a2b224e2cab50a3e271284ecba709a62eba327c2f502320ec43274f57a74e3d5a609cc1317f53026340868318113b9e29086631dcd3e8e0b990b8848f091c0a98fa2a133144c69b5075a0ea28342888a2aa0eb147c2898cd0a073150486093a2a05b13546064bed8a3e144c5f64c49944e14445044c359892145c61a50278a362fca5fbc51d0a3628325f5cbf70a222faa811c6ab0d4e2c2a773c6690a823b9c82a4b2d8a3614445964fe7ac8626e436c4fd3970a0d341c24fc198aa188c5884fb38a521bb48be45158a2a530c68045158a2a531a7c6c51b19a13d9e5628f5b89a62b32556caad0a3e26f2564c51b13750476066811c95772b2455d4e6b9cd62b1250ad41b14293d662c094609eaf2274a5984089e570ef45a14f298a2215bcb324f0d8a421b2276cc51f1971328e3558ca29d8f0d3ca474e85a72a11840b9415f869e14940af8e7d8b3a02ccae74e77aa9a18420b9c4970a4605cc08085069ce30d3c7944e6b8a2a146c5584e5b80be0672715c67b0cdd385633d84970cdd37e628086bf0cdd2aee55d84d5157d37a61519133054d3736b0184ba9b4f116437b4cb3837e038a3a0c1290e811f0e31187c29963144c7864caf828a1022656c6e5140a32ae1d485689953151c1d4453f8dca14a43c98a050751107629f85012a3e106420e941e99471a9c6264ca1a85e341a64fc3492a45326e17a94869927044c25f436186c22e3a647c50f09164d248fd4c87ac82321a646c6ed043d18de37683888607253c1818ca48c6b18d431b80e297cb152ca0681b727292aae33d9528940b151c2b1483b86962f9217dd5f50db503564158843255502de06a82fb016e323450240b799123fe42ea80b71952) (ReplayFast.packedGroup 6 0x3fd69d385689daf10cc2158f4294b3272455c80a114b13b1681b8ec504523b5a639d18318e53fbe2ea8c911601035606a8edc9fd73e540b74f7da27216fc79fc403016d3cbe31d863901c50f7e34786331ef21b6c1ef8ff4955f2abc9f642f18a8a198c36a8c8d00560bc4013923c956b1a3c47b86db0b9206fc55a4ee78af21894347863317da3c6c89c85d29a7734ec5704ea983ee50623d8c7b100e50f2698383c88c7f1b9c1b3863e95632ac43b648759d1e21d45814e8f99c6187c6a74bed8c665634a668bec9607351460f467f8c9219fc7bb8b3303ee2c0a509c6e70d1e18943198f1b1ef21b6c23083690a99284624b8ee720711fde7478a110922284a3cac6810fed0f7e319857907be11843ca93fe997b187c65e4e8f8916122450f4e8d8762456a6a2c61f17e534ee30f8ab6996f131c18e4c6d8c42188c6614c3994ae188c55b4aaf8a1a145c5574a399a8a28e40e28c6c986704f40a443d78d2a1db443286a90c9a1aac594882d18720f5c6194b4b87fe101422b8b4a91771b9c06e80df06d222ea516ccb716b5289e5138a2c99971b9431994cd1ef246dc1298cca9a6b42ec4304d13a7aa190258bcb1719cd33fe20885fc943b2cdc65f80a1143933b67978f7d002907ce11094e503e533661d690da999f13942b44ccb8a8e0dba105d12104161b6a662c3b11ee90e5e29286652a12198c9aa854128b20e5c30281ee97d7097c8bd80dd01c218ec37d86e08c0318045f54cbb8c1e18442be8420997305c40db81b90db932de3118ce698fb106c638c6390c19318e779805b07c1316e6a1861f19b1313636895710c19311620280b6980719245994bed8af218cc3478da31d22183c37a949a956319fc3418ab097d7570436d4bcf8ce658a2322c3b10c8a0f5a236c46d01c52f3619e81b706852ec60b28525093a107c2834b4b81da1202597cb4b1aa92c86597861f0c422c825a7c0df27cd2d2e30f8ce685f30be41514b2f965e188c65c4b459a16343a599c673282d2ca635486ab18892c9666c84d719792c5e1d88d0e95273fac5a8862319bd130e15082ab0c4a130a51ace8d04523a3a517c1b120820e1250ac22b236923d629388f48b3728542cc859b21bd285683f85972111281e0bd8ea8859f0b3c12f49fb8c1e184404e820884e340c47a4827120d51e6615882dd0f32483c9098f3e93f30a1466549ed808200fc00a49e988b6158a4eac2c90c811dde3bb82408d5f1abc5d849d198b6134c63149cd939a147c28889d0939b27342898b24908b211428f851113f52116619851313f1162651b81531a6d160e24b88450736141a1f2c5130a22281a064d23f0a75007600e8c23003a032460f439198062faa0f9c2d30db503260648391003a01dc1f2902703e50f96348924307ca1a041998bed13d90f9635886710d2a446c43383ad219a0f921c8c01d20590c965e684d7179d032600e86a7245201dc192401d8d0631c403b869510ca1e8c1c8801d17920bd45d09197022627a40648583146a54d468285272172130463e8d35075a144c59385888b070bd403b8683232e044c34a88650f4619c4b0e89d52a6a2ccc29390b9273613045a28d3b090e0eb4289885b0b061622064c0c905ea01dc341919702261a5443287a310ce3fbc5a780770ce258745948b45164e01ca064c68300ee1a5443287a30f6e218c3d6886d0fa203224f4c01d07222f246388b2713d2099450a49e9964e01dc5d086830d2a21b43e888650f6e1e8c626807716962ca481189e894531a5429dc86510ce20b429d4a198136025c99d4a0b8d561dba1c8c391003a282c34180770d2a21943d18bc9162e26444168867143254d491c4a19a2e201dc51a8a19095a187c29d4a0b945e1a0c03b869510ca1e8c00e8bc91322044c1c88527217213041d6868300ee1a54432882d10ce19c45058ccf273a01dc54985889417282c51a89a114512c5e505953519752a4e29d8c7c945f0e4400e939d142b1a0c03b869510ca1e8c5e48a2f142a54d46764a2f945e335c26a8cc4945f2a4c28f8a2e95271a0c03b869510ca1e8c5e48991022642e434180770d2a1dbc433867100e6344c26a8cb687232c5c34180770d2a219400e87a307222a4a58bcb17003a4fea58bc01d162e33b667f84d519d93126355876c962f0074624939d02521a0c03b869510ca20b4433876f162e443429d4b1799462c5c63e510d875a5242638c01d18e1435604d8097055142764a38ec29ccb20bc7324d2f964e1db2516cd2f0a2628b22ddc9470b760aaa5ccd6dd14ab214436e43578922435200ec07706ae007484e86830d4e186488d8ba909521db200ec6830d2a21943d18691003a2644650811314aa2e64a9a942097331a0c34a88650d4e4f4488643578d0601dc34a88650ce2489c928835717321a0c03b869510ca1e8c3538991022642e444b939d0ed90d5e03b922724a21a0c3538619223600741d690cd06ad49463489242a44f01dc913868300ee04a429584c1075a446c870524ba172225a921c12914a90d5e3b7831b93ca144c5dd413386ae04cc18d52278d061a544329227003a277c92152278ce23c845cc922719aa135466152438d4e18643b7523f875a24d281cc68f207219ba85ac51f0edd2cb6353856f2c652c2e35d834b133d2a4e3488a558a523c5c8aa819703261aec2b18569037a)) (q (ReplayFast.packedGroup 6 0x2b7a368c00d0cfe1b4442281f9075e4ba44318d450b15218e006867f0da221140fc8ba0908b2dac006867f0da2218c4228b730fca48b2431c845001a19fc368834d0dce2d9431287e513be19c434a886510c62dbcb048b710ed9218e26b89df172e0ec429d48458dce00341a6836511764e7433f86d11a62003433f86e7069a0d9445d8bc90d4e277c9ce915a8da3517c3688845273a328c4314845869a1b44650945f0dce1894b048b29108a218e694876c908b2ce462d46d1869a1b9c1b288bb273a517c60f81151aa119fe006867f1a761b4453789b110ea30244e6926b0f2a1a543b6886510c621144e2856f242e446a4e6c671155a1dbc3b28c2314f2399453d48759a761b444d8834d0dce189456c8aad0f2a1a441eb88750a823de42f449b194de0d3437383652bf230b445d89f10c522b545438ab7159a2b9c2b794768da334ec5358ab3150227343418c49152119fe505867f0da2247c34a886503f21e8c8f68c371a611b4650587e50cfe1b445b98bc9136249ac5b2831b0ed9285e9888b6c936348e44d8868316c233145b149b18fca1db2368c69114161f94368867f001a0d34373862515b218cc91c85e916ca21d23f2c61f17391b46006867f16ca282c368939d16e62f2488d83ad0eda48e4866831a8da31b441a9834d0dce189456c911523a61f943478e250af247d482a91388fcb48e45b2869510c61eb434885e90fca21d63b683d71ac63c323f2c875186d1b468db827513e119fe006834d0dce0d9403a88bb05ca19fc4d895f50fca1b442b049b186ca57e44d84a0b801a2f0c4e68d290d2a21943d18bd10226282c56c939d1946492c3b64a0b8f4619c450b912d262230f24f8c34d0dce1b7c2a28547170a0e124e6c34d0dce0d9403a95f9185a19fc31488bb19be307c6918d371aa251dc2b98d4f13631bfc58c85e0917709646cf93ba8cff0d94afc86e7193e46dc36f88bb0a8a2e1215ed61d14ad03265c08a6c801b003415e8a930cfe34c44e0961d149e2904341935109ae1a543df81130192292a33fca6f13be2bec27ac1f718050d6e57c84d715e50af600682bd15260d6c33f84f5136219ec508961d139a25924d8caad2c3a25965218a0b148119fe54982bd0cfe297452d8a6313661aac85a467f86b61a3c54982bd001a1b9c57d81f70cfe19ec5088bbb19722dd45ce89e50142054c79193a72b4d19fe28e8c0286b72a4c15e800d06b619fcb0e8a4314a629244d886ab0a3e482a33fc35b09eb2a4c698800c86b72a4c15e835b2376297453189b30d5625921adc6910bd20af4006835b15f607dc40895a709ea4e9c8008f4502f627921adca930a3a0d6c32386830cfd25ce17a82f714e50d6e3b68c030d5607dc57642bd801a0d946168a9324ee49a45fe82bd06b658744e687bfac3a1db43548a4c86b70c6c4b98a66857b1a4403a836524ee49a49d985e90646153c006837113e207e481e905b057a06941ad87bf039927c657d8b6b178e1e7ca1c459f98061db40fb86a915ed0036006859e912f30e47fa8a908b3f34a45708bc3152627c45a8400d9786003459386e724ee328c56888970b3e328c5939279189d225e50b88970cf6284293cc76f15d60dda568cf7715a22acc3b64ad195a2436293bc34706ca30b44ba8075252605bc01a8023006e52845c7526b8a82204203ac365068e1b9c1c2400d952601d40068a9115663fd6355859f8eda1a04565400d978601d486c85270cf61a44373800d15a218fc7bc8a110a8e167c65585ee95a3149c34885e916a2337c51b81f501423fd47a2407595260d94616889724d23ddc03a897315a101d61b292690d22436403a94a6a4d318cc8db4c3d987a134c6205217875a485a89ec1f906ed11b64a78529083a11b2631c2591de642ec6318023004e24d413e866b1fd6416213ec27d227a1082931c51f138d44b661b912d146d2b6633d926295872b6426b8ac2835709643e39543193e118c0d552638c4a23d2601c3af18061db28b8d0cd22e140fe81f8b509d3f3a7c8b3525987622e7291cd2e90a3901d629395a724ae48e41bc887b00e9495e89a9251828a130291cd2391022569c22d85270dda0d1cafc83852bb603bc94988cb2a860cf488882fd107d48e60948303247256aa921c87b1d6548fe91f90bd1d5e52cc0a28e70a47f5634111920110f6009401a821f0d6e27ea91cd4b3028a540a914c4792d65489ea40895ca4270d3c7d451b583ea4112033c0ad00cd20ee372883b133d396e0938e5a93d327a42b4519b8a4605ac2c14fa3a06e3b1475b41739f4642e4866839b02e53e36295812d03393b1e2958ec69cfb14a41a78e7c963f14a47c68b1ea31f0d3c0948a2ea3072b6c28b8ab69cd72c9c6048e6b0ed945c68b88bbb00e62e7247dc8fb217131d61a8819305120e12454cfb32306253c2948fed195a22a41618c74a30714a437695db1fd92aae3738aaaa2e32bec3118b9c996f1ebc65b515b96ca1db25b7d31116dd27c634a88650f465214a4689f10ca21db2890c93515a5121612c8484a21b151c07150df8d8e0aaa85dcef300be0f8281cc257090931ce6398ae8a05b53448cd40d3818e034c177963ca04f409c337430b8136025c06380d306152fae33486330b3e3a442f78da317d60f7c9ff825b0d6e44e4aa6502783de0d62748ce91231e0ca2811c11d0f09) (q (ReplayFast.packedGroup 6 0x36e29d800d069e00ac064836501b60444373820905ca0bc41b488f706b60e5c37f939d196a0c941eb439786ca0da41a78b830132025cb0793e486b7189434f907917090b96373853b001a0d3c01580c906ca036c088820906f20da40bb86910bd221ec13a9057210e392c5c2835b05ca0e02104c52b2c420a6c104819887034e7429d86910bd2393465a8ab086b72c7c14d8fb285cb10fc87682bf04d217c431282e508c2119430890dd051218c47ae884d00924dc2172c5f1087e43b415f806d21d647f40d3913921ba268c4418630822314ec006802b01920d941b4832d0a7600340158ebf01920d9406d82f117060b9408886ff273a32d41ad83258d061e545b28d29227a0c921adc53b001a00ac75f80c906ca036c1788b8305ca1bfc65a8111273a0f5a172c0c906ca14ec006802b06d20b94196c52b239e3d9a172c0c90a76003401580db02224e7475f836505e22e0c1728cb517fa0f5a172c545194904463488ebf06ca0bc45c1811105ca284c2f442f1869e362c05586c32c1e08260ce81011a5504461a78ebf0dce18946c58aab05562e0c05682f108c2119430686690cd619742be820922d20f1c0c68191071204440a18c4485e302b43128aab222a0d3c75f86e7249e47f433286670cb6106c8b4803b078e06340c883891efa050c08842e5a5ea151432d924e81b703241b2836706d200ac29d800d069e1b9c348852502be036c09e82e505ce0bc447b8549170602647b142f186f209a40bb85e910f609d47ed8e4b20ae421c8768fe9170a484c15f81a3087e0a2c14d90a91eba024c024929c85cb14ec006852501920d941b3802b069e1b9c75f82e50d1e23dc2a48b831b16487405586bd09f6130a172c53b001a53e417242ed81563b1a172c0c910f61a442f4853b001a00ac75f836906ce0d94172815f0a4a0bb45c18549249e1994280941d08322aec2f48eaf20a62d2c05b42ed86ca0d3c37380cf015659ac1c482a129da0514093803907d20f1c62242e582be14944a790552a16150433283a90a0211b420e84232c6a0b9c01c8efe82bf14943128d8b22d24d0c32d87c4819300ac29d800d0dce087c0af80c9221d057e373821f01a30b944a784ae8193588414d8ec6805714ec00686910056032406886271556057c1b483650dae0bb433f8e6b0d0629fa176cb1f0c2a547a0afc627155614ec373821f264a4a4c061921904ca0d6a068c0c900562a4c29d800d0d2218e4319863b0bd248040af836501a230bc300837905da3abc55791bb0da10bb604480b682bf00ac319863b019214ec00686e7043e4c9494980c305da039c763921902be46ec34a886514ae2b843a48a6e82bf32d454982f115262f0c5b4859e819300ac29d800d0dce149406486271556057c1a986d70ac60e8a0afc6e70c4e484c6e38aab02be087c061950b15762a4c86b82f19a623282064c53b001a149401586e70d2218cc31d82f106a60d9436b856307022a4c8dd80c912e61a548cb886502261edc90f8a5702a21d241968a90870317a491f8379072d0bc631986910bd218ec31c815f0dce087c99280c305da5a9c073950b1d8e2184641402b8a76003401582f10c4e2aac1c083650c3a0d6e65a835b112e19fe3138aab196a311c549853b0cfe1a0c192927921ad19fe65a8a9307ad187629d800d00560bc4313838106ca0da458f86150f250e061a786e7043e1b6c94992b50cb64d541c0460195261a442f483971c9a2abc8dd876c85e31a4429d800d00560bc430e86d501a20d941b3836915261b9c2a692b521f21184232860117fa19fc55786d181921efc44b460197d6180233fc6e7069e0e241b285e910f63abca5981451d8e410405b88a507fd187629d800d00560bc406886e71ef2493c33e861c872f21ec2f48397233a42f230ec87b0d2217a41b28353152614ec006834f0c3a19fc55787bf019119fe29d800d069e0d4c1b2861d02ee19fc0fc906720ae0de475794b3028605147e8904101e6491233fc53b15262edc2cf461d95262f0c594867e81a30d9406883670a7e02da30ac0e925b239f40118d2a85e30d3c373821f0db61b7c94992b50cb615344548b1f05e24d52015c53b001a1b9c01586271556484c32d90550db60d4c1d1cabb15260e8c69890d68c033c6c19486bd0c010e5e2f49242805714ec00683970056185454994f921ae34c455d40c981921aac52e461586ca0d4c29d8bc31a521a5443287a30f6e2f440898525069e065c0a89531189d00ae348853b001a0e5c373821f256a4b3c37386db0d1e17a433186df271200ac0a28d35016d00ae292834f1ce2065c015830f0c290e5e292815f069e1b9c4a7854120aa3de436f81630cca199c32d887b06ce10741cb8127115d0d6e65a835b164e1b444b989650c3a2b0a368cb271a610d6e5e4835b196a3aa453484d714c90e8e1328b27069e34a465183a30cff19fc0a891911941032661280c88cff1a543b688652a6e30d21d1c3a3175d14ee373869100ee578c7f7868f0c6615e4ac686db1d22183c35e8982801b003433f86d1138234ec422853b10c61aac54a453b9a7629bc4e0834d0dce0d9445d853b150a1a9c431c7950ed914ee69d89c10d061a5443288630d064d443b7853b02261aa435383ad2241218e4e08671298a2b0a422c9c115ae2a0426b876f15821aac3538a9118c6) (ReplayFast.packedGroup 6 0x159637b8da70ac9244656688fba45e319247bc0e1254522f64ae8420915f03b42b448a9858e37c244bcec52095220e43d92011be121d622e9434873b0e742004863a0fe113c842484d95c20b6c5a8456588ca1592422cd1328691f968df8f351f051f16a72949d1be116262c48c4e8c93455c32447bf8a4e32aa3d8c573161913e627c854c8f2b15cc90347618cee29aa368cb370232276234fc2db15f519fe33f91d714ad19fe0fb81fb14dd12fe295812d23be12fa327cd4d0a2e339a325cbc1176a2eaa324d30705f1190625e9281080118f658593268c63146428684d5143d187614c81688c2b0954b0646018a4e42aa2d2c625292253e458383bf0cd240e41ac459f815a3e322c8d4191791163e04d8f148b1b3cac5dc45838b1a16442b68e8e8a7705841a143a78a760e9a2a0c46508ce1b7a290c4f50f9506ae0d590f48a3b077c76f43a784b6003420e93af0dce147429083a70cf614ac555829d0532463a1d3c00d03e214741d390d68a431b9c1a78365043e0a1483193bb0682199c0dc816518ed147612d84c3883a034606884c2874f0e9c32544f580724faa261c94f194a32341998fed162911b67978c9e88331064530443d87ee12e220ec2030019106eb12958d1921106612e8b8e87ff18cc2bc8ab487cb1f4c84d42f185e234cc28c8a2a872f1044573431b806e05ba18cc683193605a212dc3190bba096c55b4319863205a40f88ba102d207c46a2864a86332e7412dc25b063228c40b481f10c3e192c348867121fe50c43d387ab230220c435980730c9a163c1d6911d219a345426a8d32863305a40f8831b04b60e5c18c851f0a22106c50d431983e20e5c30f864b1a620dc4338831907ca1aa43268651060e1e9c418858f075a433456a43e58faa1acc41887ab08390e5e30f864b244219c451d8c210a3e50c41f287a70f56342c41886b307fe1934981425ba1de187c0b481f11806147c4ef825b0a390c6e18d8b930a760c6a1bcc2f717a50c6e18d851f0c3e05a40f88c0286370c6c29d8a00863727940b481f119d5096e33d816903e2488460189e314220c6a0b4c39719be10641cb816909aa350a0b4c169072e003421e851f09ea11b41bc84c304b61aa469b425b935e00749f88113016e4364293939b098219a424c83bf22960d642a28cad0c76096c91e44c38dca007434885411ef2578a1bcc43d072e05a428f846d0ede1aa469b816909ea0de408990b9098513d61cb8bc288db0e5c60f4419872e348a0b4c46d02d20e5c79081c518b505a6261800d08da007420c83970a4e003434883a3183e30dc0b48a050b1221046668f7089d30efc26044c3872e4362236c00d072e31aa1bcc39700e2444c1bc443d872e28da20ccc6315250f3e7d7919527150ea605088a0872f0ea41e792e9072e2e721e7c3cf072e0ea42ee800d003a1064341869510ca21b43d187d1246210f426183e12716039c16b92d108da0dd2261c5dd15e20e0427a443d8ce20e8c50b441996c2351469843d789c644e21e7c397075200345ea86830bba2ddc98a9230872f0ea430f8d31079e48e44ef831b0cf6284424b839719b224421e7c61f0752177420c83b1075a300c698800d003a1a4419083cf0d061dbc34a8e4d0bd210f41eb84afa0e6332a1e7c00d003a2bac5b18c6316ba1aac8ad43a9956e003400e83cf0baa175c93190ef138e2a1c05b8ae5075218cc7f7903f2b1a53321e7c4af079e2ab428f8511136a26fc34188fa879f12bc30f84c32c3a00343488321003a10641bc83ad0762044c27483cf0ede1aa43558d61038a148449a8aa3159d14865468abf157a292c37285210c4a3fca1e7c1132c3a003400e8a7b148224d45518c631dce0f3c54144e9937a26d449a876f0d5226fa261c00d095e007453a800d136e147c30f961d0ede0f9452286ab1532318c54544af895e147c4d944af8c3e10641d683b114b629943b786a9219a299a236c353193d0ea6134947b1eae0ea221ec6a921ae43345dd43cf82265874006801d24161aa41e781c513d624d44f743cf8d561aa457f8bf918c60f3a20ec30d060e044c32a930315450c6648f85d50c3e0074338916f083a304c17a863324d21a3c648905506a6083467c87b10631107689d83e52251106e33d8a11145510663388a290c92191c99f43ff9546433408988bd1a710f9628f861f0c9d0f5e433867122e22ea21e7cc43126a30ea1d4c1fb1b250e9e30f8b2487471f945e143979736147c4f143818c42187c57843799e3a191c328919686b717642d2432d8a46160a192c57d18f90bc628683e485db19a41d342e58cee4fda057c6a9015d09d633996328413031c7e9415f8d8630c2088c6750879036e1c791e4819319dc1e7402b81ce2f7a006c53b001a00ac06480db02220b9c0af86330c7a0e5a0afc6e70a7600341a7802b01920d94088869101b6057c104837905ce1b5c1b482751e5e1d841c0415f86f20b9c36b836706d20d3c0bb837109c6057c2748397018630a421f85e921d643a40d385550a723a12088c0c901b61b5c015853b001a1b9c75f81110c7a2e0c6c582ed0d86158c88741118192036c36b853b001a1b4c01586911d7e0d9408882f117ba1174a8f8369065a443a088c5e90dae0d9c292815f0c82118c22e846728b22aa424e834f022202dc2018e5b078d044682983ff016d)))) (q (q (ReplayFast.packedGroup 6 0x4d460781571f1e1d3607d89a8826b5b243a64009814e420c22180e51e92003c7fb87ff0ffa47cc3f7871922fe3e3c09a800907a226ae26489a9827e3f5209ac0e51e9245fc7c780cb014a04d40bb85ab82f6138c22ac509200910560728f49014e420c2198ff70ffe47cc3ed95592c4e3f5409f8f8e842b40140e1d5cb210104d6065917f014a33a452540a981ca3b0c83f804500fa1c2c38a920f100a029c84180e720e2110c037957908e642042a7830f200a02440d096a1131201fe83d86d72111003e0539083210a1544842800f20fe01fc7a4808f00de029c84191ab026a029c841844508aa3b0c075907105660abc83d906b082a1ffc3fe91f30fde1c640549081072610b4aaa85ab0826133c80284e31faa0ce40ba40a9814e420c066860b13524d8c81881df1f4208541348339038602a24d4c43321ce0e6c83e4135a11204d483880eb1d86029c84188790ffe0e969078736826b023c03780a7074a420a03fc00f20fe01bc84280a72106039c838807f2102025409a9089074b0ad48d54135a1020e4c073907101ca3b0c03780a7210642143148135074a41f209ac445008a26dc21589a90ffe1ff409a937d046a1f6c3f782af076e035465343a5a1020254073907100de029c84183a520d6257615791aa874b017c07380e512ba497c7618ed5074a40c24aec0a721061114510407f814e420c222847301ca3b0c05390830f02039c83880cf1c020acc15a82af20f64224835860b08461b4c4ae400fa10a003c03f90810742293c7a480e71355293e842800f00fe42041d084551d8603ac4d5d071056a0abc84490e720d511560539083088a288439b41c382f6401203fc0a72106111420a87ff0ffa483c3ed87ef0e3201fc83880e701d6070c7a4407f814e420c15982b5055e41ec844906b00fe3d244d5907d02b611541988ec2935749343c384e309ce05dc4d5900488ab345c22a407f81ca3b0c03f95df210d01fe84480a7210617540ad907d008a10ac03f838f194e0edc11a80d4801f029c8419085088a003c7a480e5082a3b0c05390830f0301a43ff87fb241e1e04001807c882b029c2399082801f023c0539083210a11140668a4f0fa61e040348001001e3b0c075907114ba42042169177082a09a413b826d0be240c47d0906a94bb01a47618089217d293e05390830e161fec2378433085a41f484090bf07de070a525cf8f0e0b299484040a781d203b47a48ec3007e01f452587110ebe1c3438c870b25ba03b476180e91e9203bc83880cd014e3e3c0bf93751c8e071c484903104d20dcc835925503be41ec19190f7070e4012053c70d0e321c2c3f080a7211203b476180e91e9200fc077907101961c14527907f016e298c1fb907d18be421453280a3238624241348a5c94cb05dc0bd900502024dfa531c70d0e32483c7618069080a2fbc898860b20d62a24484886302f613f48024a61a316401252ed031116a41aa527d0bf07421c3438c870b242a029c84480ed1d8603a47a480ef20e2032c1f88bef21ce17c483582af121209b40bb817b049a40141918bf702d91c16386871901d23d2407790712102293c83f80b707d641f42178e2326c609a413690310e0a41aa527c70b0fc2029c84480ed1d8601a40748f49011e03bc83884492aaa5a842628a4e94a7154c8424a4fa10a293636b907a83871cdc76140a781de41c415a80ed1d8601a40748f49007e023c03e870b014e421422981a71051029e07780ed01d23d24526907d1d8600fc03e81c30e1a1c6483880a7200a05ec48480a30b5a41ac13487051f1d029e38687190e16293483e80ef20e20ad40768ec300d203a47a4803f011e293cb50882920f6068c7ea8107014e10bc84084fd2a8e05d40bb8909067241aa053c0a7014a09b40bb927120d5293e228844d20fe255c84041c38e261e743868719241e41c415a8ec300d23b54818937526c6470c13b8f8f085e05dc0bd82dd210240140e18101278a462c2299084949b03bc83882b501da3b0c03480e91e9200fc04795b320fe114403e870b1052292e0d18fd501da032c9d44a49a2aa3f52522c6e30d1650d486586da94871fec9cc477b9b6e1b2237dc77b27691be60b28c94872b202461586fa85cb4f7c5e541d589160464172404d85ea1aa433b91250d6621cc8ac8dd9072a1eac8c2830709da075402686f88f8f1f1c6cf93d8946312444254a2b8b660b4c97d4a1f898a287a514c5ef2371287e62f87e7101e137a50dc4fd2ae1285e22d8cb29427024c88046d18da22bf2508ca7114222d9ca398afc94232b8c5b38b5294173f746bd49f18d66511c3b649ef863e0c0a4f5d48505b648aa13ec4f504f921364268c6a93bf1c6c8f98cfd03d127665778a9b16f607d458749cd8d8e1b0c15482ab0586494a4e2c3a7003917de2fb92751ec106ae1a486e706ca06ac45d44358ce6188c416878b0ff2222c21a8282938319dc9af45a782522c2c705429f8bb215b42d3405d80ba447c584829f0ab926fe219913f03d114c60668530937b16c493749b7888210ac23749b5866e4732195c093065526c68ec87e1099e113c7cf937a930753448ab4973a18a3f942628fde912f225c4b9898304523b142648e9c93073adc2648e9a92e740dc11a822f1f8924161398fe6912f225c2648fc9120a3a824b2d20d058e49024a7c29905d5) (q (ReplayFast.packedGroup 6 0x2dc05390830386083c83e90cd043241fc20089ab039508661fa8ec324fa1c544028559136e44e484041cb841e41f40e180a72106128c10c907f07ea3b0c0e5927c8433083c83e80a72106128c6e4420f8386029c84184a3000212d41de83fb07da3b0c83f820f1e922c1c266420f8e6e1c4438a875f100a083c26290850ab238347fb9005085a286c840420f8e6e072e388880f0ab2136a0e1c0a72106128c0e1907f080e110c09f8fd50ab256d440691a48387072c8a486a303861ae468e41cb8252029c84181c3081243342ac89d3227231fc66d825b19a9070e09480a72106000477883ef1e923b0c01f95bf210a043622285511691039e022927d08560e3c806870c814f0004053878f228a421483f84c5192d029e053907d018e42041c784a3000204a42668f49009610bc1da87d70fbe1f8438a87371d860fcc09f907f20863f52072c3f31d85031e00080a8814f000405380a988ae1202053c001127241fc2519081014e421422d8480814f0e4c2f1407fac6e1cda007c4c9192d002699b8520800f11c40524001800e3d240728ec301ce41c40009085014e420c007906b00120a3c76a820f0105003e034809312b900260038f4901ca3b0c03480e720e2000484281a7014e420c2aa8445001219ac333866d019a38040f5825f23a20cd4802907b01220dcc8de4007800242140d380a721061554222800f08de20043af81c900fe3e3c00380cb02ee05ec22a400f814e420c219800f20f901fe0539083000242142aa8445008e05fc03f907d001e34f4052400f800e029c84180cf085a2634840400789c6003c0039005015205ec7a440a9800200242718007272a4014007817702f23e3c081964e800f003c0bb80a72106000484284450012032c08690c102da41ec19d81b320d6001c7a480e501ce3b0c8388d8d0aaa0dcc10c40078012003c0bb90c120f60434065816d067641ac00090850366029c8418445000e41c40758ec300d20e94b4f40078012003c0bb90c120f6000484281b3014e420c2aa80072da101fe2198d3d0f0d003e0009085034e029c84185550392001e0009085034e029c8418555088a14e2000c009014e420c3f7800120fa001c761927d008a1c2c386871125ba1c643af807f200a003c3c3952b03923d242a780e722da41c4271837302ae41ec07d8704801f000483e80a7000e3b0c93e8715100a1c443af80090fde420c0548f4901ce41c4007916d0a9e457c0e6908906e62932007c0a91e9201fc80281791f1e00240818001001e4334b27407f800241f405380071d8649f438587d3001e002484180cb021a05bc8c5807e8153000483e80a7000e3b0c93e870b0fa6003c0049083019605ec20a9005210204340b784e32499001e00780010012032c0728f49000e05ec0bf90051f1e04340b78055219a04ba003c00120fa029c84180e51e9210cc3c38721100a4a2c84486d701d6003c0448006801f000483e80090fde029c8418177001e03ac07290711e9210cc3c3871d0e421d7c402928b21121b5c83d83730ab2072a007c00f200a05dc000907d00121fbc05390831d8649f402287450e161c44a958f4925ba1d7c07381c920e2153c1b9916d20f6138c765815701f63f52007c177000241f400487ef0cd6199c33680a721060334700800f1d8601a493e8745241e3d2407380a9015641c48e8895720d642042208a88801f05dc000907d014e420c07580e520e23d242198787001e1c7c390879d100a4a2c84486d720f60dcc3da4007a0e241ec1bf89fc800311d476180e51e9203ac83880090fde029c84180cb0ab2031c0bb817b082a4014840800f1d8211048bb8323067600040038c0520d5031e23a8ec301ca3d2400487ef014e420c8f58763100a070c0638399073641fc840842d1fed070e053908300121fbc8f5875b0e32156423a8ec301ca3d2407590710ece02940e1842d073642023f7c1a5034641ec382cecb1fa9031e0728f490012199c33680c71c02012402390311f1e040c53b447580f211d40a6441582fe105223ac0090196042409e41c380120334063826904ee09b4818906b03c20194501825e80ff138c03f400f801219ac333866d019a3804134826d001d01fe9269080801f474483540098012070c7a480a72106039c83880cb00fe41fc0079089056a0b8c9d48fd4801f029c841807f20fe110c0e18f4900123b0c0739071001e11d403e8003149a01a4b508a4288eb029c841807f20fe110cb5f407f88ea41f40048ec303863d2405390830ab2039c838800f019e0e648b283ed210e3af4aef87130e2a1e74402887722be01fa23ac0091d86070c7a480a72106156400783ad015249f438a880522be26dc8449081074242fc4dc85b10811070e0048ec3007e003c05390830ab201f438687110e2a1c643af88051c1a401423a907d0e0a10b40e14705814e420c065917f014a11bc7c784410e0911d60048ec3007e01f438a88050e1a1c6405390830ab2003c06584330f0e26dc8bf8a4a882b29947c74009801e029c84180cb01ca3d242ac800920fa10cc20a817702fe05ec7c7900514ca14241f2d08109c611041f2924c882b03947a480a721060024198d07d086615643c38721026b201423a400980120cc483f400981ca3d2400780a72106105483e8009085a42041cd95c91436138c802817b0342) (ReplayFast.packedGroup 6 0x6602e800f20fa00142a784c91fae1f9c8b0880f122a137c802816902024e82007c05d014e41fc00c9083154a3d2407e9081001e0864761400f814e41fc00c908307f204fc0078fd481fb006484191351d8601745528f49014e41fc03187370e161c448ec875f101e03f4251812f01fe04047ea90050992245207ec05d000a153cada84db1faa131407f813b21090066053907f00ba000422180fd0ffe1fec90784cd1e921cdc761813f1faa13240d1801881fb029cb2d907e814f0e640538ec307de04fc7ea81cb192d029e05395b32105029e0538f49007e03f41cc80050a9e06a42169081013a117c89c941d169200042228447210a42242a1863507d106a639b8715100a1c443af805d000a153c237844508824214840813ba316383480240fd80ba00041bf80ff1faa04048028399000a153c07e83ef07d63b0c841817b027503f607f8fd5020240140d480f3000a153c0e5813723c23c4a053c00100ba1332041c05d000a153c1d2927d251a11ba02ec0050f26020c83e80a71e92061480281a1000a05dc2a7805d1d860114054c70703910176000805d08b20fcc23f405da0fe020c83e838d00de029c7a48185200a0684048818f00b605dc00280011c0202cc02e80fd052e49cc2ae903120d6421402881d318be1f8c3a686f280bb09a42a780011c0207243ae91f30ed2317c842805d08b61574818847f052601441fe906b210e42f40e992fe8107029c7a48185200a06840bb8005010656cc05480c7a26a3b0a054c54f03921d743af920f0152577481840a9a92a38042d7828f00ba41c483588631b19020e0538f49030a40140d08177000a153c84181c90ec62014041907f088611ca041c00101065a047614083814e3d240c29005034200142a7817703921d74907818f0a52000403c80832bba40c494b940306f63af41f685ee814f00140bb854f014e41f40548ec3018e420c39b82150e2242143af9548818f031c80280a91d86001404c81770a9e000439b870d0e221c643af81c92a960694842907b08b622dc349906b121241c2063c0a9018e3b0a09dc1a9007e1c9439b842d0e161c5484092dd100a5744271898d087e11ca054c0a921060014053907d02ee153c2b0813520fe110c4d481a30d0a132400c8758826b0fbc38740a9814e41f400083f9027e083a053c0a71faa02a40e180e5a00a031e002854f0e6e1c443af8e0c81532924053c0a7099241fc002804b02ee153c06380a501521c72063c131086610bc84190812d2e0532053c0050606012c0bb80c70fce1c740538787014a41fc841842f210244e427180e5200a06a416540e588b205dc0008957210a16f4072847e818f05dc002854f01531d7c34240a7871a012c2a7955907aa0f44aaa90830b260304228908121121d9c1348c9920e209b472b906a8053435c3254005826a031c0148135000a04fc054833b080a116405390c91e91029e0149087135e001409f80a906761014761907d21020e3c09a91e30e6e10bc3858855214e1f4c13485872062018492e906b02f609b409d900520e242240da82c910bd00a6002813f1d8602a483e9081071e04d419d83f120fe11240148f490e6e10bc03f870b098a1f4c842841308b606f418b4029a1020cec09a83f120fe1124054907d0002001409f8ec3008a01a404a8097005205dc0c2900500fa16f40d0870b210a20a422d81bd055a038a014c05b014e4a54002d081026a0cec0008fd5000a0fc41fe907f1d861324014807f06fd001684080a920fa421c002805b00aa01847a48ec320623acc2c39068800b3f5409a833b000a132483f83f3029900167ea9081015241f409a833b04be0fcc83f95550fc61f9c38c9161122a40140028177030a3d240259366800b0cec09a83f320fe55543f39161122a4014054907d034604dc00283e5085e274c7a443e5aaaa1f9c40787e30fb202a483e838f203e0edc271825b0a12137c0dc8a5284bf3f5484080a920fa029c76180450052055438591d9122a097a0aacec301021cdc75e8eb3246a3d22014c0a920fa01140bb91e31e920614802802900f902a609a80010152420419d813507d641fc1fc8ec302aa2a947a4821980fe131410c4155867604d41f5907f21020fe40bb8155043356fc8424155898a0864aa54135a106156409a907d21060cec0aa83ef027e41fc7ea84c90886068c93380198fc247641e88019026d05560aa814c842b1cdc38687110e321d7c9198e0d0429055607f815510a242120aad08302aa05dcaa581d983b21d8a0aad083026a41f419d81551faa05341f7907f13625a6a0aad0830aa204fc7618879034e1ffc4008781241e1d7c39b80832bba07347a482d9206248d48384135a10604d48428551088a05547ea813f1d8649f42de871502ee20141d2846e82ab11142a884c723aa208c41388010ec611bc20a8684826b04d4ad88fd4826b420c2ac8155074a04d480281010372462c1f2816e826b055409a90830ab238347a48001099904d68418155074a156409a876282ab068c8418559014e05dc8f5875d0eb647cc8f091c70e3255643c3907f1e9211940c2900501f6472c0aa95d124fe138c2a681bf20f64e241aa8c58882b05dc1d2c00108660dfe2668f488677029c93f8c8284bf4f4c80242198e7a5552107cdcf0299072e26385332109070e09f8ec2814f))) (q (ReplayFast.packedGroup 6 0x119405280e310120ab4835915f1006036c412907d0c5a0e641f78fb0814b012c0008195037e2024449405d928e3d22003c0051f1e05fc003404b800a02f47a4805d00a6012c053907d07de0292053c0e502ee012c1d0845f014e401406c9085035a00147c780f723ce1cbc96e88ab02ad039605e8f4900ba014c00080b0809702f47a4805d00a6000405880d9210a41fc262886300ba00147c780a7200a03dc0bb804b20fa040c8418551192e20841fd84e3210e514c2cd85cd0ac2346a02ec0d900ba421206cc0051f1e11840539005017a3d2406c802700a6108407f8ec281b3036483e80bd1e9200040588177000a3e3c053900501ee479c39981a10b6e420c07281bd01f9036605380bd1e920014000930b09e60df477840a7817a3d2400080a7210a03640bb88532315036606c9083014e421423084fd131a41f40028f8f020e3f5407a91e70e5e1f84aac8154820f029c84280bd1e92551c083935a821b1f6c3ff8ff6820f02f47a48053014e421427e8175020e11840dc809d000252cc90281019e5e230a053c0d92106154405381a703b20722053c0bd1e92102c05340d9817a3d24205800101b2421408080a782ee029a080c10109fe000405e8f4901b242140868f7b13a62a9476185bd20f9043600080bd1e920364842840b17ce0434053c9d3014d04360808001017a3d2406c908508ae02742058163034e043421180a70be20ab402994b3007609a412981cf222a41ac12590b7027504362a980051f1e0e2c1cd83a120fa41fc25684c50bd9040600080bd1e9203648428457000a3e3c4c69139084241f483f838b095a178a06cc09d09fa06e450d8425006e009c2be87b301663cbc7e640bd800a3e3c000809f008e05fc05e8007210a036480284fd037244c45f3907d095a04047ea94990a9e0c3a080c4fd2a8e05d41a58e0b0239036605e9085000a3e3c0bf800701ee068407e81bd01ca1ccc8f3810120fa1d6c89891c701b103963ae814c817b102c05380051f1e069c0bf8553000e0724081875d20fa47cc62f80e4814f420402ec0051f1e3b0c020805d021a420a02ec00108ae12040028f8f1d86010402e80810e161f848ec881f2aba3f54053907d18be41fc89c84e322aa40cc80240a78a9e3b0c89884e30a5a02740028f8f0082000405e95bd210e0fac83f8863098a395429b908903661cc483d405d9d8600040be80bd2b7a3af475983eb06f641fc7a480a700ba40120bec54f000a3e3c020907d154612b403e870b0e221f844078c5f09c241fc1d091a114fa421a041c5270781001e0028f8f000e03d47ea80f70105001e0028f8f008e06a40038ec30e6e1c348d8811f09461254134957b04d2027c000817d24da09c2003c1a900025a0400340a587360f0c89c4007a10641fc0d480a50736001a052d083000a3e3c0239081085a029438d8733023e06a40028f8f008e420c840842d0e4a3b0c0528721100a1104000846f09a23ab4b40907e83530cc48414007888600147c78047000e10b484085592cb620043af81c91c1a069c8028a1b210905f6761903120e23b5468f4101800a3e3c0bc80f70202479c761810320f905360008be708ae00147c78747070e053483888cb058e1dc20a6c0051f1e03dc0d0874702ae138c0008be7027642240a68155a27241fa0a6c1a1012201bc228898882770b2416a9071259a41ea081c39b00b20fe49bb4101800a3e3c0d091eb210616b483e913101ff138c6f640fd800a052a072d69720fd029e2a7808f089e01bc0028f8f0002069c0bf91c103920ab43ae8be723c206d47ea84cf29dd01760028f8f0a9e05f40028f8f01ee113c262882109c644c483e804b98be53648f34019800a3e3c0de81b91faa40140bc8684801f49f494689b6800b001402e800f20fa012c7ea80ff0032420c1d2813b027e3b0c0d480a68033006483f800f20fa01740028e0101fa039429384b90cca19b424c969d23423b0c022815481cb012c7ea80ff027e039476140fd8002017400284cd1e921c443af804b1faa153c7068083a2aa4012025c01920fe003c83e805d000a153c0008e0101fa00dc0818105020240140a68ec3008a020c84181c3009605520e1c45907e221fa041c14d1d8603f400c907f001e41f47008083088e0c44844414d81fa04048028005001e00dc01a801920fe41f402e8e01029a420c2b083a503860fd48438311137242242c99593251640c43ff80510b0e47843ed883d0776245426985de8387006483f80050ac211947cd414d81fa00dc00c912f20fd03f6098801920fe003c02e80051c0203f47618055025e149c25c86650cda5a7409dc6e52b4903f603c814c81cb017439b80a7ac9e3d2200cc00f00ba00142a780190946149c25c8105014e3f5426495b510161f848ec89b12aaa24548428a612101029e0028019001e433483e805d0a9e00049f99005027e3b0c022807d00971c443af8e0d06fd0066007907d00ba00042668f4900324204217804b1faa04fc76191e30e6e01fc38584c50fa6421467481bd0b55012e00c90810892000402e84cd1e92003c83e842f00960e34002854f09923f5c3f187e70fb2203c1db825b09bd0066000805d099a3d241e580050a9e029c7ea84c90032218c0729623200903967838e0c814f003c83e805d027e3b0c39b870b0fc2317c842954701c9) (q (ReplayFast.packedGroup 6 0x44c6478ab707622b820aac14d06421a2cab585d5150e29bc17a8acd0d120ccc56a84910cf21aa4294834b0e86185c0aa866d160e2b1405b8b57156e05fe5728ae10ada0ec413a41558696053419088cf0d161b942948b3b195a02da0a6c15514de05346728ac482ab05540bec31f228d055657480b714de053456288112b4e116c2938d3b138e233c23c8ab702d2147c0f890af215600e40ef836106ee2a520a6cacd1eb62ba40a6848902aa271c54382f52a6a1bac3d5815795ca196457041559eb627bc574414d8d520ccc56a413b8ce227c209ac2fd1bd1047e6a48c1a823b15cc4c2410d8c66589483982531489041e0fc82db0e921dda081d47528cd03fe1ad8837263903f61b18fbc81ef2bac52d8a4103f62a02072c9cb0e7207144ec40db96d6084453740d9a2de2ecc06c84d5177d036647f85271786247c5c6825b28fe20ec1d685a5018f2f24062c0772235030e34f8a6e818345ac02192a0817b189463840a78cee0b82052c07711c101ae29286f880bb439441a87ab060e19442c5404b888626fa023d04b09923f2200cc0470032012c5a88ae1178607d45d08c1e8097011c00c867f00962bec5d08b0480970064023804b0cfe0ebc310805d16fe1a7c601806b16ca1a52035c62110ca21ac416878b086a1de44458283048201140c0872480bb0064023961c80a714a40b4404b857a29ba023c019281e080c81f90f3064243fc0238621286617740fd825b0f562adc6f186b30a36460c41d8ac4808f0bac42691b515c100661758c73040628441909044801f162c2c8400b8ca22e52003c6e7276d001619c94ec8003000400581a70032420c00385551e92003c83e8ef102ee07243ae80470032001c7a4800f20fa017c00292fc808f41fc0259081072647cc00c9083008e23aa027c1e10601003e0028019000e3d2400590830aaa012c840800f213900160058019210615540259081089600147c7805320fa013c1c7842b08de1ffc3ed954080a7014c83f8019000e3d2400590830aaa069c0028f8f00020fbc76180a70081014e00c80071e92002c84181a700964204000839300a641f426288eb0fce1d7c05391ea80a7012c8408393001600648418555089610ac23787ff008e47cc4754019800a3e3c02590810016006483e8053200a455407e405381ee05e427391e726d2303a023c4c50015006600c800b034e00147c78553018e010602080a8803300147c7817702fe2a947a4400b80964204842800b0892110483f90830032554c83e4019a10a012c840800b0882420c2269089000a3e3c00c8ec3008201f4388875f0e1a1f643859215018210fc00084ad071e0ed4217840f081a3d246f68097200a06e461580e3018641ac09d907102ee45aca1590308033421402590810016112483f844121060fcc07e81bd2bca4c32005c0472112017483d81a5210a012c8408095000a3e3c000800b1d86010403e80db0e1a1c441598efd0e321d7c8388c2b014a00640dc8f490ab24014144908302f216b4a4a907c8017011c844805d20f6421400280010016014c77e80bd1855002e842804b210200147c7806b001601bc7ea907f018a420c09a907d095a10ac06c40c580de41fc0028f8f2aa60fcc986907d005a12b449d40bd837a052a029c0472112017483d81a50096420404a800124b620a438c8759014a3d24029927b034a012c840809524b61c644148759014a3d2439387db23824b348f5854f20e2420c241931907f2421c05e907c814b06940028f8f02fe001c72392cd038e09a483883711931011e02e907b034a012c8408095000a3e3c16080a520fa03147a48047000e031c06dc0691afd031602e907b058206940259081012a00147c780c51d8601a40208d7e818b029483e805d20f60b048428001026a41fc03780c52106116c1fc847e818b06940259081012a00042ac91c1014f05dc77840a580ba41ec16081a50096420404a80051f1e0eb425680a51d86029c035800b00de3f5483f80c51e92036421589d3210652a41f9893a81b3012c840838f000a3e3c02783b50fae1f743e987350826047c271817702f24fcc80240c5885e0312053c05d014e41ea05ec04b21020e3c0028f8f0772161c1bd9030814f012c8408095034a0b040528ec3071e00147c784ad009e1c9c92d8f6d0e661f6c8fc8759076a10bc7a4805313a652cc0bb8269259a479c838801724e621f483540a580d2070202ec005029e00147c780a520fa12b4842804b2102000402e9089032a1cac7a48099085e031407b900480bb029484281bf0002017422d880900023cb483582bb009642042fa907d210e029c83f83f3016d029eb2f8597289d029602e80c7000a3e3c0209085037e000402e845b101241ac03e870d0e3202947a4817f014624241349071058e0f32052c70d23621c2c90a920f000a3e3c0208069037e000422d880920d60d4c0259081012e5254552872b142e1a4c13481772112224c156907110fa284c126916b002e0684815405d800a3e3c841855900ba3b0c0208b4880bb001c7a490830ab242140259081000a3e3c052907f00ba41f4215810d017901768418001210a001c7a480970e5642242ac80a520fe012c8408393014e421c1fd805c817b10acb1340a7814e458a02ec00700b9029e8f987ff2cb5029600080970e5642240df804b2102) (ReplayFast.packedGroup 6 0x502c3d940a98a521ba4ac789e91625000e8ae8187016e11e45ab85290dd2153c0bb856302b2104c0c2800307fa05148a44003800613f450d803912ae023c04994db0c0a17fc8c48e831e763d3c7a98223142a3d1a001c0030172025404780a91d11104e23c81590d8a382ca5992d9004614a43748563037230ca0c3c0b70a521ba4a35915d0ac6104c0c381b9229e05241fe8ff8882714a4374856306962d5c209818f29664b6401188510291104e4d18091011e024c7938f331b46395c7928f390b42166479883f11e6d103e78288e2881b51ac21c89710a3625521f7d44d1f010f967c088131af50f4683693be879b146428b889087973fec4d643c392620ccc49941d58936125c24c825703aa00ea1dbc0b704b6443c4e283b707770e9c1dcc69100310ede1a8890d0b490ebe25f8a02874b09a400c43a1843600021cbca0f18ae071466d439384ae081a1bfc02106fd0e3e6a3821118310c6e5c7831b06810e1e93282aa84af00e412b437f80620d821bec6b30eda1eac5c894312969095e312857f04ad0d5e04d835684af095c1ab43638076280cb0c4303a9ea0c0c01d43618d86081c86a43578c1e512c309434d8cfe2d4219dca9f1392071456e43398c2a0992198c06500ae1002195cdaf0d910ca64ef8492863f077489943119dee427c11790ce860707840ef8feb22f10b2e165853286030894070955e85e356349d982a285c319e43458904859711944dc85e510dd0b063548356857b3a7ca19428383f217643ba40db81b62f1a123c61f183d080611392f710f6461a0e5c5790b6244e4306417389ea5944477412b8556015c4a840fd8422052a063d45117910296339876080ef1cac1c2407180e20314052801d2b4e2044672845b018e05cc07e820100ee04ac05b8479170501de878868100ee34ba095c6ed069a072c30e838481fb0294062801d19ca204437685270cf60d1c2f9812b01ba03f40dc83630c3a39fa095c0c5014a0074ad38ce51022116c0b9852724ae56ac09582470cf617cc28480750c3a25d2123c67b0a4e17cc9a690cd02d2080c27a83c5052211e41b0417382e60294062801d19ca0d3431b861d127905ce05280c5003a339408ac20302d1031e06280a5003a031c1a38333138a0d346728d2114462ebc6888acb18822cf40fa8246818f029433d80c50a4e1d0c502801d1022569c22d86ed192e11e44bd8b83070a2e1431340a582e6134c6868115018a05cc26980c700e218640524115818a05cc26980c700e2341408a80a482e705cc4e28d2082e705cc88b807100ee27143b78c0682e7186430d8cc2822b186486c40c7866633da062c9c5018e13546a086a70d02031403891a6818f03144e2807100ee301c08a8d20818b031426a8cc6818b266ca13861f19ad01c60388333138a03142888cde818b34dc06286af00ee247ca4883ad2236031c9748ad2818b41d41998071850601c426a8631018a325a038c28305e20a0c28a80772172044c0628bbf00e22f82062c515219a0eb424b90b9269a19ec1de817321fa05a48cd945f0f9619f406242838a2a53e428a82830a2a524421b891f075a0314a3742838a2e143426a94f9198109d67d1889709b2202c3f0955512a509c64b78a35046a08bc7c2426d8b6214cca1a425f859222a2126c3511e1108662b6923103f2176475a41f78bb20b6c0fb86fa842b187c28b874a837b0904574414b959a052c56d813309aa3fec5744133849a013669d8a8714de013408989912302052c56d8133152a0d2c55b867700e62b540b28acd09a2464456241338296460c026811314de0bdc3558d3b22b101360268219042a09048618ae8809b2b340a58adb043206f410a8a9d04da2b5428686a914de2a1c17a8177064619dc46688c90d121244297825f009a1fe43d7813284db0d2c2958fc684bf086410a81bd0c2e09bc12086e315d1085612f821515d1097e7fd824d938e052c56d81c5153906f605b82191a762b8485c8ad50296460c55b8a950d5629bc33b88cf06ee1f5433f87f5049a271c0ea8351095652a4640858d0cd20eb404f81bd072e10ea126cd3b0296460c54a86ab14de19dc56d8873230a47a45664241829643ea10ccac5159a052c2688ada82970534574814b042b096c57041a78ce6069a107c65f18f5030611a80c08413069496641d980da0caa0eac3510b3d060606f8180839719ec47a41558dda05520e3c0d91795070e0db89b4838319cc74641bd8c4a40e20dac3fb0b7506b63318c4c83530d3c51741a78c322cb20cac6250909060607090f882ff146c3224157845e1e62099c689026505560658208829b2b3453786e906662b54543817f158a149c502884f02aa149c8a5852d150e1a241998ad509220bd433b814b138e144c354814d0f4e1e843d5873b230a1c04a3c840b02ae2b842b78ae7095e0ca452b8243285a2ada0abc33315aa1244354815682ff2a1c3448a6f0d52052c4e381d515c202dc2b68b5715c905564c881130f922a8a0a5c1550a521b940bf8ac50fe2151c4208129029505fe0aa927f1eb62ba20aaca87029a0c84566868906662b54248868b0dca29bcab582f50baa05544cf8ac503020d4405b833315aa1aa45ab8ab7187205fa0c0c33315aa055454a8a87029a2a741aa83212a3a14b45378acd09221b944cf8ac50a1e3c2c0a88529032e))))) (q (q (q (ReplayFast.packedGroup 6 0x22340c38182821f024404a810f0ea61d3c8c09185031602cc001889b11e6257c08c8991121d043e001810f1159062e7c084f10922256a087c9710122023c087418782260012087cd7b11f902ce0c380b3135a000c19986e311ca2efc1a4818b021e23b20c3c0b3135a000c1e58091011e061c0c686e3038607ac4908349031624bc6bd81191e0107ae0c381c503870ccc0c681870122023c0e187a90eaa35ec680947d12c2060a0e1c333132254d4a3e8d00831b0ccc48989ad0dc6061c05986790a3210e40c685231fe624020c6c90709a2242a0c3c0b3135a000c44683330dc60d2444f8187031758241e68438830f000c19980b9913e02e444a40b38166010205cc4d1113102ce05c80b306662efca3e83d0816702e4048808f06662efc0598d008173071405c410f89a223c205cc4e300060f2c048808f0786223c28c88e7277e1eec3aa8d7b030651f449740b394164efa020c003115900463748994800b149cad28aa327362a9489885630f2e3cca001c9ad0796000c020898700221b8c0028091012a1aa405c850d087209bc0c38677021e234c48180b3120d061e3548091012a234447488ed0c460fba087c0110dc6001405c850d087209bc354810f11b224fc31180a7117d043e33b86e3017214343548091012a3e0440b881b2302216446f94850c4622e205cc091012a23744898bbf1292144421c826f1a023e0440b9181290a2312059c623280101060088165000a09945d8834b0cf2023434586e31f52180c21c8515092e0ebc70a4011800a0244049868b0dc6004402080b3286a02e480c8aa70122024c63490170aaa265205cc60b041502ce0208011000a1a2c33c80b9016637c40c380930122403c55385ff0c0e1e0c0874187a44e5322087d00b06e624da059c041000a004405c80b30dae06fca5b868b0a9a1494aba82ed0cf219bc04980912036520437a9003148e268cac585a1202502ce0088005008202e436b82ed0126024480d8aa7021e183c36284390a2a12fc29880b2821f024404985790afe268cac590130b42539480140b9a96e1b8c34586790416182c6f881bf09f25702020c011061e50349ea81b706dd004637180050cf2004402080b9031606340db86c908722fa428a40b98082001400886e30d1619e4048809501264054105917b2b820b3401280b9286a39dc21c85150166125c8b640b9812a02440499015000a01048bd81df1ffe07b46d190070dc61a2c10580110dae448c8148783203a08a42a988c48083001400886e30d16024404a80931be2010480a90211b46082c16791231f22401c0ef87831ffe4074114837311650106a06800500221b8c33c818b031a13ec3648439160e1452008c6e30d1619e404a808f01263d44799820b002250346f884fb22463e4477140118dc61a2c047809501263d441058f330cf245ecae081eb082e3da4a97890526de3d941758f1f099e3d5447d88c0800b19e404a808f0126004405c80050082061c7a88f33281a50d49ea8d2b038600d4087921b04cd061ea5b80410172004433c8187154e1a2ca0681c31179061e00280b90c8650d4020c00501720044048808f012601040dc81bf1e663c9c3218df0808302e4002801116361a2c33c8f330f66473427d80350cde1534047809501263d44070846908ca15ec0c389a2800b004404780950082024c7a8825504b23ccc002815d01724f1a020c0b90442096421394910a2a02e4020422181720044553827d0442109ca488515008301044aa427d838652dc33c868b117908861f08c9f125a09f20c3c87104423d2a05cc01106a2149405c8165033102e61a886790172145437184391f5102e6292801106a2125c33c868b0dc62f9478483c9154e45cc18785c680230d4433c8091012a024c00886e30172061c2928fa91e120a4c21c88fd202a145463494b7065a405c8129011022610c41e88922830f02e4371801106a219e404880950126061c206852b2c423c2414994b92029103628a80910126104c2068945124e4464479440d81220254354840d1f01104e0488093127e249488c88ec881b19cc40d840d290623a2206c81d0f7a206c33993bf2906248a0c3c0b90dc6024404a8929131625fc47c8d97277e10e43dd962110363e044b340b9811a19e400886e3030e0d4405680ab02b2024404a8093273a02e44c5897f1332365c2fe4187815602b41a8852512da127c75c82930a920d041b580e2817302341a880ad0156056437186790122025404994b9202a0a4c36496210a1602e20acd05904b20bfc1a0836d020102e63398091012a024c9ce94b91ba621cc9e7918512d63e044c040a992424efc47340118dc60042020c091012a024c4d389870c3617f2008c185031a0d4433c86c9087214542ab90b9129214444be400382ee0f2c00880b901220254049854f0dd214a4001835128d605641498187202a06147cb80a90ad201040e48ed10eba0fe439991e72159061eac8829082b356442948159154e45cc0c391730dd2536c212855e85230ccca5c41598a52452c047809502b23ccc1a8946b05223d0c1458f5504d21ba48a08f5f1e6606e404780950a52153c0bb840d1e9627a42b4879b175a08d40768e88881b153c0bb82290f3505661a8852903320d44ac8815902ca536c212888108190566ac88159030f13f4a8e4159a7fa) (q (ReplayFast.packedGroup 6 0x2f41b283670c4a021404a81ab0302095c9a18b8501c600340b98edf015606a2042c085017a02541a781ab0d221b9c04c821f07062e142a081eb0cca070c006817313f213d40d68b072ca107ae36e84690db506b6333868f068a17a40c981451e7d02f604a81ab0dce189404c821f170a18e419286db035a1b7a042c0950dce026404281eb00e2033c1268f2f0cb6197436c8461017907ae04a852b074e055465041c3852e00320b9d3af001902661a780990062008404b83610331021604a8b85170602ac0788095069e1b9c1c48145010a00344a8819c82ab130c04ac16903e21b9c0d580b702aa01c404a83df074e289c04786a90d2219c47bb95e306fa0e8c5d081b6812b01c405b81ab02d2080c56c862504ae13d41039651010e170c78d809502e5055620e86e7068e0d9445d81ab03861a3c2f0815518ee01d40dc834113f205a20e1c6e7068e0d9445d81ab0386199c831816913f201d20e1c6e7152e42620aac6ff0c7e0d942f095f902aa44320dbc24717e106ae19983a721c10656755817b1d0d05be0b78a5e823f0cec6ac811f04222f6c0e289f6831b1aa47b54187869610620b7cb7d16bd02ee0d282b304121d7c05d413b8276191c32892028007000c8e0416b80065a82099c003131104b6001957e824b000c377410f80061cb205dc0030e5102e600188288167000c91240a98a8a0e52050d3ad05e102567fd85e8812706dc0dc940c8123251c095408f811e2eec69f80b701222d5c69c8d370ada2b540fc8c1105ea0c545ca40919a6e34cc5dd809119163fe42ea809315a902466998bbb012234e42b68ff90baa2b540fc800b01270854668400b8d5a002a048c6e30bca0ffa047c08f074e34da047c3151a6e2eec698813280270d9400987c6811b0e1cac9406b880202da020c17102de008c18d401386ca0d3c37381ab04b24eec64f80ab068206e479740118bb2508a002cb9f13ce028457e4003800609040c38011000600144328f191346004c83980d911be02cc48e4013925623f40498011123a442c3dc918100061c2400288650d061a543d795250462004c05d8041100e50cc88140418126000c008891d000a219434186950e121ebca928231118d00160c3800503e205ac02083e1032a04940018691011a05a403580ad021e095c34a9073027216345a240418f6e00440488041081e2392020c00503e206540b587b70f46061c001808d277e249448089910226010412d81d5095500160478005030e05ac31287a30692082c33d89190151023e3db87a3002202440c6812c800b05ac3f98751030e02440478005012a01ac0e180b911f235ec45141c38122023c4748d7b112102563f987b7008202e413d4005812a024440a8f8109461e8c0029431121d065604a8091102a3e040b587f30f6e061c0018169044202e413e416b82d6237c7f088fc82d71e2c047809302d60a04310899c82d71e8c133412d91ca50c448040a980060edc054412591fa1edc9df892b03d620543d1878b01220254047809302d6065409281f1061a0c1c0898657126a04b40f68281059a2512096c091012a23540e188da824b06540b5800303d6219c40a87a30f1619c4047809302d214aca44812504de263c46a89a111b504961a58187011a24d40b28bb1025a049450191ef007506560b5800310ce1fcc3c58671012a023c04983ad133a263c46a861f00e610ec46d8517066623720b5c1870f4607ac00183490c4a02340ca806b2c1205a40f8945d060e0bcc82c8faf02d61b3446141958022000c0f5886d0fa21e8c0c382cf03e20f3c0b4866d05e619ac184819519250b3e3d18867102a0c1ca18865704de255400186710c3e01cc487426f812202544a681c312fd07ae0f5826f127d0b3635884f084df07ac1378095012220547c087b70ea2061c047894511d24efc6bd892300d6224213ec94500d609ee49193bf11d109be4ce878b0022023c04988d5131e228445841eb83d62672133c8d12862234a110c187000605a44bf806b0081082e4769431120d07b604780932c7d07ae43387f30006187c05c83b7000619c4199807312bd070e28884f0830f000c008818386e20072008c003002224da087c0030d061a0448540b9812a023c30f90b28153245ca1888f8808323e49df892880230e9c4ce4005812202544768f8111e5000e1e58937000602a446f400380060f2c0994003800607d447e400385b601044d680030122023c049827b0f1a1e448c08755038a02e46bd80b3061a244c4838113002242e400240b980820b6c047809304f61e443aa81c50f1246144d68003012202545df86e9066623cc0878f810306061c47640b385ea023c04982db03ea0ba2054c003012a02cc05480b90386226c44f8885113219dc2978be30922205c40e91810f7a4efc4468889112250c489581f118c6229a0e1c3cb126e02a40e28994817302a400183cb0172239c442818b838a2efa05cc0b9015202cc1e5818b1a020714497418b8122023c6bd818b0ea6243c8c095348317024404a808f07c902e605480030171043e4798513110902a605480b3000641d2054c9ad0dc602cc33c80030122025421c810f0a4e3fcc8a5852d0152207427788f3124e061c1e840a98872043c4d686e30cf2149c7f980b300060f2c04887570f7a02a40c5818da77e103a0c5c091011e) (ReplayFast.packedGroup 6 0x5c6fb82351cb204c402886c10d6a19e40acc38501021c4c3ce83a5246d04de33c85e8823719e433d82b3034a0dcc03d81cd18ba046c0bb854f09ae04dc51c8397094a16140bf41379ca2366c03d923702ee09a49d3405182b235dc0288d6c826319e489b813107ee179a098c0171bee396473481219b0e010c0108e3b046a0acc35f86c10d6a19ec35e81a5024211247379647073636948d782450ef504861528d86802f06dc00b40959cda595200bc1ad0382005a01ec021046608c46b8401b8dae385a00bd365007a19e4af1803d0baa02dc0d680210d7e197432d86b50cf219ec09083dd0262172c00d8141002e35c46e08dff04664dcc09b8e30802f06b405b803d02420f74098801b0282197432d85d50b96164c35f86b50cf219ec00b8d6f0462025409bc6d70ac6447204acd6f1ad2008436086b50cf219ec6ba83852cce0c4c1098c5d09a62f6a00bc1ad016e00f409083dd0262006c0a0865d0cb617542e58593135e08ecaef870b0e2647243ce8203012a147401086c10d7a0a9c6fe8dbf01d258bc9b981a3002e3874547872b098e389a04ac269055e0b7a00dc65d0cb617542e5859300421afc36086790cf6359c6af8dad1b6236a474b8e43008a0ac4385870d23921c643ec91f7042e36ac0e7801b026e464c04a88b5033a36d4711842f23c641a41da825b064e397209bc269051e005471190e71b6904c601085c52c1636e41018d671b5a36c415a826912d104862ea813081eb164caf1403d816e06b401086bf0d821ad435e803d07e258ac6c38e3b008a03d43bd960b1c2621a4385870d0e261c643ce80211c76582c70982b1045e04841b8908f05b904868ec91c90242008471d81411b96582c709822f26e639640d182b100d219ec0b98137122a03cc6ea93a1030a45040bb8da5121238a20b9c4c72b1639e473786d71eda39ea090c0211c76582c709822f0562164c10b81cf1dbd03d605b803d035a0fc4b1581131b0e03d48ed814922aa05ca07ac0f50382372a01ec0b7007a048420241ed80421b0435e81c383ba56340abcde9040504c632e865b27964b9c2e741218cf217a40ab81ad024204c40a4412184064cdc01086bf0cba196c36086b50cf21af4b058edf0ba60e1c22e80e90902158c395812082af19e40d685e90b26080c134933700421afc32e865b0d821ad435e81c32c163b7c0a085d31b7a0e1c6e0845d02ae03a4240856306e61cac6e241c3835a05240e0d3af00421b0435a867906425b741c2403d835a19e46bc8d771b0e0e349d785e90b2607046b481411ace00f426288511b0907069d7820300421b0433d86bd099200f41ea8d670fce3b7c9d09161070e24540c28d6a835b06b471f81b780ca19ec27a83c6835b008432e865b0cf213d47178d73008a06b472585ef0bd20fc42c98e41036e00042e9822f10d21bc43858449239239148fb90e71c3506de5158e091c9d06b60108e2f0476052a0d5cac707622ae20d4c41d1421008601080b682b301140218de6806319e48d6402182b2008404d8031012e3dbc99241a786ba08f20bcc679037905660bc865b0d6a0562014c6790cf600a49c28ba503f2328469241818b9e578a0bcc6bf195a05820b9c1791ba9058633c867b22390566163917482ab07ec5e2410f8fd6043a09dc6792bc504e633c81c703f2052a08dc27705b90436312810c82332e840db813a82030bf48f740af8696025c05580ad02b205840ae8100809b443c04280af009a0d44993811b0dca14a4038824d095e1a4408c85e728b5046608c8070823701c404284af0d2204e408cc6250a520ccc65680e10c76094c65d404d809a03e6199808e809b1aa407c804d0a1e013408d90d8809b021406c80af18ba30fc5ff8b3506aa1f3c02640f98d5203e42878119023703642698c0d28f62d0208cc07101f21b940299047015e134c4bb853f190d03e667786811a0e0ccc07c8c1301b21abca3d8b3481f319c434a80f910c9045e04283b881f32c8407c87f90d52023a07ccba315921d2407c40af84b64362029c68b038e05cc029815506661a2c9ee868f0cfa134c0478d270d52143c24580af022e175cb0e81c11645045e2698b3d180e31b489282f50ede4fc443985750aee165408d81170f5a04b2057c17300a6134c04280af02aa1b9432d8269030201cc12d8a2313a2301c62081190e7d02be34581c702aa01c43458333168e1a3c6ac81a9294a33ec9ee867d1ab635546138d2d1a7e339c58b82f5082251dc0d3885b015e166465b405382aa0ccc345868f00a6356467d8bab180234240648ac680e714a4126405380a605543728085003a096c294865b049a2c84345833327ba19f40d5808f0d2a1aa443288670eda1e8c0398ba317120e42029c085003a055437283330cb62b245fd8ba719ea1aa40d58ba10ede07c45908053049a05a20d5c68f0d162d120c0c6630cce06020d4c56d0ae6354a0c0cfaf0da63f320b9c1730d1635520b9c1730d162ba4345868f1ab203240c084890432187c65f41818d1634b2064c0c90d5a08620b9c68b184d0556345911c817b40b40f940998d522d6204ad19323120052042c6e7012a02141b483a7043e055420e81c31d8e3282042c41d012a0d3c0d586e7010a01c431280bd06ce026433193e90da618341bf85bf17ce115c5c28027015625446c5409980e2))) (q (ReplayFast.packedGroup 6 0x37da00dc031002e164c00280210cba1b0433c86bd00a2361c2d98d8900be006c6b682ab0272591c6aa860d00e1017e6c08d791aee07a43f488250c5d01460188051029608d40f68dea80a300c400b8593000a008436086bd00be16cc73a80b70806006c1558df72c8e010cadb80511cdd017e002865d0cb619e42e485ef0802008436086bd003601ea028d2c9253d00c600b800500421b0435e8e3b1c7216e471a803100f6008400280171c7616e471a8e39006204c46ee4031804219e400d831f040638cc6cc82690651005e01086c10d7a070c01080171ae219e46ee82390379006e03292e2802f00c401086c10d7a052c11b81c31ad900160108017003600140288d711ada01bc11b805e80a3006c0028017004201446ee8e33047202062c3805f8cf219ecb224051803600c611d8178800b00c41f58081000a017c00b80c10036175401883eb19e200140408051013626bc05d80432b6e0254388875f02ee03a42e0954b1ca6285c73340bb82ee03a403483eb013626bc6f584492bbe02ec3888de50ebe285caa58df4818300140408017003600c41f5805f018237ac6c8803f0129030635e80210d820aac33d88a50cf2010cadb870d0e3202546ce8277238605dcb2481690da236ca04ac67901ea3a9202fc0170036008433c8e351bba08e402180f51d2500160408017003600c41f58051013626bc2ea80210cf600140748cf12c8e017c0bb8e631bde38dc1e380432b6e0e2c38587110fc21d7c8b18e7308ba1204071854f033e0722002c67b114a020400b801b00421b0433c86bd05560254b248169018237746cc8dad143a00140aa86d08183005c0b486bd00421b041558679018228446c840c1803608ec00b81690cf2296204ac02102ee02546f78e371b4208dc68f40958d7e1b0433d839b235e0672040c017003600c41f5805101361afc360867b012a35f41cd9647235e0674040409b8baa197432d82d30b9204ea04ac01b004235c400b8d6d046e00c41f580c5135e175435f86b5012a03a467894950902038c0bb82690a9e158c3cd81bf1ae9025601883eb1af2005c6b680211ae2006c33c8d65010205dc8e1871b23e603d4ad740819ada00846b88d6504ee1af436082ab0cf6229433c964902d21b446b340318062006a03dd58d054501be6b685871aed014600d85d50cba196c33c81808037196c35a801b08ba116c36c401b8242043c0378017012a030404d83f700a2020403e870b0fc247240928021003638d46ff8e33071a08ac08d401b846a58c403d8e03071a317c1e98e1108a2006a040c017021e01bc09080950182026c1fb8051010207948e9408181024c4a098c6791422003400c408180421b0435e82a307ee1f8409280811c3e388462f838d1c4e0f4c22886d71c5904966f58de7071a317c1e98df508a21b5c6fd40818fc201a401081d3010238d4719838d2756049426480f32dba3702040c679046a0abc13580810e261e7416e83710031026e0108e3b1bee1014734823500860204385870d0fc247648e487192b5e58c47378e1319ba026c0b940c1812a0484087806f002e00841f883eb1c7637dc028823501021c2c38691d923921c64b188e13013638a406085f1193a04c473d85f51cdd026e1688df7004238ec36086bd03ca026c07482ab1b4a43dc8e1817b1ba9026e04d8a170ee622dc73c8dcb21c63752098c3f117dd0256090810f00de005c01086bf0d821ad435e8593012a0fc41f5962b1c7637dc028823501021c3438887d90ebe562c1f48e6f004e0e2c098877b095a0ed42178da501d202c496c8c7910120a8a098ce6f0d7e19ec32f8f1102ee478c6d281851baa141c2de81a11cf207240df908a812b043c0988405002e37dc2c9806f0d7e00a4b1d94e5012a1b5c8a541318b2604da090c6791b0e33f409040c59af2197432d86610cf21af432f845708ba116c23b8d7d0c1a36146fc80c5098a302a090c10f1b0e0fc46bc83f71aee005c6b680211ae201bc32e865b0cf204846b78aa105aa04c4114938082634eacad78c5f174a35f46c28479037e2f9a090c0171ada008436086790d7a35ccac682a303520c82087c017004219e433d810f0bde38ec6fb8235024218ac72f41218cf60f02087c6790bde361a03dc0211c6a58c4703406f8262164c00b802100f602dc0378ddd1ada37dc6f58de500d20fdc15980511bce0e340878df500fa1c2c3f091c92b5e4eac1e98def099211446dd8dfb0b66375c11791f71bb6182c8e2410f8366113c0878c5e80df02dc03d81310b2600840908d711b0e35d46bc83f700de35dc1c6814b045235bc2d98d8908a20f4c8f980211ae20694099412180f6008436086b50cf2010c0908e351ca608d40ac4121816e05ac1fb81211cb105ae0218069026201ec05b8593004210140bf8e511c6608d4040870b239258c470185b31cc211440b5417f8086164c010838d02fe06b41158dff0b6638f42288dd0835b010c2c9802101021c2c3f091c907a6046c2288dff0b6638f20bfc2350295046e0e88ecc80f7005c03d867907e217ba03dcd871bee02dc1f5962b005237dc02180211c7608d404087130f3a1c44407875f1cb21afc36086b50d7a153c08d877b095a13840b4817700f5046e0898043004238ec11a8e590d821ad41c2811a82e738a42f880c08263008409b8e3b1b0e) (q (ReplayFast.packedGroup 6 0xe1178002816702cc03081488167081c02f820f0bd5000e15f8ea31d3202f40598003104a4a9c0ca40bd889a11447754021804202da032ca0d146e28947948a3c804301942a3802f275e006c27a93370a5a18a4199868b0dd246a4654863b018a044c0308009090e19b48a68741004203345068a3b13ca02f451e40cd8666023c289939d005e3fe42ea81f10d5203344e08b74819b144c0a98cb109da2f2440b882f1dba2f0a062c02f00ca151c9d7813d007a0522032c01b08ba00f4017927f1ff61a2c37493a327aa158c0fe86c30d8e0e1c50c8edf00ca11e43b9814880cb1ba42b1801b1ff249fc34593a303fa00bc27a93af2c0a17aca9789590942031200dc065005e3fe427a80a9003650d2054c6e90595019601e802f00d6019427a80a8815b08bc0a540a9ab1e149c1e3403d805e3fe4199868b00ae1dacac785270272081a017c02f007a03bc07580cb0d161ba43c9958f0a4e02dc8d480a91fce0472054c527006e3c44619403d805e097c7fd82ee805f1a2c01782a102e600f48a583330a8e02a201ec02f02e61ba4457803d08f202da01ec0f1005f00bc36186c70546163c0749691007a05842a28560807b163c01780e92d221b0c29386c7054614a44e980ad06661a2c066817502f237c40bf93f3027a00d4084810b04c2182401e417f8b1e00bc294852713a602b40748175029105e60bc814882eb1584b4889d31e2226e40ba4179ad221ba476582e102eb047405b416181c620245c540e98a52274c34580e909ca156c9d194350e620522056cb57016d00be2c78ff92296151c2a28179019a05fc05685eb005e0ff48ae40ad96ae11fc8ae402f8dd2163c8a585450a8e05e40bf83330d1600bc0398291015a0d440bb8ff90a9e17ac0b083f1033a0604089819702ea05220c0c88324fe052c1388141049e06020cec3ab167506064418691033a0b540a58fa3112e06046938fbb0b423f0a0cec8830d223efc0a58181912e137c406875d03910586374881902fd00be0bf83510b1e0ccc345914b0a8e15140bc80cd072a1ba4acc816106d600bc1a0813d030a05220b0c17f015a06043458b5702c10606374817f1ff217ac1fb881882ff163c8a585470a8a05e406686e9199e151c4e980b10047008c619417981c603a4ac741738d86437a041c0832b1d05c60df833302e20dac3e0411d8802229409e9649029102f629383332296023c296811d0f62211c2438657230250249cd4005800a02f2039c00500e505ae0028f5882c300145c34159800a22f20abc0050c910556002877e82070014081413f800a093209dc0050ac904e60028982801300140044137800a3c22099c005204d04c6002839e824b00142654121800a16d208dc00526a9043e00287ca81eb001437b40bf800a02fa062c0050b51030600295d281770014a3a409b800a559204ac00514ed022e002946081030014a71407b800a3fca03bc00504e501be002829c80bf00148ab4051800a1b2201ec0050cdd00c64e093f101ed00a6a42814a80430d24181401d880e102443083db078d005e00e8017160217540268c9100421b0c312816903ba55dc8c484c08043005c2ea801d08362c0200bc31901b1001600280310d7e1ad40a280170ad2058200bc017016e008400286bf0d821ad433c86bd07fa0fcc9e595e31cd2372cb29877a802f02dc00286bf0d6a005c1fe81430ad200f200bc021016e001432e865b0cf2050c72580292bc6477400b402180421ad435f856302c100860028031028a02dc00280890062050c01086c10d6a19e478b8df300ed00c601880b7005300f472580211c5e001433c867b270a00a411883a11bc100f600283fb1c7e0fd472083fd1c92008471786bf0d821ad433c867b0d7a46cc2ac8d01095a0cac09f8dc3270a0b8c26482d918c100c600b80050cba196c33c803107fa0fcc7258181000a00c41fe8e4b07f238fc0108e2f0436378411b8080806319e4514401b88ce441200bc6bf0d6a15a2002c679037a014400d8017000a197433c867b0d7a00c40f8805f00de35746b7803d1b0e17bc03d808b1af216c43078071038e343c67084ad09522702045c3ad011501ee27a867b2ca235da037c6bd00421b041018de9039e13d411d822f1c1e37f41578e1304d2164c33c867b00de380c93e870b0e2a48543f08805049607a42f88e070b62385c8af8071299501be33d965080bf01440108017006213d400d80050cf638e46b88e191bfe00f471d805f2ca238ca02fc5930042011402f88d71c69017e9d780210b6238f4223807d0e1607640cf813d03463702028c0050042014410181df24c209a4103806500be38e46b88d9900de38ca02fc17900a2077c1038065040609a49308017000a017c1178e0f1b2a380c037c43310a9017e002805124c205e40ef820700ca080c134801b002e19e46c08d6f1aca35dc01e84930866361c39089df100a35e494585b11b11014600b8679037a00c601880511ada08bc6eb4051846a246a018c0211ae237741158dfe8037005c01086790bd2578c6c38e3b1c2608bc0de401780421b0433c86bd002e17a4af182271b0e38ec00d80311bee0a8c11a8a568063008436086bd03ba055a00dc2690406008471d8df704d638a200bc0170036001433c80190d7e19e433d91992239005e01880170b72361c0a5823503da) (ReplayFast.packedGroup 6 0x2be36e86db0a5a18a457a8263160e03ba046c34b067a199c1a0816502a2005c002856f011a1adc36e86db0a5a18a40e5408d8696046c19e86670cda0d040b2815d026a023419092ed190a494c06081b114aa051a046c0e105920c5c370400584d20d2c0bb80cd0c4a41cc0028259015e578c05085e9266e43d40099249064200048548f5d056e075c13c8ee1011a494c044836b02f1073624880f083972bd407441c98c52036433b87950199070e90480a8835b05940ce81ac83830ddc05e41b9882203a2011c017022e052c0a680230506071a0bec0530db5008e0e0802302fa0562011cca50226540c90c8529069e065c0dc80d12966008c96c41c18226566c55141bf8dc6503458e82fb01ba0c5a0dec0c717c603c2019c195006506de0208195097503f62a9954b2c5a03f20d9c45b062d0366286851101b1023e281808e835b141404741ab8a0e023a0d4c41f011d069e27b808e834b152c04741a18a92023a0b2c165011d067e24e808e833b149404741958a46023a0c1c5e504d9060624b839c82ff1a1c8c64135869604d20bcd2f908d9001e319868f000d05d62888cfe82e303a428f80d282d327cc4e18211146503fe2ec80fe82c72efcb388c4a826b0bfc29d40d5869204d200eced90039003600b80d5001a265a0b0d353011d005e00b8d54823f005c08f415b802e193a0acc01705c9053600b8d588273005c50f411d802e2de208cc0171459045e00b8b2e822b005c639410b802e2cfa083c01709b903f600b84de81ef005c27040f1802e34b2077c017197d03b600b8bf481d7005c66440e9802e339a06cc01719b5034e00b8a3e819b005c6ad40c7802e3532062c017183502f600b8c528167005c4fb40a9802e343a042c01719c1020e00b8c2680e3005c5ad404d82c6023a020c497011d005e08b8017009a0214038835101a6169405b40178166021400b80d90106052c0208c1d182a05a42ed80a88167013408a80710666149c05b8169215e0e4a054c1f1023102364a3877d0119029616d8bd88107045c0388625016e0214026841b20e62fb48ff83ed219a072a032c497093219a4312835703a90106020861f01b234c40a5404b926a023a020c041074e3152020c25b0776060c312835102360eda01ed337061500ce280808e801b07c40068d551cba07e40d5402186ca550a00dc6270235002633b8872800b02bc1f040039ff2001400183f7016d000e0018037000a5a4409e915d1ff21ba4ad2964902920fec0414003804202dc7fc800500060fdcb48803280073fec0028ff907ee5a441fd871700060bac00d800906661a442a784a3109e00f44404021803600140048ff91ff6000c19986e90d22153ca1a8547004246a41fd82eb110600cc251884f007b572413a814a806700147fc83f722ba0fec00d811c80430014ad194670782149c010402f9222225c0a54021800a1ba4a1a8547027a1f2200dc0051ff2056c1cc80a92869001605b8ff900360fc48ae868b0dd246a47f380390066009c3009691000a00dc09e92108037000c05b86e923520014199854f0012023c0a588831ff60bac7d1801b1ff6008406d8bc7178607dc5bf40218f3e3fec54982eb1ff217543488021183e2fcc6108bd90a2215b400882db07c62e544159049085e195c8c28a1f09d500863cf8ffb15263fe42ea94850f4e1de4010884d2212353a010d4850f4246143d3873b10620bd47fc85d51ff61a448b393b5172a287c6718c6f0ca614441d481071142478c275401b95262bec5aa8b0504322d42002cff9000a0fd405b40059ff200141fe80ed0dd257642ad887508fd00167fd800305d602dcac786c70a52149c2b08005066600dcab8801b006a151400194b324fe5a443458145245200841ca81710081006e00194b324fe3fec7fc8079001217540a1801a800b3fec00185610a8a14b4ac785270a52142c37494b324fe3fe4b48807900121754199808f0d16581c09e8145000a00e401087f7139602dc8d4802f0036273c205815909d60bcc40b9181105e0c1c4d989e3276a2782010d58f0a4e1ba400480030a9e1f9467682051efe02dc8d487c50041001693f958f0a4e05142b08ffb1ff25a4409e96070a52000c37494b300f200242ea83330d16153cab880b72352006c3f28ced040a3dfc002802181ee305c0108015095a19fc683402181fa012a00dc2eb139600bc00d904f20be00847e7402f85d6412482e8fcb00431324488401b9396273c76b8a09137627fc08389da8013080c001c6e9005e006c001809701d201ba001c01b005e0ccc3748021286a156c27a80030c4a04dc14685bf0c21000e01094351be206fc0178ff9275e04f499b83330036151429691a3007a17540f8808f0d161ba405991a919524e741b581491286044c00484870006053483a8065061a1e9c3d08831230a13b42c48edd21ca355a032cbc901b6069c5e140038d1600bc7fc93af0666006c0109435007a37c40df813d23464cdc2968545016632a40a48009090e044c1b58943273a07c404786a9000602944ee8dd91382031a001c02f1ff24ebc01094351be206fc199801b266e1a2c01e91a30a5a151427a80a9027a454c0598ca906d6250c0a493a10946002424381130dd232e4156808f0d22153c00180cd00c9000e75180031f7602f440584e0817b02e47b684512125)))) (q (q (ReplayFast.packedGroup 6 0x1b1c361802700961a3434c804d22860242026c06b169e0f9a025c001007612e435c84bd0d420514035804b02420492025c001007612f425c86b90d42051403589bd217e009c76786c70d860be4335860d12b237c201dc00109721b0c76780270d8e0be40ca84bd0d72436c8d4804b099a274c06580cf00d600ec1f4404b800212e435c91a90d863b3c01386c705f2065486d8ffb02e60b0c929924911ee01ac1f48001235200ee9f3869900ee05547798335037d009e0008ffb004e373436186b90d8e02dc8d483bf097a0154030805b02e60aa4161878511ee00ce1f4806a8053052c0fc8c4e8043000c000401b8cda2f348888342803312641ac812309d1005e020810f0095004e0208032801b00a4020805e800f145428780f8800300342a7911d000e00342a781c70002056c08b86ab05ee456408981b6800f00342a781c70002056c08b86ab05ee4564089867710e6461407480f1037a47a420880d3019a001c88e80650955003607880e9018e03e428881c70cee000435581170f4a003403881c7000253040a5400d818e03e424886e50002071c17b867701d21aac0068073019a005c208856f002647ec3d387a1109246143808cd31b1e19f45984013818e003400c80e8801b031c07c849101d2144400081c70cee045c069815310660564293914b0a5a0262002c49906b200ec36281008003000405e80e90296006c0028117038e003435486a701f2001c066400d80e219dc0fa87c302e2029c059400585ae01d408a4001800202f4066800d000a071c0b886a7022e0132006c00d019a044c00281c702e219dc353811710b2206c0748013036e10440de4013822600140b880f90822005c9e782430a4e4e6c502866d216100360668117000a071c35380528003000405e8625001a071c839814d02e2045c0108016800303e431280bd001a0d2483980a100260c8408f8000802718949a1801280cf286405f81e5043a3212029c171010605649f8404da7e2020a014c03505fa45e40ef8bcd2b85008e175884d02d240ba00cc0f9022614a42888019019a021401184111616169c5839491032e027c24383ad02a210ec7d284f08033044c294801b003202a458585a7160e52440cb806509f652542b040198a2214a400c848b0052013435d805302a215a40898193013e11ac088801680a7122c28884ed0a5a158a026c1130a52065c0a884ed0a5a046c35b8562805300a430b811906a2046a014c6750032449a011c01b01d2033404280a90226146c33a8019017a21cc0749185108633cc0a88ff100e2221c00b40198d5203e2003c01902b60464038814b03ea005c0e080070105006e0338029038e006c0028265002e1884041814b000f0864003814c803700141a5801b0032001c011403b807609744fd861308c622aa006c0050696046c132800d02ca0674080805100a6023404e859d009902360ce8165069606b40d586cf2a79014e0cf81a9035500360028119000a0d2c08d800d0a2a1aa40294067800a0062029c0170106071c08e8d02809b061c01d86cf009900a60028070801b001403880050232020c1a5811b000a099400681c70cee031c0c69181005100862b686770d5221cc04182c101e100361a5890d0a56059402081ab020212fc0d48b42801307ac18b4005801a3d9c03380530a5a005c002856f0c321a9c0e3867302a2059406c802101d600242089442801b0034033805306da0dac002834b011a05940ce81a10332025c5de4067801a014c36a836d06d60d2c294854500ce4c9c07180ab2cd6066419b81310a521b3c36a8cab0ad204ec96985ef1889019e006836b06da014c367863d0269014e02985292295014e002834b00a602340b2819d011e06b4026819f013a0d8c29e870323be019a046c01701d2031c33985530385014e00b80050ade18640e3867302c203c4010c0d90d4e124401084110eca3764425852f0189008607686892249003604686e7294e01d417380050be2034419c92f900a62e14240815f02ba2aac010817d190631d43148145024e00742ea82430019014e0f5866500a63224295883e811b005c00286190696023412180d505160a2408d810b015e14b4070814702a20594131817501dd051e1a5808d01aa0a2c08d82430512038428a8017000a15bc30c8673028e06e48524147833a0662070c005038e005c1a5852b01c205940cc410b811a090c12880d505160d2c08d92f9002e001430c85f1038e199c347833f029a05940e4810a815f1b7405786e081ab0234128824325f200140e38017069603540858165033a0cfc33682f30cce023c0d586db0342069420586b701c63e2405588470556066c8c083048217090c00b810b0dbe1b94070410b802e042c12180e10dca151c09ac7bf0e45038606c856f0c321a9c3398765279e1044070410b8ade1864353867300a605f408586e10dca14b406c87652256038206ac08d0486005c002856f0c321a9c0e386290bf6211c06a815102ca03840e685f881c303b451880ea81ab02bc00b8005011a18a41a586190ade090c33992070a160144149960e815f005c00286190ade023412186290ce60d2c35c86e50d96035419f866d015e023a06ac6e5002e001430c856f0ce60594057c0d9240d023600b80050ade18641a58341067a05440b2866d0cce023405786b701a9) (q (ReplayFast.packedGroup 6 0x5ec80495c3034d015e846866d04d241bc8c381d305725a7c124824b201217c427d938d13aa441c84f40538002179402d869900d24eccb0582270e2e026c112904f1fc6434c1568043034601f438580b91eda114c86382ed219d011681d93b3209d000e00180010bca036a001c001001e052c2f2800318de08445ec40038002005400b814b045617443e685e5061a1e9c41880450002269402d8c210282000c6a38375273e07141a9831318a228ec7e781271dbe13d40298202808b011411585d504222c0c8724045800217946a78211183d005e056801500ae02040a5800100b6582c76f81df20de0abc101826903c64ebc27a9337000a128c16b806900f208ec85086990d361794060801f002e01bc0c0909107ae3d3416583e9008a425c2178311087e017c29a91508103015c00a814b047608d4832903b0002179402d8699013601e4180818080cb000402d81410bca1a6400284a30972026c1f6903b212a3f6402184c900bd015e00a808100c64b940008057029608ec11a906500ca40ea040c00100ae01e4204806b0bca052c11a83012075015e00a8057029501fe03f800080af000402d82d70476015cb0590a100ff1a6476f81e10261015e03c84090002018402d80790d321fb42f2806b0116582c27a89b9025e05047ec831102ee131c07e40158002021c05b80830bca016c34c8081266e13d49d793ad1f2601fc74a83f507f602547d58fa7002a1f8c62f8fb50ace02247d640158002021c05b80830bca4eb47c9807f1d2a015c10381df1f32073c27a93af00b61a6499b8095002a3e74158808504d247e412585f101123eb4a5b96871089022600080151f3a016c04380b7010617949d68f9300fe3a541fa8fab07f63e9c1c682b10892050c0ff8f7280ff01fc00ac001001e021c0428269016e020c2f29249050a0a5c9878f99002a3e4c0eb82b704be4ebc9298e9513da01f4385870d242a1c6492380a3064605dc0b687e4810f003c00080b701063e2c2f280871f3a052c12f92531d2a08ac9d98f92810f052c0008f8b016e020c2f2805b046a08a474a8f9307ea0fec1138fab1f4e3e6415781431ee648040d184c901ae3eda042c00f05d63e7442682030cfe3e2a041cff9000102060008ff9016e001426084bb07da3eac04184c9098a0202041c001001e02dc00284bb0cca19a433684c1077e1794041801500b602147ce83fb1d2a1a6c2518107101e1c4448895e100de3e2a042c09724e64ecc1bd8132810702dc00284c107f63a5401f83ed1f5612ec251807d0e22203c07b81070aa61324040cfb52b523dca03fc0ad1f3901de119814a80eb003c632404f80021a6c34c87ed0116013c000813100d60554165407380b601c48508239028a3b22038c05b045a08ac0a28ef880cb1794111405f80fa48ec083405ba4fe000202ac03900a7280c12a9186802700040ca804109720ef48d482cb2b16004a026c005233e059a025c979000100c6007803116fd006600c883e80630004001818a805f003c5bf402d8002003c1a486e30d16096431290471909009e0fc8c1e80473dd45e4400f9ff60002002c0011ff2000493f80010a56009c05b8a930d7246a40ca86a90a4e142c34c8005096212dc1fd889d013600047fd814922aa003a002c0010d3202dc0138ffb0d7246a40ca852b0a4e128c2858005004600c408984b30282026c9e680e5005a00041018ffb05d60f5c03581b3005e412c82490510aa604e2017c00104063fec175802e8063012c25e402d80023fec54985d50d520134016865500622ccc781404d8002080c7fd82eb07e206cc0268911029609c40a08896809b41347c38f3d20963ac403f814112e500b60008ffb04062a4c17585d50d520134016904d1d62413c0739048805b00041018a930d523fec426802d0b162efa016c0011ff607142c5816f16ee40d476b903a8047000400286990a563fec01380b704062a4c17586b92352065435485270946142c06e80cb01be168c11280b500d60f5c04083e905e652041c5802d06da050404980e50046013613f89e48047008c0268f4102f63ff2026c04500fa1c343ec83b5065e3b5c2fb904f10ae40ea011ca071d01001600080b7004e2a4c7fd86b923520654354852b0a4e142c4e98087028a12f400280dd044a024c007c0e50406175410280230b162792002c0010d3202dc01386b9235217547fd80010a56065424d95c30cda19a454986a90a4e142c36386b9110600eca7a800501ca080c102800f004500ee2e3800926360c5a013c0010d7202dc8d4852b0a4e1b1c3618ffb0076009c24d84b1096601344e980890256097c177404d829204f406f85a30c8100ee00086b9016e1a84332803b096e0fec0a7404b92960522013c02700960004103868b00bd012e00080270076149c25b86b90096065436386c305f2014c77889d3154a032c067804d0291014e000802700761ae436186c705f2149c25b804b032a3fec4e682ab0292408c92488f7009b0c5c09e95a32352218434c8e2b0b021824a1a404b80021b1c35c86c31ff6199c0ab869d040e06d40a48109027a032c92480b102e500ee00084b90d8e1b0c86d84bd1d9e3fec01d84e520460e1c76f82aa8077000493f803b097a051405b8001097a102434c80c08077000425c86b9097a00ec8a48caf016d00ee000803b0972) (ReplayFast.packedGroup 6 0xb42ea801f1bbe00840038bbf003a0204a6a40058002008428a8083000a015c047800d005a17547ba8bc90c4a036c5b58bc707462f3c07f86a90d563814314801516ea0fb41fb88a52176096419889fa801b4964004c0011751001600086a50002020c2f585d50042026c28a8022800735143a540018106000400880b6800300140018077016e002401e8019004a00d401c82fd00aa09541b18f952dba264cae180130042000c00280b7004e002401e8019004a00d402a96dd06a6095417e807700f6185c1a48137010208042ea800d003607bc21e84b9097615ac1d681130002005c00782d7029610a4a2f917d27e20f64029400f8296175444b855908523462001c06700ee000c05b807d000a0044004803d003200d400781490252005a001c0670052000c05d802b00b20f12015c067000600a4ad1800f02060522001c0290042019c03b8083000a12e42608003008200ac035847d007500a60338077010201f40028011001200f400c80350072003c7f38037075a0524089814b00ce01f42ea8379007e0c240fc802900661e8460f8fb900c500fe1bc83070f4e1e8441887ad0b06307c62780631a9e0d540bf4037800a00840338077097201ac02085a3007500ce0a581f91a9d00c61af9430805b01e402d402780e6016a00ac19d027d004602d800507f64942007c077173100260a58011160e010435480210012011401f8037005e143404680a6801300440109491075a00245a68c19177e020c2ea82bd1a850026008814b00662c1c24c8041008600240078b40801300440a58033160e1264020804300122ecc007c52f00ee080c00f8046801300440a58033001e2c1c020854f0cca04a4a4881f520c20d4c03b8083005a0022007c0110252052c606800f16d5004600b80490296008404185d5002200dc60c8d4313d60bd452882bd041a0e3c6a583ad23fe015c001401180b600c40a281410226020c024814b004e071402282f503ea0c343d388310baa00840338063011a29440089357010a017c1d6808900ae11ec00a4027829607d42ea804300ca27d401389eb20c20c4c1018fc8806301240a5803113ca003c51240318092052c018800f038a01d2007c1f5010600142608203097612641d681b70baa01dc021852f008e003c15e8098808f4144ad4809f008d012601f89d7004207145a64033804e00cc0108b4c80672c1c02086a9004e030c04185d51656085404c402d80ee032c0dd85710291009e16d814a80130024043401f8f3e0d3200ecb330e9615b45e340178062279200ac00500d612e4232866d01e9000e00284b9009a126404e40018296000c00a8033000201bc00e80171d4d00760a0805a802f3b242518017003a009c232846701110076764805b00ae020403886b70d763aec00e801e804f00141f49331093212e200bceed080e132402b81071a4e202c10891d92cb9000600a805b028a009c01980150006016c6c18ec900da005c16b804f00e601e402b80210002025402180a10a2a025c1348e8b02823a9c0d180511d7600b4024816b05f627541a98efb057e0184b24806b283a3bbc37e8f0e80c309a40bb8ef5273a0f6406d40518692018427a93af05324e841b1818900a1005e764832300b6005c76d82291d76018476f84f5275e4cdc101807f27420d8c0e781df1dd205dc0c28ed312c63a2a027cec900e23aec9d7801d2741009e001806f00b6005401981411d4e3b2403b8021010602040138edb04523aec9d7804f27423bdc04381770aa649141a980fb02c5009e03b806700b60244049808b1dca013c1898ebb004e036a037c02b002900ce00a805b028a005400180332766015c03782c52c16563403e86b70d76010c04b82a8801f003c052403b801e00ea000c25f000100f6007803c8017002c00040a1801e4ce204fc2cb000102760c1800081370004007810c8133003c4264097801e4bb204ac00f11ed024e00789648123003c924408f91060002046c00f1f81022e00785c6811350d40004087a81a0002042c00f128102068d4800080fb1a7400040798d36000203bc6e3000101ce34c800080df1a3400040678d160002032c00f1401018e0078c6a80bf003c63740578bca0002029c00f17ad01160078bd88087003c175403f801e2c4201bc00f18cd00ceb058ebb1db608dc77c80010bca220a015c14500b5005e77c8ec904623b6a001c01500b601e4001802b002e052c01980370532007414a801f8002018476f84f5275e4cdc0f1812f000a10240288697003d00de039903b0466419200ec1290812018c00e4033801e0bac00bc017005641dc001807721a100ae0018017002a00ac000800f00f24ecc911868d006a079c34e86b70d760bac0338408805743440a582392c16413a001c017002a000c000800f0bca016c34d86990282014c83b8fd911ee0bac0d1802b01820194022804300fa1c2c38691d90e3200cc01b80f310ba13241f490948067000402d869b00f200ccb27818f03220a6c0284033800209a42f28f4d014605dc7889649006500ae007907705d609a4082802b129e0a5c14a80511e9a001401f93a100fa05dc8f8402b801e19b483b82eb04d223dc9248069008a010c03e870b0e1a483c90a871900be41bc02b81d312ca00ac19183e1248e275415d90a280bf09a4144828b050e3d3402880a302ee))) (q (ReplayFast.packedGroup 2 0x8428a8cbd00b9000e000814b0bb200242b68007000a07e40058002801300140a5856d0bb207e401880c909121234247821103f2176434382f50ada0ecc2539405047e17443d080690f5e20e40bf9573063a04b41ad829f23c206bc0ed8451142500160a58bc30002002400283810086080c01780c30106) (q (ReplayFast.packedGroup 1 0x12c00080051a9e008404185d50296000c6a3821519c5000e32681f90015000601080031a8600040018d0709a2348a001c0050006052c00081f90bb2) (ReplayFast.packedGroup 0 0x16e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39013 : (runProg 6 (evenMask 217) (s39013,get4 s39013 0) p39013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h8 h16 h28 h30 h36 h44 h56 h64 h76 h80 h84 h90 h91 h102 h107 h114 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39013 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,Z7318,(R u1 Z3 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4988 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1866 u108 108),(R Z5471 u91 91),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2749,(R Z6410 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3881,(R Z7591 u28 28),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1101 u30 30),(R (R (R Z5096 u84 84) u91 91) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5661 u36 36) u102 102),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u57 Z3021 57),Z6717,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4315 u91 91),Z7820,(R u65 Z418 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5216 u91 91) u114 114),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2342 u125 125),(R (R Z5771 u56 56) u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3327,Z6887,Z3327,Z3327⟩⟩,⟨⟨(R u16 Z667 16),Z4635,(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1654,(R (R (R Z5352 u36 36) u90 90) u102 102),Z1654,Z1654⟩,⟨(R Z2556 u114 114),Z6010,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3521,Z7062,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3752,Z7364,(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z5022 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1919 u102 102),(R (R (R Z5500 u56 56) u91 91) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 Z2790 62),Z6466,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z267,Z4096,Z7625,Z267⟩,⟨Z1123,(R (R (R Z5127 u36 36) u84 84) u102 102),Z1123,Z1123⟩,⟨(R Z2131 u107 107),(R Z5689 u36 36),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3120 u108 108),Z6753,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z464 u12 12),Z4371,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5258 u102 102),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2377 126),(R (R Z5803 u107 107) u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,Z6912,Z3380,Z3380⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4698 u56 56) u120 120),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u65 Z1698 65),(R (R Z5373 u90 90) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z6078,Z2632,Z2632⟩,⟨Z3563,(R Z7131 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,Z7506,(R u1 Z37 1)⟩,⟨(R Z996 u28 28),(R (R Z5058 u84 84) u91 91),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1981 7),(R (R Z5553 u107 107) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2874 u120 120),(R Z6542 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4155 u84 84) u107 107),Z7706,(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R (R Z5151 u84 84) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2188 u108 108),(R (R Z5717 u102 102) u107 107),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3206 126),Z6807,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4516 u102 102),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1497 u125 125),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2430 127),(R Z5839 u114 114),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3430,Z6951,Z3430,Z3430⟩⟩,⟨⟨(R Z754 u80 80),(R Z4914 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5401 u90 90),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2656,Z6190,Z2656,Z2656⟩,⟨Z3608,Z7182,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,Z7552,(R u65 Z69 65)⟩,⟨Z1072,(R (R (R Z5076 u36 36) u84 84) u90 90),Z1072,Z1072⟩,⟨(R u71 Z2018 71),(R Z5618 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),Z6626,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4244 u56 56) u120 120),(R Z7754 u28 28),(R u71 Z332 71)⟩,⟨(R (R Z1206 u8 8) u56 56),(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),(R (R Z5741 u102 102) u114 114),(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z6846 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z631,Z4563,Z631,Z631⟩,⟨Z1581,(R (R (R Z5316 u90 90) u91 91) u102 102),Z1581,Z1581⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z5915 u28 28),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3473,Z7004,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4946 u90 90) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u107 107),(R (R (R Z5445 u36 36) u91 91) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2689 u36 36) u56 56),(R Z6362 u28 28),(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩,⟨Z3642,Z7242,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3715,Z7327,(R u1 Z7 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5006 u102 102) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1870 u108 108),(R (R Z5476 u91 91) u107 107),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2758,Z6425,Z2758,Z2758⟩⟩,⟨⟨(R u76 Z185 76),(R Z4063 u91 91),(R Z7596 u28 28),(R u76 Z185 76)⟩,⟨Z1105,(R (R Z5100 u84 84) u91 91),Z1105,Z1105⟩,⟨(R u57 Z2086 57),(R Z5667 u36 36),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z6725,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4332 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5229 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),(R Z5777 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3341,(R Z6891 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z685,(R (R Z4640 u56 56) u120 120),Z685,Z685⟩,⟨(R Z1658 u80 80),(R (R (R Z5357 u36 36) u90 90) u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2581,Z6026,Z2581,Z2581⟩,⟨Z3527,Z7089,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,Z7385,(R u65 Z25 65)⟩,⟨Z971,Z5032,Z971,Z971⟩,⟨Z1923,(R Z5522 u36 36),Z1923,Z1923⟩,⟨Z2825,Z6486,Z2825,Z2825⟩⟩,⟨⟨(R Z271 u8 8),Z4108,(R Z7650 u28 28),(R Z271 u8 8)⟩,⟨Z1127,(R (R Z5133 u36 36) u84 84),Z1127,Z1127⟩,⟨(R u44 Z2147 44),(R (R (R (R Z5695 u36 36) u56 56) u114 114) u120 120),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6765,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4399 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1464,(R Z5264 u102 102),Z1464,Z1464⟩,⟨(R u126 Z2390 126),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,Z6921,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4712 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2640,Z6118,Z2640,Z2640⟩,⟨Z3569,Z7152,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3806,Z7514,(R u1 Z41 1)⟩,⟨Z1044,(R (R Z5062 u84 84) u102 102),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R Z5566 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),(R Z6550 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4177 u56 56) u84 84) u120 120),Z7720,(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R (R Z5158 u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2198 44),(R (R Z5723 u102 102) u107 107),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6813,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R Z4527 u102 102),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨(R u126 Z1535 126),(R Z5292 u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2441 127),Z5845,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3446,(R Z6961 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u16 (R (R Z780 u8 8) u12 12) 16),(R Z4919 u84 84),(R u16 (R (R Z780 u8 8) u12 12) 16),(R u16 (R (R Z780 u8 8) u12 12) 16)⟩,⟨(R (R Z1764 u102 102) u114 114),(R (R (R Z5412 u56 56) u90 90) u120 120),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2660,Z6214,Z2660,Z2660⟩,⟨Z3613,Z7204,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,Z7567,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R Z5081 u84 84) u90 90),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z5636,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6646,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4271 u90 90) u102 102),(R Z7761 u28 28),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2313,(R Z5754 u107 107),Z2313,Z2313⟩,⟨(R u126 Z3302 126),Z6858,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z641,Z4570,Z641,Z641⟩,⟨(R u127 Z1589 127),(R (R Z5322 u90 90) u91 91),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2506 u80 80) u108 108),Z5962,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3491,Z7024,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4955 u91 91) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),(R (R (R (R Z5451 u36 36) u56 56) u91 91) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6371,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3649,(R Z7255 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,Z7335,(R u1 Z12 1)⟩,⟨Z926,(R Z5012 u107 107),Z926,Z926⟩,⟨Z1879,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1879,Z1879⟩,⟨(R Z2769 u125 125),Z6438,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4079 u102 102),Z7607,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R (R Z5109 u84 84) u114 114),Z1109,Z1109⟩,⟨(R u57 Z2095 57),(R (R Z5673 u36 36) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,Z6737,Z3071,Z3071⟩⟩,⟨⟨Z436,(R Z4340 u91 91),Z436,Z436⟩,⟨Z1355,(R (R Z5244 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u62 Z2356 62),(R (R Z5790 u107 107) u114 114),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3355,Z6895,Z3355,Z3355⟩⟩,⟨⟨Z696,Z4660,Z696,Z696⟩,⟨(R u1 Z1668 1),(R (R Z5363 u90 90) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2586,Z6046,Z2586,Z2586⟩,⟨Z3533,Z7101,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R Z7491 u28 28),(R u65 Z29 65)⟩,⟨Z977,(R (R Z5039 u56 56) u120 120),Z977,Z977⟩,⟨Z1935,(R Z5530 u36 36),Z1935,Z1935⟩,⟨(R Z2851 u63 63),Z6498,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4127 u84 84) u90 90),Z7667,(R Z295 u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5141 u84 84) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2167,(R Z5703 u36 36),Z2167,Z2167⟩,⟨(R u62 Z3191 62),Z6795,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z493,Z4439,Z493,Z493⟩,⟨Z1475,Z5272,Z1475,Z1475⟩,⟨Z2403,Z5819,Z2403,Z2403⟩,⟨Z3413,Z6925,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R Z4904 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,(R (R Z5386 u90 90) u107 107),Z1729,Z1729⟩,⟨Z2645,Z6138,Z2645,Z2645⟩,⟨Z3575,Z7161,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,Z7519,(R u1 Z45 1)⟩,⟨Z1051,(R (R Z5067 u84 84) u114 114),Z1051,Z1051⟩,⟨(R u7 Z1996 7),(R (R Z5578 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2944 57),Z6570,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4191 u90 90),Z7725,(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R (R Z5166 u84 84) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2243 44),(R (R (R Z5729 u56 56) u102 102) u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3254 127),Z6823,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z599,(R Z4540 u102 102),Z599,Z599⟩,⟨(R u126 Z1546 126),(R (R (R Z5300 u56 56) u114 114) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u44 Z2459 44),(R (R (R Z5857 u56 56) u114 114) u120 120),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3452,Z6976,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z814 1),Z4929,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u36 36),(R (R Z5425 u91 91) u114 114),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2664,Z6269,Z2664,Z2664⟩,⟨Z3619,Z7213,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R Z7578 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R Z5086 u84 84) u90 90),Z1082,Z1082⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R Z5647 u56 56) u120 120),(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6667,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4279 u90 90) u107 107),Z7774,(R Z386 u80 80)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5197 u90 90) u102 102),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2320,(R Z5759 u107 107),Z2320,Z2320⟩,⟨Z3318,Z6871,Z3318,Z3318⟩⟩,⟨⟨Z649,(R (R Z4579 u56 56) u120 120),Z649,Z649⟩,⟨Z1606,(R Z5332 u90 90),Z1606,Z1606⟩,⟨(R u57 Z2515 57),Z5986,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3503,Z7047,Z3503,Z3503⟩⟩,⟨⟨Z864,(R Z4959 u91 91),Z864,Z864⟩,⟨Z1850,(R (R (R Z5458 u91 91) u102 102) u114 114),Z1850,Z1850⟩,⟨Z2719,Z6379,Z2719,Z2719⟩,⟨Z3670,Z7278,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,Z7340,(R u1 Z16 1)⟩,⟨Z942,Z5017,Z942,Z942⟩,⟨Z1908,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1908,Z1908⟩,⟨(R u62 Z2777 62),Z6450,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4087 u107 107),Z7620,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1115,(R Z5117 u84 84),Z1115,Z1115⟩,⟨(R u121 Z2117 121),(R (R Z5678 u36 36) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3106,Z6748,Z3106,Z3106⟩⟩,⟨⟨Z459,(R (R Z4348 u91 91) u114 114),Z459,Z459⟩,⟨(R Z1363 u28 28),(R Z5251 u36 36),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2364 62),(R (R Z5796 u107 107) u114 114),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3373,Z6900,Z3373,Z3373⟩⟩,⟨⟨(R Z702 u80 80),(R Z4679 u114 114),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1689 65),(R (R (R Z5367 u90 90) u102 102) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,Z6058,Z2620,Z2620⟩,⟨Z3547,Z7113,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,Z7495,(R u65 Z33 65)⟩,⟨Z986,(R Z5045 u114 114),Z986,Z986⟩,⟨Z1948,Z5543,Z1948,Z1948⟩,⟨(R u127 Z2865 127),Z6514,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4147 u84 84) u102 102),Z7677,(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R (R Z5146 u84 84) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2183 u108 108),(R (R Z5711 u102 102) u114 114),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3202 126),Z6800,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4469 u36 36) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1487,(R Z5277 u107 107),Z1487,Z1487⟩,⟨(R Z2425 u63 63),(R (R Z5829 u56 56) u120 120),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3424,Z6931,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4909 u36 36) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1736 u36 36),(R (R Z5391 u90 90) u114 114),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2649,Z6166,Z2649,Z2649⟩,⟨Z3593,Z7172,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,Z7533,(R u65 Z65 65)⟩,⟨Z1058,(R Z5071 u84 84),Z1058,Z1058⟩,⟨(R u71 Z2010 71),Z5610,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2948 57),Z6594,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4215,(R Z7743 u28 28),(R u71 Z328 71)⟩,⟨Z1187,(R Z5174 u84 84),Z1187,Z1187⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R (R Z5735 u56 56) u102 102) u120 120),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z6833,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z623,(R Z4553 u107 107),Z623,Z623⟩,⟨Z1574,Z5308,Z1574,Z1574⟩,⟨(R u44 (R u16 Z2472 16) 44),(R (R Z5866 u56 56) u120 120),(R u44 (R u16 Z2472 16) 44),(R u44 (R u16 Z2472 16) 44)⟩,⟨Z3469,(R Z6995 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z830 1),Z4935,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1791,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1791,Z1791⟩,⟨Z2670,Z6351,Z2670,Z2670⟩,⟨Z3633,Z7222,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z7586,Z141⟩,⟨Z1092,(R (R (R Z5091 u84 84) u91 91) u102 102),Z1092,Z1092⟩,⟨Z2074,(R (R Z5655 u36 36) u102 102),Z2074,Z2074⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6702,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4291 u90 90) u114 114),Z7801,(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),(R Z5201 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2332,(R (R Z5765 u56 56) u120 120),Z2332,Z2332⟩,⟨Z3323,Z6876,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z653 16),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1637,(R Z5342 u90 90),Z1637,Z1637⟩,⟨(R u121 Z2544 121),Z6002,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3512,Z7056,Z3512,Z3512⟩⟩,⟨⟨Z879,(R Z4968 u102 102),Z879,Z879⟩,⟨Z1857,(R Z5466 u91 91),Z1857,Z1857⟩,⟨Z2740,Z6395,Z2740,Z2740⟩,⟨Z3684,Z7308,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3694,Z7320,(R u1 Z4 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4992 u36 36),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1867,(R (R Z5473 u91 91) u107 107),Z1867,Z1867⟩,⟨Z2751,Z6418,Z2751,Z2751⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),(R Z4052 u84 84),(R Z7592 u28 28),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨(R Z1102 u30 30),(R (R Z5097 u84 84) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2081 u120 120),(R (R Z5663 u36 36) u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3022 57),Z6719,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4327 u91 91) u102 102),Z7821,(R u65 Z421 65)⟩,⟨Z1296,(R Z5217 u91 91),Z1296,Z1296⟩,⟨(R Z2344 u125 125),(R Z5774 u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3328,Z6888,Z3328,Z3328⟩⟩,⟨⟨(R Z677 u30 30),Z4636,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1655 u80 80),(R (R Z5353 u36 36) u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2567,Z6011,Z2567,Z2567⟩,⟨Z3522,Z7063,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3754,Z7375,(R u65 Z21 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5023 u107 107) u114 114),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1920 u102 102),(R (R (R Z5503 u56 56) u91 91) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u62 Z2792 62),Z6469,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4099 u114 114),Z7626,(R Z268 u8 8)⟩,⟨Z1124,(R (R Z5128 u36 36) u84 84),Z1124,Z1124⟩,⟨Z2136,(R (R (R Z5690 u36 36) u56 56) u120 120),Z2136,Z2136⟩,⟨(R Z3121 u108 108),Z6757,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4379 u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1447,(R (R Z5259 u102 102) u107 107),Z1447,Z1447⟩,⟨(R u126 Z2380 126),(R (R (R (R Z5804 u56 56) u107 107) u114 114) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,Z6918,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4699 u56 56) u120 120),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u65 Z1700 65),(R Z5374 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2633,Z6079,Z2633,Z2633⟩,⟨Z3564,Z7139,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3801,Z7509,(R u1 Z38 1)⟩,⟨Z1023,(R Z5059 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z5559,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2935 57),(R Z6545 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4160 u84 84),Z7712,(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z5153 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2193 44),(R (R (R Z5719 u102 102) u107 107) u114 114),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u126 Z3207 126),(R Z6808 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4520 u102 102) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1498 u125 125),(R Z5283 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2431,(R (R (R Z5840 u56 56) u114 114) u120 120),Z2431,Z2431⟩,⟨Z3441,Z6953,Z3441,Z3441⟩⟩,⟨⟨(R u16 Z761 16),(R (R Z4915 u84 84) u114 114),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R Z1760 u102 102),(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2657,(R Z6194 u28 28),Z2657,Z2657⟩,⟨Z3609,Z7187,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,Z7554,(R u65 Z70 65)⟩,⟨Z1073,(R (R (R Z5077 u84 84) u90 90) u102 102),Z1073,Z1073⟩,⟨(R u71 Z2019 71),(R (R Z5619 u107 107) u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6630,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4255 u90 90) u91 91),(R Z7756 u28 28),(R u71 Z333 71)⟩,⟨(R (R Z1207 u8 8) u56 56),(R (R Z5181 u84 84) u114 114),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨Z2295,(R (R (R Z5744 u56 56) u102 102) u120 120),Z2295,Z2295⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6850,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z632,Z4564,Z632,Z632⟩,⟨Z1582,(R (R Z5317 u90 90) u91 91),Z1582,Z1582⟩,⟨(R (R Z2503 u80 80) u108 108),Z5947,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3475,Z7010,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z847 65),(R Z4947 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,(R (R Z5447 u36 36) u91 91),Z1814,Z1814⟩,⟨(R (R Z2691 u36 36) u56 56),(R Z6363 u28 28),(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,⟨Z3644,Z7243,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3725,Z7332,(R u1 Z9 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5008 u102 102),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1871,(R (R Z5477 u91 91) u107 107),Z1871,Z1871⟩,⟨Z2761,Z6426,Z2761,Z2761⟩⟩,⟨⟨(R Z190 u84 84),(R Z4064 u91 91),Z7599,(R Z190 u84 84)⟩,⟨Z1106,(R Z5102 u84 84),Z1106,Z1106⟩,⟨(R u57 Z2089 57),(R Z5668 u36 36),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6726,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4335 u91 91) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1312 u28 28),Z5231,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2348,(R (R Z5780 u56 56) u120 120),Z2348,Z2348⟩,⟨Z3351,Z6892,Z3351,Z3351⟩⟩,⟨⟨Z686,(R Z4651 u114 114),Z686,Z686⟩,⟨Z1659,(R (R Z5359 u36 36) u90 90),Z1659,Z1659⟩,⟨Z2582,Z6029,Z2582,Z2582⟩,⟨Z3528,Z7090,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,Z7386,(R u65 Z26 65)⟩,⟨Z973,(R (R Z5033 u56 56) u120 120),Z973,Z973⟩,⟨Z1925,(R (R Z5523 u36 36) u107 107),Z1925,Z1925⟩,⟨(R (R Z2847 u56 56) u63 63),Z6487,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨Z287,(R (R Z4110 u56 56) u120 120),Z7654,Z287⟩,⟨Z1128,(R (R (R (R Z5135 u36 36) u56 56) u84 84) u120 120),Z1128,Z1128⟩,⟨(R u44 Z2149 44),(R (R Z5696 u36 36) u114 114),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6772,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4411 u56 56) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1469 u30 30),(R (R (R Z5265 u56 56) u102 102) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2393 126),(R Z5812 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3388,(R Z6922 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4722 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R Z5380 u90 90),Z1706,Z1706⟩,⟨Z2642,Z6122,Z2642,Z2642⟩,⟨Z3570,Z7153,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,Z7515,(R u1 Z42 1)⟩,⟨Z1046,(R Z5063 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R (R Z5569 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R Z6562 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7721,(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,(R Z5725 u102 102),Z2200,Z2200⟩,⟨(R u127 Z3245 127),Z6816,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),(R Z4528 u102 102),(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨(R u126 Z1536 126),Z5294,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2443 127),(R (R Z5847 u56 56) u120 120),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3447,Z6965,Z3447,Z3447⟩⟩,⟨⟨(R u16 (R Z782 u8 8) 16),(R Z4921 u90 90),(R u16 (R Z782 u8 8) 16),(R u16 (R Z782 u8 8) 16)⟩,⟨Z1765,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1765,Z1765⟩,⟨Z2661,Z6226,Z2661,Z2661⟩,⟨Z3614,Z7207,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R Z7568 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R (R Z5082 u84 84) u90 90) u114 114),Z1077,Z1077⟩,⟨Z2030,(R (R (R Z5640 u56 56) u114 114) u120 120),Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6647,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4274 u90 90),(R Z7766 u28 28),(R u71 Z366 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5193 u90 90) u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2316,(R (R Z5755 u107 107) u114 114),Z2316,Z2316⟩,⟨(R u126 Z3303 126),Z6863,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z644,Z4575,Z644,Z644⟩,⟨(R u127 Z1594 127),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2507,Z5966,Z2507,Z2507⟩,⟨Z3498,Z7025,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z854 65),(R Z4956 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1845,(R (R Z5454 u91 91) u102 102),Z1845,Z1845⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6374,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3651,Z7259,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,Z7336,(R u1 Z13 1)⟩,⟨Z935,Z5013,Z935,Z935⟩,⟨Z1893,(R Z5486 u91 91),Z1893,Z1893⟩,⟨(R Z2770 u125 125),Z6442,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4080 u102 102),Z7612,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R Z5111 u84 84),Z1112,Z1112⟩,⟨(R u57 Z2097 57),(R (R (R Z5674 u36 36) u107 107) u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u44 Z3079 44),Z6742,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z440,(R Z4343 u91 91),Z440,Z440⟩,⟨Z1358,(R (R Z5247 u36 36) u102 102),Z1358,Z1358⟩,⟨(R u62 Z2358 62),(R Z5792 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3357,Z6896,Z3357,Z3357⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4662 u56 56) u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u1 Z1672 1),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6047,Z2613,Z2613⟩,⟨Z3534,Z7102,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,Z7492,(R u65 Z30 65)⟩,⟨Z980,(R Z5042 u114 114),Z980,Z980⟩,⟨Z1937,(R Z5534 u102 102),Z1937,Z1937⟩,⟨(R u127 Z2862 127),Z6502,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4139 u84 84),Z7673,(R Z296 u102 102)⟩,⟨(R u7 Z1137 7),(R (R (R Z5142 u84 84) u102 102) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2169,(R (R (R Z5705 u36 36) u56 56) u120 120),Z2169,Z2169⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6796 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z512,Z4443,Z512,Z512⟩,⟨Z1481,Z5273,Z1481,Z1481⟩,⟨Z2412,(R (R Z5820 u56 56) u120 120),Z2412,Z2412⟩,⟨Z3415,Z6926,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4905 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1732,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1732,Z1732⟩,⟨Z2646,Z6142,Z2646,Z2646⟩,⟨Z3579,Z7162,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,Z7520,(R u65 Z62 65)⟩,⟨Z1053,(R Z5068 u84 84),Z1053,Z1053⟩,⟨(R u7 Z1997 7),(R (R Z5584 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z6574,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4195 u91 91),Z7726,(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z5168 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2245 44),(R Z5730 u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3255 127),Z6824,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z609,(R (R (R Z4542 u56 56) u102 102) u120 120),Z609,Z609⟩,⟨Z1553,(R Z5301 u114 114),Z1553,Z1553⟩,⟨(R u44 (R u16 Z2461 16) 44),(R Z5858 u114 114),(R u44 (R u16 Z2461 16) 44),(R u44 (R u16 Z2461 16) 44)⟩,⟨Z3454,Z6981,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z817 1),(R Z4931 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u36 36),(R (R (R Z5428 u56 56) u91 91) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2665,Z6271,Z2665,Z2665⟩,⟨Z3620,Z7216,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,Z7581,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1083,(R (R Z5088 u84 84) u91 91),Z1083,Z1083⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R Z5650 u56 56) u120 120),(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6670,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z387,(R Z4283 u90 90),Z7776,Z387⟩,⟨Z1235,(R Z5198 u90 90),Z1235,Z1235⟩,⟨Z2323,Z5761,Z2323,Z2323⟩,⟨Z3319,Z6872,Z3319,Z3319⟩⟩,⟨⟨Z650,Z4582,Z650,Z650⟩,⟨(R u16 Z1614 16),(R Z5336 u90 90),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u57 Z2518 57),(R Z5990 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z7048,Z3505,Z3505⟩⟩,⟨⟨Z873,(R (R Z4960 u91 91) u114 114),Z873,Z873⟩,⟨Z1851,(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),Z1851,Z1851⟩,⟨Z2729,Z6382,Z2729,Z2729⟩,⟨Z3672,Z7280,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,Z7342,(R u1 Z17 1)⟩,⟨Z943,(R (R Z5018 u56 56) u120 120),Z943,Z943⟩,⟨Z1909,(R Z5492 u91 91),Z1909,Z1909⟩,⟨(R u62 Z2780 62),(R Z6454 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4091,Z7621,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R (R Z5121 u84 84) u114 114),Z1118,Z1118⟩,⟨(R u121 Z2119 121),(R (R Z5681 u36 36) u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3115,Z6750,Z3115,Z3115⟩⟩,⟨⟨Z460,(R (R (R Z4358 u56 56) u91 91) u120 120),Z460,Z460⟩,⟨(R Z1364 u28 28),(R (R Z5252 u36 36) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2365 62),(R Z5797 u107 107),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3375,Z6901,Z3375,Z3375⟩⟩,⟨⟨Z703,(R (R (R Z4682 u56 56) u114 114) u120 120),Z703,Z703⟩,⟨(R u65 Z1692 65),(R (R Z5368 u90 90) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6070,Z2623,Z2623⟩,⟨Z3548,Z7122,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,Z7496,(R u65 Z34 65)⟩,⟨Z989,(R (R Z5048 u56 56) u120 120),Z989,Z989⟩,⟨Z1949,Z5544,Z1949,Z1949⟩,⟨(R u127 Z2866 127),Z6526,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4148 u84 84) u102 102),(R Z7691 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R (R Z5148 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2185 u108 108),(R Z5713 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3203 126),Z6801,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z519,(R Z4473 u36 36),Z519,Z519⟩,⟨Z1490,(R Z5278 u107 107),Z1490,Z1490⟩,⟨(R Z2426 u63 63),(R (R Z5832 u56 56) u120 120),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3425,Z6947,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4910 u84 84) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1738 u36 36),(R (R (R Z5394 u56 56) u90 90) u120 120),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2651,Z6178,Z2651,Z2651⟩,⟨Z3595,Z7175,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,Z7537,(R u65 Z66 65)⟩,⟨Z1062,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1062,Z1062⟩,⟨(R u71 Z2012 71),(R Z5611 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),Z6595,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4223,(R Z7748 u28 28),(R u71 Z329 71)⟩,⟨Z1193,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1193,Z1193⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R Z5736 u102 102),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6834,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z625,(R Z4555 u107 107),Z625,Z625⟩,⟨(R Z1577 u63 63),(R (R Z5310 u56 56) u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2482,(R (R Z5869 u56 56) u120 120),Z2482,Z2482⟩,⟨Z3470,(R Z6996 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z833,(R (R Z4941 u90 90) u102 102),Z833,Z833⟩,⟨Z1792,(R Z5441 u91 91),Z1792,Z1792⟩,⟨Z2675,Z6354,Z2675,Z2675⟩,⟨Z3635,Z7225,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3877,(R Z7588 u28 28),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1097 u30 30),(R (R Z5092 u84 84) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R (R Z5657 u36 36) u102 102) u114 114),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6710,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4302 u56 56) u90 90) u120 120),Z7806,(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,Z5766,Z2334,Z2334⟩,⟨Z3324,Z6877,Z3324,Z3324⟩⟩,⟨⟨(R u16 Z654 16),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1639,(R (R Z5346 u90 90) u114 114),Z1639,Z1639⟩,⟨(R u121 Z2548 121),Z6005,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3515,Z7059,Z3515,Z3515⟩⟩,⟨⟨Z882,Z4971,Z882,Z882⟩,⟨Z1860,(R (R Z5467 u91 91) u114 114),Z1860,Z1860⟩,⟨Z2741,Z6398,Z2741,Z2741⟩,⟨Z3689,Z7309,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R Z7322 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R (R Z4999 u36 36) u56 56) u120 120),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1868 u108 108),(R (R Z5474 u91 91) u107 107),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2755,Z6419,Z2755,Z2755⟩⟩,⟨⟨(R u76 Z178 76),(R Z4059 u90 90),(R Z7594 u28 28),(R u76 Z178 76)⟩,⟨Z1103,(R (R Z5098 u84 84) u91 91),Z1103,Z1103⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5664 u36 36),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u57 Z3032 57),Z6723,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4330 u91 91),Z7834,(R u65 Z422 65)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R (R Z5219 u56 56) u91 91) u120 120),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R Z2345 u125 125),(R Z5775 u114 114),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3333,Z6889,Z3333,Z3333⟩⟩,⟨⟨Z683,(R (R Z4638 u56 56) u120 120),Z683,Z683⟩,⟨(R Z1656 u80 80),(R (R (R Z5354 u36 36) u90 90) u107 107),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2570,Z6018,Z2570,Z2570⟩,⟨Z3524,Z7082,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3756,Z7377,(R u65 Z22 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5026 u56 56) u107 107) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1921 u102 102),(R Z5504 u91 91),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u126 Z2807 126),Z6471,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4100 u114 114),Z7637,(R Z269 u8 8)⟩,⟨Z1125,(R (R (R Z5129 u36 36) u84 84) u107 107),Z1125,Z1125⟩,⟨(R u44 Z2138 44),(R (R Z5693 u36 36) u114 114),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3123 u108 108),Z6758,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z473,Z4383,Z473,Z473⟩,⟨Z1459,(R Z5260 u102 102),Z1459,Z1459⟩,⟨(R u126 Z2384 126),(R (R Z5805 u107 107) u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,Z6919,Z3384,Z3384⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z4700 u56 56) u120 120),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u65 Z1701 65),(R Z5375 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2635,Z6094,Z2635,Z2635⟩,⟨Z3566,Z7146,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3803,(R Z7512 u28 28),(R u1 Z39 1)⟩,⟨Z1025,(R Z5060 u84 84),Z1025,Z1025⟩,⟨(R u7 Z1986 7),(R Z5560 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2936 57),(R Z6546 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4163 u84 84),Z7715,(R (R u7 Z317 7) u8 8)⟩,⟨(R u71 Z1161 71),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2194 44),(R (R Z5721 u102 102) u107 107),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3208 126),Z6811,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4523 u102 102),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1499 u125 125),Z5288,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2435 127),(R Z5841 u114 114),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3443,Z6957,Z3443,Z3443⟩⟩,⟨⟨(R u16 Z774 16),(R Z4917 u84 84),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5406 u90 90) u114 114),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2658,Z6198,Z2658,Z2658⟩,⟨Z3610,Z7202,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,Z7559,(R u65 Z71 65)⟩,⟨Z1074,(R (R Z5078 u84 84) u90 90),Z1074,Z1074⟩,⟨(R u71 Z2021 71),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z6634,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4259 u90 90),(R Z7757 u28 28),(R u71 Z361 71)⟩,⟨Z1210,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1210,Z1210⟩,⟨Z2304,(R (R (R Z5747 u56 56) u102 102) u120 120),Z2304,Z2304⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6851,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z635,(R Z4566 u114 114),Z635,Z635⟩,⟨(R u127 Z1583 127),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2504 u80 80),Z5954,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3477,Z7016,Z3477,Z3477⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),(R (R (R Z5448 u36 36) u91 91) u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2700,Z6366,Z2700,Z2700⟩,⟨Z3645,Z7245,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3727,(R Z7333 u28 28),(R u1 Z10 1)⟩,⟨Z917,(R (R (R Z5009 u56 56) u102 102) u120 120),Z917,Z917⟩,⟨Z1873,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z1873,Z1873⟩,⟨(R Z2766 u125 125),Z6427,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z194,Z4067,Z7600,Z194⟩,⟨Z1107,(R Z5105 u84 84),Z1107,Z1107⟩,⟨(R u57 Z2091 57),(R (R (R Z5669 u36 36) u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z6734,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4336 u91 91) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5237,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2351 62),(R (R Z5783 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3352,Z6893,Z3352,Z3352⟩⟩,⟨⟨Z687,(R Z4652 u114 114),Z687,Z687⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5360 u36 36) u56 56) u90 90) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2584,Z6030,Z2584,Z2584⟩,⟨Z3530,Z7096,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,Z7489,(R u65 Z27 65)⟩,⟨Z974,(R Z5036 u114 114),Z974,Z974⟩,⟨Z1928,(R Z5525 u36 36),Z1928,Z1928⟩,⟨(R Z2848 u56 56),Z6490,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z290,(R (R Z4111 u56 56) u120 120),Z7661,Z290⟩,⟨Z1129,(R (R Z5138 u84 84) u102 102),Z1129,Z1129⟩,⟨(R u44 Z2151 44),(R (R (R Z5699 u36 36) u56 56) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u62 Z3181 62),Z6773,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z484,(R (R Z4412 u56 56) u120 120),Z484,Z484⟩,⟨(R Z1470 u30 30),Z5269,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2401,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2401,Z2401⟩,⟨Z3390,Z6923,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4723 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R (R Z5383 u90 90) u107 107),Z1712,Z1712⟩,⟨Z2643,Z6126,Z2643,Z2643⟩,⟨Z3572,Z7158,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3820,Z7516,(R u1 Z43 1)⟩,⟨Z1047,(R Z5065 u84 84),Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R Z5573 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2942 57),(R Z6563 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7722,(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2206,(R (R Z5726 u102 102) u114 114),Z2206,Z2206⟩,⟨(R u127 Z3246 127),Z6818,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R (R Z4531 u102 102) u114 114),(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨(R u126 Z1541 126),(R (R Z5295 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2449 u107 107),(R (R Z5850 u56 56) u120 120),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3449,Z6966,Z3449,Z3449⟩⟩,⟨⟨(R u16 (R (R Z783 u8 8) u12 12) 16),(R Z4926 u102 102),(R u16 (R (R Z783 u8 8) u12 12) 16),(R u16 (R (R Z783 u8 8) u12 12) 16)⟩,⟨Z1776,(R Z5421 u91 91),Z1776,Z1776⟩,⟨Z2662,Z6227,Z2662,Z2662⟩,⟨Z3615,Z7209,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,Z7572,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R Z5083 u84 84) u90 90),Z1079,Z1079⟩,⟨Z2032,(R Z5641 u114 114),Z2032,Z2032⟩,⟨(R u121 Z2963 121),Z6650,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4275 u90 90),(R Z7768 u28 28),(R u71 Z367 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5194 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2318,(R Z5757 u107 107),Z2318,Z2318⟩,⟨(R u126 Z3306 126),Z6864,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z646,Z4576,Z646,Z646⟩,⟨(R u127 Z1595 127),(R (R Z5329 u90 90) u102 102),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2509 57),Z5974,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,Z7026,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4957 u91 91) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1847,(R (R Z5456 u91 91) u102 102),Z1847,Z1847⟩,⟨(R (R Z2717 u84 84) u120 120),Z6377,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3661,Z7266,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,Z7337,(R u1 Z14 1)⟩,⟨Z938,Z5014,Z938,Z938⟩,⟨Z1894,(R (R Z5488 u91 91) u114 114),Z1894,Z1894⟩,⟨(R Z2771 u125 125),Z6443,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4083,Z7613,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1113,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1113,Z1113⟩,⟨(R u57 Z2100 57),(R (R Z5676 u36 36) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6743,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z446,(R Z4344 u91 91),Z446,Z446⟩,⟨Z1359,(R Z5248 u36 36),Z1359,Z1359⟩,⟨(R u62 Z2360 62),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3359,Z6898,Z3359,Z3359⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4663 u56 56) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u1 Z1678 1),(R (R Z5365 u90 90) u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2617,Z6050,Z2617,Z2617⟩,⟨Z3545,Z7105,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,Z7493,(R u65 Z31 65)⟩,⟨Z982,(R Z5043 u114 114),Z982,Z982⟩,⟨Z1942,(R (R Z5536 u102 102) u114 114),Z1942,Z1942⟩,⟨Z2863,Z6506,Z2863,Z2863⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4142 u36 36) u84 84),Z7675,(R Z297 u102 102)⟩,⟨(R u7 Z1139 7),(R (R Z5144 u84 84) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,(R Z5709 u102 102),Z2171,Z2171⟩,⟨(R u126 Z3200 126),Z6797,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4458 u56 56) u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1484,(R (R Z5274 u56 56) u120 120),Z1484,Z1484⟩,⟨Z2414,(R Z5824 u114 114),Z2414,Z2414⟩,⟨Z3417,Z6927,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4906 u84 84) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1734 u36 36),(R (R Z5388 u90 90) u107 107),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2647,Z6146,Z2647,Z2647⟩,⟨Z3589,Z7164,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R Z7525 u28 28),(R u65 Z63 65)⟩,⟨Z1054,(R Z5069 u84 84),Z1054,Z1054⟩,⟨Z1998,(R (R (R Z5605 u56 56) u102 102) u120 120),Z1998,Z1998⟩,⟨(R u57 Z2946 57),Z6577,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4211 u102 102),(R Z7735 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2248 44),(R (R Z5732 u102 102) u114 114),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3256 127),(R Z6829 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z620,(R (R (R Z4543 u56 56) u102 102) u120 120),Z620,Z620⟩,⟨Z1554,(R (R Z5304 u56 56) u120 120),Z1554,Z1554⟩,⟨(R u16 Z2463 16),(R (R (R Z5860 u56 56) u114 114) u120 120),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3456,Z6986,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z821 1),Z4933,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1789 u36 36),(R (R Z5432 u91 91) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2666,Z6286,Z2666,Z2666⟩,⟨Z3627,(R Z7217 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,Z7582,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1086,(R (R Z5089 u84 84) u91 91),Z1086,Z1086⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R Z5653 u36 36) u102 102),(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6682,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4284 u90 90),Z7782,(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R (R Z5199 u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2325,(R Z5762 u114 114),Z2325,Z2325⟩,⟨Z3321,Z6873,Z3321,Z3321⟩⟩,⟨⟨Z651,(R Z4592 u107 107),Z651,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5337 u56 56) u90 90) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z5994,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3506,Z7054,Z3506,Z3506⟩⟩,⟨⟨Z875,(R (R (R Z4963 u56 56) u91 91) u120 120),Z875,Z875⟩,⟨Z1854,(R (R Z5462 u91 91) u102 102),Z1854,Z1854⟩,⟨Z2735,Z6390,Z2735,Z2735⟩,⟨Z3675,Z7281,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z7347,(R u1 Z18 1)⟩,⟨Z956,Z5019,Z956,Z956⟩,⟨Z1911,(R (R Z5494 u91 91) u114 114),Z1911,Z1911⟩,⟨(R u62 Z2781 62),Z6458,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4092,Z7622,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1119,Z1119⟩,⟨(R u121 Z2126 121),(R Z5683 u36 36),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3118 u108 108),Z6751,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4359 u56 56) u91 91) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1365 u28 28),(R Z5254 u36 36),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2367 62),(R Z5798 u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3376,Z6909,Z3376,Z3376⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z4683 u56 56) u114 114) u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,Z6074,Z2629,Z2629⟩,⟨Z3550,Z7123,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3795,Z7499,Z35⟩,⟨(R Z992 u28 28),(R (R Z5051 u56 56) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1950,(R Z5545 u114 114),Z1950,Z1950⟩,⟨(R u127 Z2868 127),Z6530,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4150 u84 84),(R Z7695 u28 28),(R u7 Z310 7)⟩,⟨(R u7 Z1146 7),(R Z5149 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2186 u108 108),(R (R (R Z5714 u56 56) u102 102) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3204 126),Z6804,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R (R Z4502 u36 36) u56 56) u120 120),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1495 u125 125),(R (R Z5279 u107 107) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2427 u63 63),Z5833,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3427,Z6948,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),(R Z4911 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,(R (R Z5397 u90 90) u114 114),Z1740,Z1740⟩,⟨Z2652,Z6182,Z2652,Z2652⟩,⟨Z3596,(R Z7178 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,Z7539,(R u65 Z67 65)⟩,⟨Z1067,(R (R Z5074 u84 84) u90 90),Z1067,Z1067⟩,⟨(R u71 Z2013 71),(R (R Z5614 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2951 121),Z6610,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4227,(R Z7752 u28 28),(R u71 Z330 71)⟩,⟨(R Z1203 u8 8),(R Z5176 u84 84),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R (R Z5739 u102 102) u114 114),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z6837,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z628,(R Z4556 u107 107),Z628,Z628⟩,⟨(R Z1578 u63 63),(R (R Z5313 u90 90) u91 91),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2488,Z5875,Z2488,Z2488⟩,⟨Z3471,(R Z6999 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z840 65),(R Z4942 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R (R (R Z5443 u36 36) u91 91) u102 102),Z1794,Z1794⟩,⟨Z2681,Z6358,Z2681,Z2681⟩,⟨Z3637,Z7232,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3878,(R Z7589 u28 28),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R Z1098 u30 30),(R (R (R Z5093 u84 84) u91 91) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2078 u102 102),(R (R Z5659 u36 36) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3018,Z6711,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4303 u56 56) u90 90) u120 120),Z7815,(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),(R Z5206 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,(R Z5768 u114 114),Z2336,Z2336⟩,⟨Z3325,Z6884,Z3325,Z3325⟩⟩,⟨⟨Z657,Z4623,Z657,Z657⟩,⟨Z1643,(R Z5347 u90 90),Z1643,Z1643⟩,⟨(R u121 Z2550 121),Z6006,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3517,Z7060,Z3517,Z3517⟩⟩,⟨⟨Z885,(R Z4979 u36 36),Z885,Z885⟩,⟨Z1863,(R Z5468 u91 91),Z1863,Z1863⟩,⟨Z2744,Z6402,Z2744,Z2744⟩,⟨Z3690,Z7312,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,Z7326,(R u1 Z6 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5005 u102 102),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1869 u108 108),(R (R (R Z5475 u91 91) u107 107) u114 114),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2757,Z6422,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z182 76),(R Z4060 u90 90),(R Z7595 u28 28),(R u76 Z182 76)⟩,⟨Z1104,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z1104,Z1104⟩,⟨Z2083,(R (R Z5666 u36 36) u114 114),Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6724,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4331 u91 91),Z7836,(R u65 Z424 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5220 u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2346 u125 125),(R (R (R Z5776 u56 56) u114 114) u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3339,Z6890,Z3339,Z3339⟩⟩,⟨⟨Z684,(R (R Z4639 u56 56) u120 120),Z684,Z684⟩,⟨(R Z1657 u80 80),(R (R Z5356 u36 36) u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2576,Z6022,Z2576,Z2576⟩,⟨Z3525,Z7084,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3757,Z7383,(R u65 Z23 65)⟩,⟨(R Z969 u91 91),(R Z5030 u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1922 u102 102),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2821 u102 102) u114 114) u120 120),Z6482,(R (R (R Z2821 u102 102) u114 114) u120 120),(R (R (R Z2821 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4107,(R Z7646 u28 28),(R Z270 u8 8)⟩,⟨Z1126,(R (R (R Z5132 u36 36) u84 84) u114 114),Z1126,Z1126⟩,⟨Z2145,(R (R Z5694 u36 36) u114 114),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6759,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z477 76),Z4391,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1461,(R (R Z5262 u102 102) u114 114),Z1461,Z1461⟩,⟨(R u126 Z2386 126),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,Z6920,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4711 u56 56) u120 120),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u65 Z1703 65),(R (R Z5376 u90 90) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2637,Z6095,Z2637,Z2637⟩,⟨Z3568,Z7147,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,Z7513,(R u1 Z40 1)⟩,⟨Z1032,(R (R Z5061 u36 36) u84 84),Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z5562,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),(R Z6547 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4167 u84 84) u114 114),Z7718,(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5155 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2196 44),(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3209 126),Z6812,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4524 u102 102),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u126 Z1530 126),(R (R Z5289 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2437 127),(R (R Z5844 u56 56) u120 120),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3445,Z6959,Z3445,Z3445⟩⟩,⟨⟨(R u16 (R (R Z779 u8 8) u12 12) 16),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u16 (R (R Z779 u8 8) u12 12) 16),(R u16 (R (R Z779 u8 8) u12 12) 16)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2659,Z6202,Z2659,Z2659⟩,⟨Z3611,Z7203,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z87,Z3860,Z7564,Z87⟩,⟨Z1075,(R (R Z5080 u84 84) u90 90),Z1075,Z1075⟩,⟨(R u71 Z2022 71),(R (R Z5635 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6642,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4263 u90 90),(R Z7758 u28 28),(R u71 Z363 71)⟩,⟨Z1222,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1222,Z1222⟩,⟨Z2310,(R (R (R Z5750 u56 56) u102 102) u120 120),Z2310,Z2310⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6857,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z637,(R Z4567 u114 114),Z637,Z637⟩,⟨(R u127 Z1588 127),(R (R (R Z5321 u90 90) u91 91) u114 114),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2505 u80 80) u108 108),Z5958,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3489,Z7022,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),(R Z4950 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1816 u107 107),(R (R Z5450 u36 36) u91 91),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6370,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3647,(R Z7251 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3729,Z7334,(R u1 Z11 1)⟩,⟨Z924,(R Z5010 u102 102),Z924,Z924⟩,⟨Z1874,(R (R Z5479 u91 91) u107 107),Z1874,Z1874⟩,⟨(R Z2767 u125 125),Z6430,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4071,Z7606,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5106 u84 84) u107 107),Z1108,Z1108⟩,⟨(R u57 Z2093 57),(R Z5670 u36 36),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6735,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4339 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,(R Z5241 u114 114),Z1352,Z1352⟩,⟨(R u62 Z2354 62),(R (R Z5786 u56 56) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3353,Z6894,Z3353,Z3353⟩⟩,⟨⟨Z695,Z4659,Z695,Z695⟩,⟨(R u1 Z1666 1),(R (R Z5361 u36 36) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2585,Z6031,Z2585,Z2585⟩,⟨Z3531,(R Z7097 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,Z7490,(R u65 Z28 65)⟩,⟨Z976,Z5038,Z976,Z976⟩,⟨Z1931,(R (R (R Z5529 u36 36) u56 56) u120 120),Z1931,Z1931⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6494 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z294,(R (R Z4112 u56 56) u120 120),Z7665,Z294⟩,⟨(R u7 Z1132 7),(R (R Z5140 u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2161,(R (R (R Z5702 u36 36) u56 56) u120 120),Z2161,Z2161⟩,⟨(R u62 Z3182 62),Z6793,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z491 u90 90),Z4431,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1472 u30 30),(R Z5271 u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2402,(R Z5817 u114 114),Z2402,Z2402⟩,⟨Z3412,Z6924,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4724 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1717,(R (R (R Z5384 u90 90) u107 107) u114 114),Z1717,Z1717⟩,⟨Z2644,(R Z6130 u28 28),Z2644,Z2644⟩,⟨Z3574,Z7160,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,Z7517,(R u1 Z44 1)⟩,⟨Z1049,(R Z5066 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R (R (R Z5574 u56 56) u114 114) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),(R Z6566 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7724,(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5165 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,(R Z5728 u102 102),Z2207,Z2207⟩,⟨(R u127 Z3247 127),Z6820,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R (R Z4532 u102 102) u114 114),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨(R u126 Z1542 126),(R Z5299 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,(R (R (R Z5854 u56 56) u114 114) u120 120),Z2454,Z2454⟩,⟨Z3451,Z6975,Z3451,Z3451⟩⟩,⟨⟨Z811,Z4927,Z811,Z811⟩,⟨Z1777,(R Z5424 u91 91),Z1777,Z1777⟩,⟨Z2663,Z6245,Z2663,Z2663⟩,⟨Z3616,Z7210,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,Z7573,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1080,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1080,Z1080⟩,⟨(R (R Z2052 u8 8) u36 36),(R (R Z5644 u56 56) u120 120),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6666,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4276 u90 90),Z7770,(R u71 Z370 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5195 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2319,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2319,Z2319⟩,⟨Z3317,Z6869,Z3317,Z3317⟩⟩,⟨⟨Z647,(R (R Z4578 u56 56) u120 120),Z647,Z647⟩,⟨(R Z1600 u91 91),(R Z5330 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2512 57),Z5978,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,Z7037,Z3501,Z3501⟩⟩,⟨⟨Z859,(R Z4958 u91 91),Z859,Z859⟩,⟨Z1848,(R (R Z5457 u91 91) u102 102),Z1848,Z1848⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6378,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3663,Z7267,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,Z7338,(R u1 Z15 1)⟩,⟨Z940,(R Z5015 u114 114),Z940,Z940⟩,⟨Z1897,(R Z5489 u91 91),Z1897,Z1897⟩,⟨Z2772,Z6446,Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4084,Z7618,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R (R Z5115 u36 36) u84 84),Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R (R (R (R Z5677 u36 36) u56 56) u107 107) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3104,Z6746,Z3104,Z3104⟩⟩,⟨⟨Z450,(R (R Z4347 u91 91) u114 114),Z450,Z450⟩,⟨Z1361,(R (R Z5249 u36 36) u107 107),Z1361,Z1361⟩,⟨(R u62 Z2362 62),(R Z5794 u107 107),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3372,Z6899,Z3372,Z3372⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4664 u56 56) u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1680,(R (R Z5366 u90 90) u102 102),Z1680,Z1680⟩,⟨Z2619,Z6055,Z2619,Z2619⟩,⟨Z3546,Z7112,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,Z7494,(R u65 Z32 65)⟩,⟨Z983,(R (R (R Z5044 u56 56) u114 114) u120 120),Z983,Z983⟩,⟨Z1945,(R (R (R Z5539 u56 56) u102 102) u120 120),Z1945,Z1945⟩,⟨Z2864,Z6510,Z2864,Z2864⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4144 u36 36) u84 84),Z7676,(R Z298 u102 102)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,(R Z5710 u102 102),Z2180,Z2180⟩,⟨(R u126 Z3201 126),Z6799,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4459 u56 56) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1485,Z5275,Z1485,Z1485⟩,⟨Z2423,(R (R (R Z5825 u56 56) u114 114) u120 120),Z2423,Z2423⟩,⟨Z3422,Z6930,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),(R Z4908 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1735 u36 36),(R Z5390 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2648,Z6162,Z2648,Z2648⟩,⟨Z3591,Z7166,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7529 u28 28),(R u65 Z64 65)⟩,⟨Z1056,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1056,Z1056⟩,⟨(R u71 Z2007 71),(R Z5606 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z6579,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4212 u102 102),(R Z7742 u28 28),(R u71 Z327 71)⟩,⟨Z1182,(R (R Z5172 u84 84) u114 114),Z1182,Z1182⟩,⟨(R u44 Z2254 44),(R Z5734 u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3257 127),Z6832,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z621,(R (R (R Z4544 u56 56) u102 102) u120 120),Z621,Z621⟩,⟨Z1559,(R (R Z5307 u56 56) u120 120),Z1559,Z1559⟩,⟨(R u44 (R u16 Z2467 16) 44),(R (R Z5863 u56 56) u120 120),(R u44 (R u16 Z2467 16) 44),(R u44 (R u16 Z2467 16) 44)⟩,⟨Z3458,(R Z6993 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4934 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u36 36),(R (R Z5437 u91 91) u114 114),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2668,Z6350,Z2668,Z2668⟩,⟨Z3632,Z7221,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,Z7583,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R (R (R Z5090 u36 36) u84 84) u91 91),Z1088,Z1088⟩,⟨Z2061,(R (R (R Z5654 u36 36) u102 102) u107 107),Z2061,Z2061⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6683,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4288 u90 90),Z7785,(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5200 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2328,Z5764,Z2328,Z2328⟩,⟨Z3322,Z6875,Z3322,Z3322⟩⟩,⟨⟨Z652,(R (R Z4600 u107 107) u114 114),Z652,Z652⟩,⟨Z1633,(R (R Z5341 u90 90) u102 102),Z1633,Z1633⟩,⟨(R u57 Z2522 57),Z5998,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3509,Z7055,Z3509,Z3509⟩⟩,⟨⟨Z877,(R Z4964 u91 91),Z877,Z877⟩,⟨Z1856,(R Z5465 u91 91),Z1856,Z1856⟩,⟨Z2738,Z6394,Z2738,Z2738⟩,⟨Z3677,Z7282,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R Z7356 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5021 u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1914,(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),Z1914,Z1914⟩,⟨(R u62 Z2789 62),Z6462,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z247,Z4095,Z7624,Z247⟩,⟨Z1121,(R Z5125 u84 84),Z1121,Z1121⟩,⟨(R u121 Z2128 121),(R (R (R Z5684 u36 36) u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3119,Z6752,Z3119,Z3119⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4360 u56 56) u91 91) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1439 76),(R (R (R Z5255 u36 36) u56 56) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2368 62),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3378,Z6911,Z3378,Z3378⟩⟩,⟨⟨Z705,(R (R (R Z4684 u56 56) u114 114) u120 120),Z705,Z705⟩,⟨(R u65 Z1695 65),(R (R Z5371 u90 90) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2630,Z6077,Z2630,Z2630⟩,⟨Z3551,Z7126,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,Z7503,(R u1 Z36 1)⟩,⟨(R Z994 u28 28),(R (R Z5054 u56 56) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1977,(R (R Z5548 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u127 Z2869 127),(R Z6538 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4151 u84 84),Z7699,(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5150 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,(R Z5715 u102 102),Z2187,Z2187⟩,⟨(R u126 Z3205 126),Z6806,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4515 u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1496 u125 125),(R Z5281 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2429,(R (R Z5835 u56 56) u120 120),Z2429,Z2429⟩,⟨Z3428,Z6950,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z751 71),(R Z4913 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1753,Z1753⟩,⟨Z2655,Z6186,Z2655,Z2655⟩,⟨Z3606,Z7179,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,Z7547,(R u65 Z68 65)⟩,⟨Z1070,(R (R Z5075 u84 84) u90 90),Z1070,Z1070⟩,⟨(R u71 Z2016 71),Z5615,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),Z6622,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4243 u56 56) u120 120),(R Z7753 u28 28),(R u71 Z331 71)⟩,⟨(R (R Z1205 u8 8) u56 56),(R (R Z5179 u84 84) u114 114),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),(R (R (R (R Z5740 u56 56) u102 102) u114 114) u120 120),(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z6842 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z629,Z4559,Z629,Z629⟩,⟨(R Z1579 u63 63),(R (R Z5314 u90 90) u91 91),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2501 u108 108),Z5883,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3472,Z7003,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z843 65),(R Z4945 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R (R Z5444 u36 36) u91 91),Z1797,Z1797⟩,⟨(R (R Z2687 u36 36) u56 56),Z6359,(R (R Z2687 u36 36) u56 56),(R (R Z2687 u36 36) u56 56)⟩,⟨Z3641,Z7241,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3879,(R Z7590 u28 28),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1100 u30 30),(R (R Z5095 u84 84) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R (R (R Z5660 u36 36) u56 56) u102 102) u120 120),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u57 Z3020 57),Z6713,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4304 u56 56) u90 90) u120 120),Z7817,(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z5215 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,Z5770,Z2339,Z2339⟩,⟨Z3326,Z6885,Z3326,Z3326⟩⟩,⟨⟨(R u16 Z663 16),(R Z4627 u114 114),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1653 u80 80),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2551 121),Z6007,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3519,Z7061,Z3519,Z3519⟩⟩,⟨⟨Z887,(R Z4980 u102 102),Z887,Z887⟩,⟨(R Z1865 u108 108),(R (R (R Z5470 u56 56) u91 91) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2748,Z6406,Z2748,Z2748⟩,⟨Z3691,Z7314,Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39013 ok39013)
