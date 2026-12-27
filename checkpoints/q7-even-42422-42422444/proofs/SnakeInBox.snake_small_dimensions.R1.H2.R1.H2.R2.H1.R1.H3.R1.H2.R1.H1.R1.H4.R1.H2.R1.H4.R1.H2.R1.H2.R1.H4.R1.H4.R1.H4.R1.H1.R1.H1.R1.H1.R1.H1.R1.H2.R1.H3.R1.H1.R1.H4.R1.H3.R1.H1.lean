import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s41964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522861) (lf 7674728331454972461094) (lf 57349)) (node (lf 1335331) (lf 1035953267949748324) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 1026922978078392378) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 8560036924712169029644) (lf 15504007363) (lf 15504007363))) (node (node (lf 1138699) (lf 3375457) (lf 7969885257028256448574) (lf 1138699)) (node (lf 12550791339) (lf 119855223881752) (lf 12550791339) (lf 12550791339)) (node (lf 1044953874766004360) (lf 936825696159399948) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16712016101) (lf 7674737328758622568468) (lf 16712016101) (lf 16712016101))) (node (node (lf 3288604689) (lf 9060401176) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 136350985551916) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 6125012661583527231496) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 738675003700281370) (lf 2023603) (lf 2023603))) (node (node (lf 87421711769747) (lf 1032203) (lf 87421711769747) (lf 87421711769747)) (node (lf 855787295844221082) (lf 16643981398) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120410684874907) (lf 7969930263337716285448) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 1071971067906097184) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204357) (lf 3473729) (lf 909828291207708714) (lf 1204357)) (node (lf 1351717) (lf 1008900880973791256) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 9150593972437638709312) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062977070778040516) (lf 999900281742016524) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 81000834017453136398098442) (lf 3285391) (lf 8560289163674697580624) (lf 81000834017453136398098442)) (node (lf 130304007577771) (lf 100066027552796) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388921925) (lf 936845487771353136) (lf 44535388921925) (lf 44535388921925)) (node (lf 893029) (lf 792716001010778134) (lf 893029) (lf 893029))) (node (node (lf 82814444134824463330082835) (lf 819740903416971292) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 8412634126500250615852) (lf 1499191) (lf 1499191)) (node (lf 5839151123) (lf 6125057697579801018376) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 855785094605422618) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236565) (lf 102260353220619) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705591) (lf 16644030584) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909938767) (lf 828743704692031500) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260687) (lf 7453250307880231714852) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 8781541988576371720240) (lf 1409359877)) (node (lf 100617059360931) (lf 100061329932312) (lf 100617059360931) (lf 100617059360931)) (node (lf 12027736550504384708614) (lf 9150621000632472748108) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407277777095) (lf 8191291194421656813580) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 385041) (lf 3424633) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 7084387479601361141788) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 6124949611188743929864) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 7969741119849947774998) (lf 8523735087) (lf 8523735087))) (node (node (lf 85771907383428) (lf 1026915279751708683) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015642742935) (lf 125356540198966) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587207) (lf 7453232278088559411208) (lf 48934106587207) (lf 48934106587207)) (node (lf 136904835801273) (lf 891802890870751264) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 846763051944411276) (lf 1035933476740448320) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864796144299262110) (lf 8412634131997808754742) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843297) (lf 8191029985643268849676) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 1044936279626416164) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 999906881764573252) (lf 13221666949)) (node (lf 7046832137) (lf 105561572507672) (lf 7046832137) (lf 7046832137)) (node (lf 15637995657) (lf 9150593986731289870426) (lf 15637995657) (lf 15637995657)) (node (lf 9076870068535266164902) (lf 792714901499150356) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695883) (lf 3408255) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 8412697168098940895260) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 8559955857719852957704) (lf 6375989323) (lf 6375989323)) (node (lf 1657385143260282928) (lf 999900282413105174) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 18143619768341) (lf 1138774) (lf 18143619768341) (lf 18143619768341)) (node (lf 16644571321) (lf 123158187999296) (lf 16644571321) (lf 16644571321)) (node (lf 1549304248956297240) (lf 855785093397463048) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 69826438225983) (lf 1044931877552914464) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12819095703) (lf 126452897726550) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695665) (lf 864793388808405050) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490641) (lf 909804095509102604) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211559) (lf 7305703377987562766374) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548869) (lf 3359035) (lf 7674755353052736733222) (lf 548869)) (node (lf 6644097059) (lf 126453166358630) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 8043699256020504772672) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 7305676342096147333132) (lf 1876069) (lf 1876069))) (node (node (lf 614411) (lf 3490145) (lf 8191327250706466537534) (lf 614411)) (node (lf 26941055131685) (lf 123153758814232) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175256455500821782538) (lf 936831193717538838) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040960171) (lf 8560226080294565445652) (lf 16040960171) (lf 16040960171))) (node (node (lf 11879456909) (lf 126452897726488) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 819749698637578284) (lf 105564995960976) (lf 105564995960976)) (node (lf 12396644407632502292496) (lf 7674539163777948139528) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 135255098540210) (lf 936833390257373210) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 120407060603027) (lf 918834388870463542) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559227) (lf 126458467762266) (lf 12953559227) (lf 12953559227)) (node (lf 120410617757850) (lf 8560262102494514708488) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227913) (lf 1044957166320730144) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3178821) (lf 855785096081817648) (lf 1204359)) (node (lf 125905692565637) (lf 12885426200) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758931077) (lf 1116998269160849472) (lf 13758931077) (lf 13758931077)) (node (lf 1892455) (lf 8191210129628363997196) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 3408241) (lf 8781695136252470034526) (lf 112711552868493)) (node (lf 130304007577765) (lf 10469687324) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140421) (lf 936857581996605510) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 1044917583901622294) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161191059) (lf 918820090991050763) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 8265123224305089069100) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 7010501413119470108680) (lf 1728659) (lf 1728659)) (node (lf 16577781943) (lf 8781505947684724785178) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 1026922978950807610) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251527134608588390430) (lf 8486340043499488362550) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825364418639) (lf 7453151215494289850380) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178773) (lf 7010555471708161441828) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 8191327243009885143088) (lf 2483134469)) (node (lf 1035927981061849222) (lf 864793387331960856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503777987) (lf 119855223881814) (lf 15503777987) (lf 15503777987)) (node (lf 128108608413863) (lf 675621310113693716) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385035) (lf 3539321) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 864776896133988380) (lf 4228243499) (lf 4228243499)) (node (lf 114912724033677) (lf 7453115184498247565320) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 8191120063133374562326) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447000599) (lf 12214919222) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 105565599039546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 8560036922513145774088) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121531562716496056) (lf 999889283538255904) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214846487) (lf 981896878281670732) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 1116992771199778870) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018385) (lf 6272586616372495335436) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326235) (lf 8781541981979301953572) (lf 3326235) (lf 3326235)))) (node (node (node (lf 188423) (lf 3359067) (lf 1044943977549987910) (lf 188423)) (node (lf 1333122667527831560) (lf 1035940071326973976) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 15638143173) (lf 1035947769519194202) (lf 15638143173) (lf 15638143173)) (node (lf 66527500755045) (lf 1044916484389994516) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433759) (lf 3539327) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 8486511165991677591580) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 6124994647185017716744) (lf 7449862223) (lf 7449862223)) (node (lf 958515) (lf 8191210135125922136086) (lf 958515) (lf 958515))) (node (node (lf 48930482233367) (lf 15033491552) (lf 48930482233367) (lf 48930482233367)) (node (lf 11585104751532957909034) (lf 12885934144) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711950553) (lf 972878683709308936) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544365527102) (lf 111063023042592) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 53328528793629) (lf 1008926169741606923) (lf 53328528793629) (lf 53328528793629)) (node (lf 1153027620231151792) (lf 8486367067296275890234) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589668568) (lf 828752500785184780) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408169) (lf 855785095410728998) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 286731) (lf 3162431) (lf 8191327237512327004198) (lf 286731)) (node (lf 12013838499) (lf 85767678558232) (lf 12013838499) (lf 12013838499)) (node (lf 1459208065340948484) (lf 981890277923536960) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 107598678076773038304280612) (lf 8560054939110678544396) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1663115) (lf 3424613) (lf 8781650085962545086532) (lf 1663115)) (node (lf 26941055082509) (lf 126452293746712) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410282221763) (lf 118755108257824) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040681643) (lf 6493947550754970746902) (lf 16040681643) (lf 16040681643))) (node (node (lf 14027202705) (lf 8455913483) (lf 14027202705) (lf 14027202705)) (node (lf 3959840803) (lf 864785692227010604) (lf 3959840803) (lf 3959840803)) (node (lf 15101206733) (lf 747672307484590088) (lf 15101206733) (lf 15101206733)) (node (lf 8523817079) (lf 828753601236353050) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073901723) (lf 1008906381149601846) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559197) (lf 126458870415456) (lf 12953559197) (lf 12953559197)) (node (lf 6241869853) (lf 8781695088973470040072) (lf 6241869853) (lf 6241869853)) (node (lf 3195149) (lf 7305658340891777351716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3342661) (lf 936849889374634032) (lf 1335435)) (node (lf 125355399856260) (lf 15033171992) (lf 125355399856260) (lf 125355399856260)) (node (lf 15369609413) (lf 8265123241897275113548) (lf 15369609413) (lf 15369609413)) (node (lf 56631493189671) (lf 7674737324360576057356) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112711552966797) (lf 3506545) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 126454307012636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 999913474338046032) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941677) (lf 6493992586751244533782) (lf 1941677) (lf 1941677))) (node (node (lf 12013756563) (lf 1008892084880637963) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 9150611975841031946284) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564352149) (lf 8191093033839028895752) (lf 14564352149) (lf 14564352149)) (node (lf 1693419988264583272) (lf 8191291202118238208026) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10478164980977407000588) (lf 918839882200645639) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691405471) (lf 8043645207327418089526) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195727) (lf 8559955859918876213260) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326229) (lf 7969786163542802956324) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 8781650074967428808752) (lf 9463472261)) (node (lf 2617548809) (lf 102263037575192) (lf 2617548809) (lf 2617548809)) (node (lf 14564253893) (lf 123153758814294) (lf 14564253893) (lf 14564253893)) (node (lf 135805726941383) (lf 7969669061156398088212) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 3391869) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 9150449837458353291292) (lf 7449600047) (lf 7449600047)) (node (lf 1062962225558880396) (lf 666607513789169672) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449976881) (lf 7969786155846221561878) (lf 7449976881) (lf 7449976881))) (node (node (lf 84023517546408279848181766) (lf 12483387450) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651826838) (lf 123157785346106) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 7453250292487068925960) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007675) (lf 936839987327189024) (lf 1007675) (lf 1007675))) (node (node (lf 4228112411) (lf 1035940073810214988) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047604256) (lf 8486511180285328752694) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332555735073) (lf 7453178237092054122508) (lf 53332555735073) (lf 53332555735073)) (node (lf 3490077) (lf 8781587017975575740452) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1237127) (lf 3490139) (lf 972891881070067792) (lf 1237127)) (node (lf 10994466657705893576714) (lf 125351037157400) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14564335753) (lf 1026943868799320160) (lf 14564335753) (lf 14564335753)) (node (lf 8121032807) (lf 8560027921910960783380) (lf 8121032807) (lf 8121032807))) (node (node (lf 1187857) (lf 85763786211339) (lf 1187857) (lf 1187857)) (node (lf 4362477615) (lf 102266124582956) (lf 4362477615) (lf 4362477615)) (node (lf 16040730831) (lf 7010438362724686807048) (lf 16040730831) (lf 16040730831)) (node (lf 1007715) (lf 8781541974282720559126) (lf 1007715) (lf 1007715))) (node (node (lf 48929945329673) (lf 15436144742) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124557991190806554) (lf 125358016593996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961290) (lf 7305766411889671651336) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303889002688) (lf 127555697704992) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 53328528777233) (lf 119855223881739) (lf 53328528777233) (lf 53328528777233)) (node (lf 4765294659) (lf 8412634134196832010298) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 6272640659568023879692) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 936849888703545382) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 8781695105466144456742) (lf 548899)) (node (lf 15235080355) (lf 85770362912792) (lf 15235080355) (lf 15235080355)) (node (lf 13758931139) (lf 8412697187890150195264) (lf 13758931139) (lf 13758931139)) (node (lf 130307766132933) (lf 7969786150348663422988) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 42334217805837) (lf 3408231) (lf 8781623065464292442182) (lf 42334217805837)) (node (lf 11068532857727317475340) (lf 8043555121041219354652) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698537163) (lf 101166210834470) (lf 14698537163) (lf 14698537163)) (node (lf 130857723052202) (lf 7969687076654419230742) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1812111379) (lf 10469212167) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 8486367059599694495788) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322190992) (lf 972852292208558088) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800679) (lf 8191120065332397817882) (lf 8523800679) (lf 8523800679))) (node (node (lf 8043618172539944263818) (lf 1035927979182309430) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244527) (lf 136354743648356) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 6051198665889813790732) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 8560036937906308562980) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3260743) (lf 1071957878195994672) (lf 1597603)) (node (lf 6912532515) (lf 1032216) (lf 6912532515) (lf 6912532515)) (node (lf 1630279) (lf 9150593979034708475980) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 7969903243938975268876) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7527046286980976582794) (lf 3424627) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 7084369465202851627036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 5460866824533992112136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 8560027923010472411158) (lf 1957999) (lf 1957999))) (node (node (lf 10182728842672787832836) (lf 11543085067) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 112162400469046) (lf 135802102669463) (lf 135802102669463)) (node (lf 14497235092) (lf 6494001586253917896712) (lf 14497235092) (lf 14497235092)) (node (lf 136905775456441) (lf 765702099425329184) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386137229) (lf 981890277923356679) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911309471) (lf 9150449851752004452406) (lf 105015911309471) (lf 105015911309471)) (node (lf 123160269373598) (lf 6493929530858903093260) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277079) (lf 891813892295540772) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 999903583229689918) (lf 10000375941)) (node (lf 7046750217) (lf 1008911876090232856) (lf 7046750217) (lf 7046750217)) (node (lf 15638077639) (lf 126452293746774) (lf 15638077639) (lf 15638077639)) (node (lf 9076870068535266394310) (lf 828747003763834900) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433745) (lf 3506557) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 8412634117704157593628) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 828743704423596040) (lf 5436465223) (lf 5436465223)) (node (lf 7315726417) (lf 882806692101259286) (lf 7315726417) (lf 7315726417))) (node (node (lf 86871553228934) (lf 13690830859) (lf 86871553228934) (lf 86871553228934)) (node (lf 136352328261814) (lf 12483280954) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882073) (lf 7305703361494888349704) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105581) (lf 101166478606368) (lf 2105581) (lf 2105581))) (node (node (lf 6375858207) (lf 119856096297046) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 9150620988537844842550) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600452128) (lf 738667307118886924) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244321) (lf 828755801064947750) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1677795333) (lf 3244383) (lf 1071975470918910040) (lf 1677795333)) (node (lf 102815948431523) (lf 1008926169741606936) (lf 102815948431523) (lf 102815948431523)) (node (lf 972891882010476680) (lf 1117018060370149476) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 991337) (lf 855785094202769428) (lf 991337) (lf 991337))) (node (node (lf 5435957261) (lf 196619) (lf 5435957261) (lf 5435957261)) (node (lf 4362477585) (lf 119858310889516) (lf 4362477585) (lf 4362477585)) (node (lf 14966972615) (lf 8191029983444245594120) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 8560262110191096102934) (lf 679987) (lf 679987))) (node (node (lf 85231410240267290920763402) (lf 16643981323) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 14630469718) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 8191246156226359771144) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3318163) (lf 936859778536783904) (lf 3318163) (lf 3318163))) (node (node (lf 87046200935750735069642768) (lf 1035951068926492768) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277955) (lf 102263037804602) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 7453232280287582666764) (lf 1876195) (lf 1876195)) (node (lf 3375405) (lf 1071957877524906022) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 7969876236634862157862) (lf 90117)) (node (lf 2617548835) (lf 1117018061242564708) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1035930177333149754) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 8781397853597086302220) (lf 15504007331) (lf 15504007331))) (node (node (lf 106507) (lf 3408225) (lf 8191246185913173721150) (lf 106507)) (node (lf 12550758563) (lf 1026943867054456856) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 999876090942701580) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 7674755343157132083220) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5436088337) (lf 119855827861528) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 11543756844) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223439) (lf 828747002958528520) (lf 6510223439) (lf 6510223439)) (node (lf 1859795) (lf 747682203089240090) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 1138814) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844155546) (lf 1032278) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122060489244874) (lf 8191291192222633558024) (lf 122060489244874) (lf 122060489244874)) (node (lf 3383707) (lf 999917870841004064) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335429) (lf 3506497) (lf 936849888971980842) (lf 1335429)) (node (lf 6778298403) (lf 1116987273641295896) (lf 6778298403) (lf 6778298403)) (node (lf 15369543875) (lf 1008911878103760960) (lf 15369543875) (lf 15369543875)) (node (lf 1062977070778040484) (lf 1044936278015803404) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 86321394720901) (lf 3309935) (lf 8781650092559614853200) (lf 86321394720901)) (node (lf 95119232770189) (lf 102265050841116) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162635) (lf 999895882152001584) (lf 59928820162635) (lf 59928820162635)) (node (lf 893005) (lf 101165136347158) (lf 893005) (lf 893005))) (node (node (lf 10134659219) (lf 837755296490422283) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 9150503889449974857772) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586627) (lf 6272631650169745866760) (lf 6107586627) (lf 6107586627)) (node (lf 7986667575) (lf 936849887898239002) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236557) (lf 981886979388424203) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705567) (lf 837769592020877366) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451415) (lf 7010429357724455305228) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293455) (lf 7674611236765148987428) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 7969930285327948841008) (lf 2483101701)) (node (lf 127005875298467) (lf 981884780365135896) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736550504854511622) (lf 1026940568519524438) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407277777063) (lf 8781650055176219508748) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 8043618171436002656284) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871749) (lf 6272523563778688778248) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438291535) (lf 8191102048734865047574) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1237015) (lf 1026915282369413164) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 126456051843126) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775721031) (lf 7674593206973476683784) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153058410315186392) (lf 909817289648668704) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 103364630315148) (lf 105561572507659) (lf 103364630315148) (lf 103364630315148)) (node (lf 864796144030826654) (lf 9150503894947532996662) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690051161) (lf 8781325796003048243212) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244315) (lf 1071957877390688292) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3227993) (lf 909835988728627270) (lf 13221798021)) (node (lf 1333122667527847972) (lf 112155958018072) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 14564335813) (lf 8486529214475047567450) (lf 14564335813) (lf 14564335813)) (node (lf 9076870067985174806694) (lf 101165002129428) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 3441023) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 8486484144393913319452) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 5682272789415183171592) (lf 7449731147) (lf 7449731147)) (node (lf 1657384043480219696) (lf 1071957876451164182) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 13745439023113) (lf 14630469643) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 125357211287616) (lf 1531963) (lf 1531963)) (node (lf 1843417) (lf 882806691161735176) (lf 1843417) (lf 1843417)) (node (lf 14093884496544902529118) (lf 104465953177632) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966579351) (lf 126453166162006) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305118384) (lf 8043645209526441345082) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 141302345441489) (lf 6125057699778824273932) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227943) (lf 7674638259462424887334) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 7969930279830390702118) (lf 155655)) (node (lf 3422904355) (lf 774704900767711256) (lf 3422904355) (lf 3422904355)) (node (lf 8338874188302428700867) (lf 8265060184905422045248) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 55531981545509) (lf 7453250294686092181516) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1155211) (lf 3514795) (lf 8560262132181328658494) (lf 1155211)) (node (lf 26941055131661) (lf 1035953265466703896) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175256455500754599946) (lf 101165405528090) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906463915) (lf 8560289130689348747284) (lf 15906463915) (lf 15906463915))) (node (node (lf 14026940557) (lf 126453166161944) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 7084387488397454164012) (lf 105564995944592) (lf 105564995944592)) (node (lf 14027448525) (lf 7969687068957837836296) (lf 14027448525) (lf 14027448525)) (node (lf 991349) (lf 6493992588950267789338) (lf 991349) (lf 991349))) (node (node (lf 120409073885339) (lf 100064618528822) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 136354072559706) (lf 12685107373) (lf 12685107373)) (node (lf 999919527894007962) (lf 8781623031379431981064) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260681) (lf 1071978764487606304) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3195205) (lf 882806693846089776) (lf 1335431)) (node (lf 94569074278532) (lf 13690830872) (lf 94569074278532) (lf 94569074278532)) (node (lf 1876165) (lf 1008918473160179788) (lf 1876165) (lf 1876165)) (node (lf 61029942616135) (lf 7453367388276404027404) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95118293049477) (lf 3441009) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 119857237147676) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 999907976779907142) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 1071939182068498454) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 85767678558219) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 8412697176895033917484) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 7305649318299359805448) (lf 14698569923) (lf 14698569923)) (node (lf 136356019617974) (lf 7674737332057157451802) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 51129505521677) (lf 1035930178205564986) (lf 51129505521677) (lf 51129505521677)) (node (lf 96114251522628260181950494) (lf 9150422830154240180278) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105784551419033653416149022) (lf 7674512144379207122956) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195157) (lf 7305703376888051138596) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 8560262124484747264048) (lf 4630618117)) (node (lf 1035927981531652230) (lf 102260353220632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15503843527) (lf 1026943867054456918) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526599) (lf 6493929535256949604372) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 8043645193033766928412) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323533) (lf 8559919828922833928200) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407076245678) (lf 828759098526138390) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 47830836371475) (lf 12214255627) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 112162668904506) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 8781397851398063046664) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058409375531192) (lf 1044925280483049504) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 4228128799) (lf 1008918473160097803) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 100064014549046) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018337) (lf 828747003226963980) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375389) (lf 7969930278730879074340) (lf 3375389) (lf 3375389)))) (node (node (node (lf 319495) (lf 3391835) (lf 1071965575314260038) (lf 319495)) (node (lf 1400875) (lf 1117004865827602456) (lf 1400875) (lf 1400875)) (node (lf 14564237449) (lf 1117012562812010586) (lf 14564237449) (lf 14564237449)) (node (lf 7047274597) (lf 6125057704176870785044) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695903) (lf 85771235328007) (lf 1695903) (lf 1695903)) (node (lf 35737416622125) (lf 9150593952646429409308) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448523) (lf 6272568599774962565128) (lf 14027448523) (lf 14027448523)) (node (lf 1007735) (lf 7674737329858134196246) (lf 1007735) (lf 1007735))) (node (node (lf 48929945346057) (lf 15033524320) (lf 48929945346057) (lf 48929945346057)) (node (lf 11585104751532957909018) (lf 13690912844) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 999900281473581064) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 114361557975072) (lf 17249018081) (lf 17249018081))) (node (node (lf 53328528793625) (lf 1008926172627337306) (lf 53328528793625) (lf 53328528793625)) (node (lf 1153027620231119024) (lf 9150449853951027707962) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668560) (lf 7453223273088327909388) (lf 140752589668560) (lf 140752589668560)) (node (lf 3457321) (lf 882806693175001126) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548875) (lf 3211583) (lf 8560262118987189125158) (lf 548875)) (node (lf 15235063971) (lf 1026906483658555416) (lf 15235063971) (lf 15235063971)) (node (lf 11953940561512599404548) (lf 1008911876090413120) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 107598678058756990325784612) (lf 8781415867995595816972) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1155085) (lf 3457381) (lf 7674755370644922777670) (lf 1155085)) (node (lf 11068532859376786292772) (lf 136347898544152) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13758980291) (lf 122053643190304) (lf 13758980291) (lf 13758980291)) (node (lf 15235375275) (lf 828747003898052630) (lf 15235375275) (lf 15235375275))) (node (node (lf 936845489248239752) (lf 9329164312) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3959840787) (lf 8043645201829859950636) (lf 3959840787) (lf 3959840787)) (node (lf 14027432081) (lf 792708304429383688) (lf 14027432081) (lf 14027432081)) (node (lf 8121147495) (lf 828755800259641370) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073868947) (lf 1008906378532012043) (lf 120409073868947) (lf 120409073868947)) (node (lf 12684992669) (lf 136354475212896) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 5534689831825006821388) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 7674593222366639472676) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3162439) (lf 972878686393663536) (lf 1597579)) (node (lf 1026915284114751620) (lf 15301640216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758931077) (lf 8412697194487219961932) (lf 13758931077) (lf 13758931077)) (node (lf 61029808136231) (lf 8191246158425383026700) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 6346382602072256233604) (lf 3539313) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 136349911810076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458639373) (lf 1071971068376105040) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 828752501456273430) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161240211) (lf 1026906483658555403) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 1026915281496997932) (lf 135802505339063) (lf 135802505339063)) (node (lf 14161584277) (lf 8560027915313891016712) (lf 14161584277) (lf 14161584277)) (node (lf 1693419988264583256) (lf 8560226083593100328986) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 86322065875085) (lf 918839882200645643) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 8265006136212335362102) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195679) (lf 8781316788803793485836) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 8191147092427720228900) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 891817192172601406) (lf 10000343173)) (node (lf 7046750245) (lf 918839882200645656) (lf 7046750245) (lf 7046750245)) (node (lf 15637995717) (lf 1117018059967332438) (lf 15637995717) (lf 15637995717)) (node (lf 135805726941351) (lf 8559964871516177481748) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187979) (lf 3416479) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 864776898818342940) (lf 11879702699) (lf 11879702699)) (node (lf 1062963875027648652) (lf 6051198663690790535176) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449944145) (lf 8191147084731138834454) (lf 7449944145) (lf 7449944145))) (node (node (lf 84023517546408279781031942) (lf 12886007872) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 125356808634426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 7969759126551875895304) (lf 1777753) (lf 1777753)) (node (lf 1007725) (lf 972868784883023904) (lf 1007725) (lf 1007725))) (node (node (lf 6375596059) (lf 1117004867103031372) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 9150593966940080570422) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332287299617) (lf 8191048000041778364428) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522845) (lf 8191327236412815376420) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1368199) (lf 3539291) (lf 999913478834339920) (lf 1368199)) (node (lf 10994520702000933650442) (lf 126450683002904) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15638077577) (lf 1035951068054077536) (lf 15638077577) (lf 15638077577)) (node (lf 8121032805) (lf 6494001592850987663380) (lf 8121032805) (lf 8121032805))) (node (node (lf 1140957193) (lf 94560952975371) (lf 1140957193) (lf 1140957193)) (node (lf 4362477613) (lf 105564659515436) (lf 4362477613) (lf 4362477613)) (node (lf 13893198023) (lf 7305586267904576503816) (lf 13893198023) (lf 13893198023)) (node (lf 1007667) (lf 7674755344256643710998) (lf 1007667) (lf 1007667))) (node (node (lf 48930482233353) (lf 15435874315) (lf 48930482233353) (lf 48930482233353)) (node (lf 103916399648923) (lf 126457528238156) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 7453376393276635529224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3187075) (lf 130854232637472) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293661) (lf 119856096591962) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 981886979388653626) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 6494001588452941152268) (lf 6778806339) (lf 6778806339)) (node (lf 3244331) (lf 972878685722574886) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 7969786166841337839658) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 11543085080) (lf 12013887651) (lf 12013887651)) (node (lf 1614019) (lf 8486484164185122619456) (lf 1614019) (lf 1614019)) (node (lf 130307766132901) (lf 8560081960708442816524) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 80999653353768227677749252) (lf 3424615) (lf 8560289158177139441734) (lf 80999653353768227677749252)) (node (lf 11068532859376786243596) (lf 8264916049926136627228) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698504387) (lf 101166479269930) (lf 14698504387) (lf 14698504387)) (node (lf 129757540335786) (lf 8559982887014198624278) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1812127763) (lf 10469212171) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 9150449846254446313516) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 999873890375434248) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 828759098794573850) (lf 8523800663) (lf 8523800663))) (node (node (lf 8043618171440365453450) (lf 1116992772475125814) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823350956091) (lf 15301853284) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034775) (lf 6124985642184786214924) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 8781397866791225835556) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7453340386469849055280) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 837769590141796376) (lf 6912598055) (lf 6912598055)) (node (lf 56630687883331) (lf 8486529206778466173004) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608643271) (lf 8191264172823892541452) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 8412535038512355262492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 5682227753418909384712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735143) (lf 6494001593950499291158) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182728842672787832836) (lf 11543863340) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015642841255) (lf 12214517814) (lf 105015642841255) (lf 105015642841255)) (node (lf 118761350267028) (lf 828753600028393480) (lf 118761350267028) (lf 118761350267028)) (node (lf 141303956185305) (lf 792723697592205344) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 86321998758028) (lf 981890277923356683) (lf 86321998758028) (lf 86321998758028)) (node (lf 7084410014100092207262) (lf 864791192469504054) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1008928926708908190) (lf 7010438364923710062604) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293463) (lf 936849888569327652) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 1044939579503476798) (lf 11074117765)) (node (lf 3288637449) (lf 1026926274868150296) (lf 3288637449) (lf 3288637449)) (node (lf 14027382921) (lf 136347898544214) (lf 14027382921) (lf 14027382921)) (node (lf 9076870068535266394278) (lf 7969687075554907602964) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695889) (lf 3539325) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 9150503880653881835548) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 7305577260705321746440) (lf 6376005711) (lf 6376005711)) (node (lf 7047094321) (lf 891813891356016662) (lf 7047094321) (lf 7047094321))) (node (node (lf 100065692762246) (lf 13691347020) (lf 100065692762246) (lf 100065692762246)) (node (lf 136352328261814) (lf 112163071557696) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769369) (lf 7674638242969750470664) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105533) (lf 101166881308704) (lf 2105533) (lf 2105533))) (node (node (lf 10671579287) (lf 123154362794070) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744825) (lf 1035927978309894198) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944727638820388896) (lf 747674506507845644) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277089) (lf 7453250308979743342630) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1677860873) (lf 3277151) (lf 1044957171689521246) (lf 1677860873)) (node (lf 11611234467) (lf 1026940568519524376) (lf 11611234467) (lf 11611234467)) (node (lf 1044949476048404616) (lf 1117019159881777254) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 136904835916005) (lf 936849887495585812) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731785) (lf 1138712) (lf 2214731785) (lf 2214731785)) (node (lf 532529) (lf 123156845821996) (lf 532529) (lf 532529)) (node (lf 16040714439) (lf 8559964864919107715080) (lf 16040714439) (lf 16040714439)) (node (lf 111830139851395718072385586) (lf 8781623039076013375510) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590831888008332066826) (lf 16644137080) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 15033172054) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 8560181037701221892104) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 972891874627551264) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972919820304) (lf 1117015860944044039) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624713411) (lf 981886981804605498) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 7674593209172499939340) (lf 15369789635) (lf 15369789635)) (node (lf 3391789) (lf 7305766428382346068006) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 7969885243834116915238) (lf 155653)) (node (lf 2885984291) (lf 125353654730852) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 1116994970625966138) (lf 15235342531) (lf 15235342531)) (node (lf 1859779) (lf 828755799320117260) (lf 1859779) (lf 1859779))) (node (node (lf 221195) (lf 3440993) (lf 8560181067388035842110) (lf 221195)) (node (lf 6862972516324592599178) (lf 1035951066443415576) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99739700883462732043010058) (lf 936830094205911060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040960227) (lf 7969930269934786052116) (lf 16040960227) (lf 16040960227))) (node (node (lf 5436219409) (lf 125351036649479) (lf 5436219409) (lf 5436219409)) (node (lf 105564995961004) (lf 6863008545114027376684) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223437) (lf 7010456377123196321800) (lf 6510223437) (lf 6510223437)) (node (lf 1859763) (lf 765696601867157530) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 837769595577647158) (lf 120407194837147) (lf 120407194837147)) (node (lf 846779546229620890) (lf 123159932829786) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122060489244826) (lf 8560226073697495678984) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178761) (lf 1044953867785797664) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597573) (lf 3522881) (lf 999900283755282474) (lf 1597573)) (node (lf 6778363941) (lf 12214255640) (lf 6778363941) (lf 6778363941)) (node (lf 1679557) (lf 1026926276613275712) (lf 1679557) (lf 1679557)) (node (lf 1062975421309026468) (lf 7305766414088694906892) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 95118293082253) (lf 3342703) (lf 8560289168072744091736) (lf 95118293082253)) (node (lf 130303739125901) (lf 105563585773596) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921869) (lf 122058139672670) (lf 44535388921869) (lf 44535388921869)) (node (lf 892973) (lf 972859988789952534) (lf 892973) (lf 892973))) (node (node (lf 10403094675) (lf 837755301926486044) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 918828890439909420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794259) (lf 6493992579054663139336) (lf 1794259) (lf 1794259)) (node (lf 16712130791) (lf 999900282681540634) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129505521691) (lf 981886982677020730) (lf 51129505521691) (lf 51129505521691)) (node (lf 96111964126363120197550110) (lf 8264979114614571089974) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909938719) (lf 7231790286609372577804) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326223) (lf 7969759141945038684196) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 8191291214212866113584) (lf 4630585349)) (node (lf 819750800901554310) (lf 1008906378532012056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768159698950) (lf 1035947767908483158) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288199) (lf 8781695091172493295628) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 90119) (lf 3473785) (lf 90119) (lf 90119)) (node (lf 7449485359) (lf 8412553052910864777244) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 6493884492663606050824) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538181550126) (lf 6494019608349008805910) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 47830433718291) (lf 1035922481624170540) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802505322647) (lf 136351656640566) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775720983) (lf 7969741112153366380552) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153058410315186360) (lf 936838887815544864) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1302559) (lf 112155958018059) (lf 1302559) (lf 1302559)) (node (lf 860289795624386718) (lf 1008906378532274230) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690051153) (lf 6051225687487578062860) (lf 53332690051153) (lf 53332690051153)) (node (lf 3277083) (lf 7674737337554715590692) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7231862348606289805445) (lf 3277145) (lf 972886383511928902) (lf 7231862348606289805445)) (node (lf 1333122666856742920) (lf 1008918473160097816) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 15638077637) (lf 9150612001129799385178) (lf 15638077637) (lf 15638077637)) (node (lf 1908841) (lf 936830091722489876) (lf 1908841) (lf 1908841))) (node (node (lf 1433735) (lf 3473791) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 9150566931048665137180) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 675614713043927048) (lf 6375989319) (lf 6375989319)) (node (lf 974965) (lf 7305766419586253045782) (lf 974965) (lf 974965))) (node (node (lf 48929945346069) (lf 14630871130) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576115739) (lf 126456722931776) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711950553) (lf 891813890416492552) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902529086) (lf 107764488110112) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966841503) (lf 8456421387) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595545776) (lf 8265006138411358617658) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564909264) (lf 6272631652368769122316) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260711) (lf 7969786164642314584102) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548871) (lf 3506491) (lf 8191291208715307974694) (lf 548871)) (node (lf 11208532131) (lf 10469212184) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8412634137495366893632) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 7969759128750899150860) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1269899) (lf 3375461) (lf 8781695118660283990078) (lf 1269899)) (node (lf 24741897609229) (lf 1117018059967332376) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416455883) (lf 936833392740794394) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040878283) (lf 8781650059574266019860) (lf 16040878283) (lf 16040878283))) (node (node (lf 11879456905) (lf 136348502523928) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 837764097147093036) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 8191047997842755108872) (lf 123709085573325) (lf 123709085573325)) (node (lf 958565) (lf 828752501724708890) (lf 958565) (lf 958565))) (node (node (lf 102815008776339) (lf 981884780365135879) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107357) (lf 14630764634) (lf 12685107357) (lf 12685107357)) (node (lf 6510321755) (lf 8560289124092278980616) (lf 6510321755) (lf 6510321755)) (node (lf 3326217) (lf 6494001601647080685604) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3227973) (lf 891813893100847152) (lf 1597575)) (node (lf 125355869642914) (lf 704536) (lf 125355869642914) (lf 125355869642914)) (node (lf 1613957) (lf 1026932871938097228) (lf 1613957) (lf 1613957)) (node (lf 61029942616103) (lf 8191237151226128269324) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112710479093893) (lf 3457393) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 123155772080156) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 936859781019861066) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941733) (lf 6125057705276382412822) (lf 1941733) (lf 1941733))) (node (node (lf 12013723795) (lf 85771235803164) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 8412724198492798189612) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 7674584199774221926408) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 8191246166121964421146) (lf 2039929) (lf 2039929))) (node (node (lf 10478164982626875818004) (lf 1116994971498381370) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691405495) (lf 7527136373262611120182) (lf 106115691405495) (lf 106115691405495)) (node (lf 105785658228184424664121374) (lf 7969660049559096819724) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227925) (lf 7453277329477995986980) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 8781623053369664536624) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1008908577555300376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 1035951066443415638) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 828744804740546580) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647199) (lf 3219847) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 8412580074508629049372) (lf 4228243495) (lf 4228243495)) (node (lf 1062963875027697860) (lf 5534689829625983565832) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449976937) (lf 7305703369191469744150) (lf 7449976937) (lf 7449976937))) (node (node (lf 84022336846697872777953286) (lf 12214951990) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 12482953274) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 6494019600652427411464) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 792724797103849504) (lf 1040507) (lf 1040507))) (node (node (lf 6375612447) (lf 1008918476045942860) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 8412697182392592056374) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 7010456379322219577356) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391773) (lf 8191291207615796346916) (lf 3391773) (lf 3391773)))) (node (node (node (lf 581639) (lf 3440987) (lf 999910180299456586) (lf 581639)) (node (lf 32438747504683) (lf 119852807929880) (lf 32438747504683) (lf 32438747504683)) (node (lf 15637979273) (lf 8486529217773582450784) (lf 15637979273) (lf 15637979273)) (node (lf 8121032807) (lf 6493992585651732906004) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695919) (lf 85763786211335) (lf 1695919) (lf 1695919)) (node (lf 4362477615) (lf 1008892086894460956) (lf 4362477615) (lf 4362477615)) (node (lf 14027448519) (lf 6493929528659879837704) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 8191246163922941165590) (lf 974947) (lf 974947))) (node (node (lf 18143619751945) (lf 15301640203) (lf 18143619751945) (lf 18143619751945)) (node (lf 11585104751532957843482) (lf 119860458373196) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52233044189211) (lf 1044936277747367944) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249018049) (lf 118759604551712) (lf 17249018049) (lf 17249018049))) (node (node (lf 35736342732825) (lf 1117012562409111559) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620096901296) (lf 864793391492759610) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589619408) (lf 7969732107153134878732) (lf 140752589619408) (lf 140752589619408)) (node (lf 3522857) (lf 891813892429758502) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 286739) (lf 3277119) (lf 8560289140584953397286) (lf 286739)) (node (lf 11476983971) (lf 1035913683047514136) (lf 11476983971) (lf 11476983971)) (node (lf 1459221259480481796) (lf 105561572687936) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 107598678076773038304034852) (lf 828759097855049740) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 42334217707533) (lf 3539301) (lf 8191291226307494019142) (lf 42334217707533)) (node (lf 90673421184014633310388236) (lf 94568469331996) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698520779) (lf 792723702625468452) (lf 14698520779) (lf 14698520779)) (node (lf 130857723248842) (lf 7010456384819777716246) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1204243) (lf 774704906874748956) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 8265006130714777223212) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556881) (lf 101164196823048) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147479) (lf 7010528444612839030810) (lf 8121147479) (lf 8121147479))) (node (node (lf 6862900449933387776138) (lf 1026920779927552054) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 15033417824) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 5682263784414951669772) (lf 6510321693) (lf 6510321693)) (node (lf 3260685) (lf 7969741127546529169444) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3211591) (lf 999900284157935664) (lf 1335443)) (node (lf 125355869642884) (lf 15435874328) (lf 125355869642884) (lf 125355869642884)) (node (lf 125907840311429) (lf 981896877409255500) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798918) (lf 8560181039900245147660) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7526974222789667537028) (lf 3359091) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707655931444491223180) (lf 10470015004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 1044953869060997208) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 7674584207470803320854) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 1116978478823964700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 102266795671606) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564237461) (lf 8781388844198808289288) (lf 14564237461) (lf 14564237461)) (node (lf 1693419988130267224) (lf 8781587012478017601562) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 103914386186389) (lf 105562176667712) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691372703) (lf 8412580088802280210486) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160269373646) (lf 6051207673089068548108) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211543) (lf 8560081973902582349860) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074084997) (lf 3260753) (lf 936853188446388286) (lf 11074084997)) (node (lf 3288653833) (lf 105558888153112) (lf 3288653833) (lf 3288653833)) (node (lf 13356277897) (lf 125352782102614) (lf 13356277897) (lf 13356277897)) (node (lf 131407143297191) (lf 6051225691885624573972) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 3441021) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 8043699236229295472668) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 6124985639985762959368) (lf 1695823) (lf 1695823)) (node (lf 7449944113) (lf 8781442895090918227990) (lf 7449944113) (lf 7449944113))) (node (node (lf 100615985488019) (lf 12885426187) (lf 100615985488019) (lf 100615985488019)) (node (lf 136902151184567) (lf 126456320278586) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769431) (lf 828759097586614280) (lf 66526963769431) (lf 66526963769431)) (node (lf 893021) (lf 999890383049900064) (lf 893021) (lf 893021))) (node (node (lf 4228112407) (lf 112158642372619) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421881) (lf 1008906380545622070) (lf 106115691421881) (lf 106115691421881)) (node (lf 12986944728738600517712) (lf 8559982881516640485388) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178785) (lf 8560289139485441769508) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1630343) (lf 3162463) (lf 999917876880851032) (lf 1630343)) (node (lf 102816082665643) (lf 136347495612440) (lf 102816082665643) (lf 102816082665643)) (node (lf 15638143113) (lf 1117015861346893920) (lf 15638143113) (lf 15638143113)) (node (lf 860261) (lf 828753600833699860) (lf 860261) (lf 860261))) (node (node (lf 2214731789) (lf 196615) (lf 2214731789) (lf 2214731789)) (node (lf 401453) (lf 112161729380396) (lf 401453) (lf 401453)) (node (lf 14966972619) (lf 7674521149379438624776) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 8191291199919214952470) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 15436177510) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 136353133035596) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 7674737322161552801800) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195139) (lf 999907975236206624) (lf 3195139) (lf 3195139))) (node (node (lf 53330676293657) (lf 1026943867054456843) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033746499) (lf 1008908577555529786) (lf 5033746499) (lf 5033746499)) (node (lf 6778806307) (lf 828753600296828940) (lf 6778806307) (lf 6778806307)) (node (lf 3260715) (lf 999900283486847014) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 855785095679164458) (lf 1106053)) (node (lf 15235113123) (lf 864785690750451736) (lf 15235113123) (lf 15235113123)) (node (lf 15369543875) (lf 8412724209487914467392) (lf 15369543875) (lf 15369543875)) (node (lf 128108474179749) (lf 855785093665898508) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000833945388945089052676) (lf 3457383) (lf 8781650087062056714310) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 9150359765465805717532) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 101166881923120) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857051963562) (lf 738672804677025814) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3422740499) (lf 10470121500) (lf 3422740499) (lf 3422740499)) (node (lf 12550824083) (lf 864785694911365164) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1044909887320227848) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 7010555466210603302938) (lf 8523800631) (lf 8523800631))) (node (node (lf 8043618172539877081226) (lf 100064618856502) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956087) (lf 136354877866086) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 6272559594774731063308) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 6494019616045590200356) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3342663) (lf 8191210149419573297200) (lf 1089541)) (node (lf 6912663591) (lf 864791188308672536) (lf 6912663591) (lf 6912663591)) (node (lf 12027664488512300269574) (lf 9150611993433217990732) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608643239) (lf 8560199054298754662412) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 139275) (lf 3375481) (lf 139275) (lf 139275)) (node (lf 1433647) (lf 9150404801462079504412) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 630578716770140168) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 828753600967917590) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537312403) (lf 837764098019508268) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841239) (lf 119858981978166) (lf 105015642841239) (lf 105015642841239)) (node (lf 14094467220) (lf 7010510420318724866056) (lf 14094467220) (lf 14094467220)) (node (lf 141303956185273) (lf 101166075904032) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103364630364308) (lf 1008911876090232843) (lf 103364630364308) (lf 103364630364308)) (node (lf 864796144299327662) (lf 918834385313693750) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123160269275294) (lf 7453160222693544607756) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326231) (lf 972878685588357156) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 1071961177267748926) (lf 13221601413)) (node (lf 7046832165) (lf 1035933474257109016) (lf 7046832165) (lf 7046832165)) (node (lf 15638143175) (lf 8412724223781565628506) (lf 15638143175) (lf 15638143175)) (node (lf 8781695141208057757862) (lf 738671705165398036) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302667) (lf 3359103) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 1116978477548617756) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 7674512142180183867400) (lf 7449747535) (lf 7449747535)) (node (lf 1657385143260479568) (lf 936849887629803542) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 100066162565254) (lf 1106006) (lf 100066162565254) (lf 100066162565254)) (node (lf 16644513974) (lf 12885606464) (lf 16644513974) (lf 16644513974)) (node (lf 1549291054346977304) (lf 7969786148149640167432) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1941693) (lf 972874282441244704) (lf 1941693) (lf 1941693))) (node (node (lf 12819095707) (lf 123151745466379) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744817) (lf 1116992771602710582) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025179345) (lf 765688905285763084) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293473) (lf 7674611237864660615206) (lf 3293473) (lf 3293473)))) (node (node (node (lf 9739988966106397196292) (lf 3318163) (lf 1071978769453793374) (lf 9739988966106397196292)) (node (lf 12550774955) (lf 1035947767908483096) (lf 12550774955) (lf 12550774955)) (node (lf 1044953874094915720) (lf 999873891919446024) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15638257893) (lf 972878684514615316) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288473609) (lf 100064618266648) (lf 3288473609) (lf 3288473609)) (node (lf 401425) (lf 125355869110316) (lf 401425) (lf 401425)) (node (lf 16040845519) (lf 8781325793804024987656) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 8560289131788860375062) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897477251082) (lf 1032199) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 102816351084699) (lf 15301640278) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 7674755336560062316552) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 999913472794427424) (lf 3449251) (lf 3449251))) (node (node (lf 87046201075363972919787536) (lf 123153758814219) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161584323) (lf 8412724206189379584058) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 7969741114352389636108) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 8560145025396877279270) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 8191246172719034187814) (lf 286725)) (node (lf 2886000675) (lf 1117019160754192486) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 918839882871832640) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 7010528436916257636364) (lf 1859747) (lf 1859747))) (node (node (lf 352267) (lf 3473761) (lf 8781541996272953114686) (lf 352267)) (node (lf 1417261) (lf 1117015860944044056) (lf 1417261) (lf 1417261)) (node (lf 12175202411205714526218) (lf 101165137092630) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040960203) (lf 8191291198819703324692) (lf 16040960203) (lf 16040960203))) (node (node (lf 9731940489) (lf 125353386082328) (lf 9731940489) (lf 9731940489)) (node (lf 97318457409680) (lf 7084369473998944649260) (lf 97318457409680) (lf 97318457409680)) (node (lf 5436448785) (lf 7305604282303086018568) (lf 5436448785) (lf 5436448785)) (node (lf 1728691) (lf 101165404782618) (lf 1728691) (lf 1728691))) (node (node (lf 102814874558611) (lf 864791193073483830) (lf 102814874558611) (lf 102814874558611)) (node (lf 855786745484361882) (lf 125358956118106) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489179290) (lf 8191327221019652587528) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211529) (lf 1071975465952673824) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138823) (lf 3547567) (lf 1044936280029069354) (lf 1138823)) (node (lf 125905692565667) (lf 12482723864) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369609413) (lf 1035933475868033088) (lf 15369609413) (lf 15369609413)) (node (lf 1062977070777794724) (lf 7453340366678639755276) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 112710479126669) (lf 3375473) (lf 8781695132953935151192) (lf 112710479126669)) (node (lf 97318390243469) (lf 112160655638556) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 936853183950094398) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 999881586956828694) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013707411) (lf 864776894657298443) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 981879282807259180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728707) (lf 828752500516749320) (lf 1728707) (lf 1728707)) (node (lf 16712130743) (lf 7674701303260138422298) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 1026922976333217803) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608856825886) (lf 8412553067204515938358) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364451407) (lf 7305577262904345001996) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424531) (lf 828759099465662500) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 8560226095687728234544) (lf 1409392645)) (node (lf 1035923583015338118) (lf 100064014286872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893165251) (lf 1117012562409111638) (lf 13893165251) (lf 13893165251)) (node (lf 135805324288167) (lf 5682272796012252938260) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 253963) (lf 3506553) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 837755301054070812) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 828739306377019400) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911055) (lf 7969759134248457289750) (lf 16040911055) (lf 16040911055))) (node (node (lf 47830836387863) (lf 1116987274916986924) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 12214845494) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 8191102041038283653128) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315055288) (lf 972867685371379744) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2214846491) (lf 981896874993221643) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 1026920777310191670) (lf 1581121) (lf 1581121)) (node (lf 53332690051105) (lf 6125012663782550487052) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293467) (lf 7969885242734605287460) (lf 3293467) (lf 3293467)))) (node (node (node (lf 73735) (lf 3342681) (lf 999907981276201030) (lf 73735)) (node (lf 1333122667527847944) (lf 1026932871938015256) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 14027366537) (lf 1026940570264436826) (lf 14027366537) (lf 14027366537)) (node (lf 7047274597) (lf 972858889278324756) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695879) (lf 3506559) (lf 1695879) (lf 1695879)) (node (lf 8781505959783715651750) (lf 8412724189696705167388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731143) (lf 6051207670890045292552) (lf 7449731143) (lf 7449731143)) (node (lf 958547) (lf 7969849206241004863510) (lf 958547) (lf 958547))) (node (node (lf 18143619768329) (lf 15033171975) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 136352327729216) (lf 34638576050203) (lf 34638576050203)) (node (lf 2040025) (lf 936849886690279432) (lf 2040025) (lf 2040025)) (node (lf 14093884496544902398014) (lf 108863999754272) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 999903581552459926) (lf 9329164374) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 8412580091001303466042) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709958062288) (lf 6493992581253686394892) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309863) (lf 8560081975002093977638) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 8560226090190170095654) (lf 155659)) (node (lf 11476967587) (lf 918820090991050776) (lf 11476967587) (lf 11476967587)) (node (lf 1459221259950268482) (lf 918839885556187200) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 107598678076773038304280644) (lf 8191120057635816423436) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1400971) (lf 3391845) (lf 7674737355146901635140) (lf 1400971)) (node (lf 59926403964941) (lf 1117019159478976536) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893214411) (lf 114357061681184) (lf 13893214411) (lf 13893214411)) (node (lf 16040878251) (lf 6125012669280108625942) (lf 16040878251) (lf 16040878251))) (node (node (lf 14026940553) (lf 9060728856) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 7527136367765052981292) (lf 3959873587) (lf 3959873587)) (node (lf 15101206735) (lf 738665108095631368) (lf 15101206735) (lf 15101206735)) (node (lf 2023543) (lf 7674584209669826576410) (lf 2023543) (lf 2023543))) (node (node (lf 120407194820755) (lf 981884783653765174) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559213) (lf 125359358771296) (lf 12953559213) (lf 12953559213)) (node (lf 6241869901) (lf 8781650052977196253192) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 828753601907441700) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3260741) (lf 909828291610361904) (lf 1204363)) (node (lf 1026915284114751620) (lf 14630469656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369543813) (lf 112158642454604) (lf 15369543813) (lf 15369543813)) (node (lf 57731273252903) (lf 7453376395475658784780) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 125354795368476) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132727140365) (lf 999910175803162698) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941709) (lf 6272631657866327261206) (lf 1941709) (lf 1941709))) (node (node (lf 14161207443) (lf 981870486713761803) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 9150593961442522431532) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564352197) (lf 7969732104954111623176) (lf 14564352197) (lf 14564352197)) (node (lf 13872496543863466164312) (lf 7674755346455666966554) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164982626875817996) (lf 102263037575179) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691405487) (lf 864791189785149494) (lf 106115691405487) (lf 106115691405487)) (node (lf 105785658228184424395685918) (lf 8191020978444014092300) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277077) (lf 7674638258362913259556) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 8560289146082511536176) (lf 4630814725)) (node (lf 3288653861) (lf 1035930175722176536) (lf 3288653861) (lf 3288653861)) (node (lf 14027382981) (lf 1117015860944044118) (lf 14027382981) (lf 14027382981)) (node (lf 127008828350631) (lf 7674521155976508391444) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 3375485) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 8486367050803601473564) (lf 7449468967) (lf 7449468967)) (node (lf 1062963875027697804) (lf 5682263782215928414216) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449976913) (lf 7674638250666331865110) (lf 7449976913) (lf 7449976913))) (node (node (lf 84023517438318590189256710) (lf 12482723851) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076626847213796245654) (lf 119859250413626) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 7305676339897124077576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007707) (lf 101166210138144) (lf 1007707) (lf 1007707))) (node (node (lf 2080595991) (lf 1026932871938015243) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 8412724203990356328502) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332555800657) (lf 7305604284502109274124) (lf 53332555800657) (lf 53332555800657)) (node (lf 3473693) (lf 8560226089090658467876) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122439) (lf 3473755) (lf 1071967774337515594) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 123151745466392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638143185) (lf 9150612004428334268512) (lf 15638143185) (lf 15638143185)) (node (lf 860263) (lf 828752501322055700) (lf 860263) (lf 860263))) (node (node (lf 7600842271574581133446) (lf 85770966892568) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 401455) (lf 100067101294636) (lf 401455) (lf 401455)) (node (lf 14966989007) (lf 828744803935240200) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 8560181045397803286550) (lf 974899) (lf 974899))) (node (node (lf 48930482233365) (lf 15301959780) (lf 48930482233365) (lf 48930482233365)) (node (lf 11585104749883086422042) (lf 123158993305676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909840411) (lf 1071957875511640072) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248821441) (lf 122058139484192) (lf 17248821441) (lf 17248821441))) (node (node (lf 53328528777241) (lf 1117012563684425818) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 918836584336949306) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 8560027917512914272268) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 909828290939273254) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548883) (lf 3309887) (lf 8781650069469870669862) (lf 548883)) (node (lf 12013854883) (lf 1116978477548142616) (lf 12013854883) (lf 12013854883)) (node (lf 1459221259950268420) (lf 8265123235300205346880) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 128108474425509) (lf 7453277316283856453644) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 42333143932933) (lf 3359079) (lf 8560262136579375169606) (lf 42333143932933)) (node (lf 11068532859376786292748) (lf 7084324429206577840156) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 13893198019) (lf 101166210785318) (lf 13893198019) (lf 13893198019)) (node (lf 130857723248810) (lf 7674539171474529533974) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1543675923) (lf 774704907143184412) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 8412580083304722071596) (lf 12282388643) (lf 12282388643)) (node (lf 15101206673) (lf 936823494652723208) (lf 15101206673) (lf 15101206673)) (node (lf 8121147447) (lf 7674611231267590848538) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043492070650799079562) (lf 1035927978913873974) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 126459138850916) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241755165) (lf 666609712812425228) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 8191102056431446442020) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3227975) (lf 1044936280431722544) (lf 1597587)) (node (lf 3691307043) (lf 16643981336) (lf 3691307043) (lf 3691307043)) (node (lf 15369543813) (lf 8412724216084984234060) (lf 15369543813) (lf 15369543813)) (node (lf 108203214782563847118798886) (lf 8781541968785162420236) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046280383705464964) (lf 3391859) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 6863008536317934354460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 1071978764957499486) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 7969732112650693017622) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 85770362912779) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 105565330604086) (lf 135802102669479) (lf 135802102669479)) (node (lf 14497235140) (lf 6272640657369000624136) (lf 14497235140) (lf 14497235140)) (node (lf 141303956300009) (lf 747687700647411744) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 103914386186381) (lf 105558888153099) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911309487) (lf 8486367065097252634678) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926708908190) (lf 6272568601973985820684) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227927) (lf 855785095276511268) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 972881985465417790) (lf 13221568645)) (node (lf 7046832167) (lf 981890277923356696) (lf 7046832167) (lf 7046832167)) (node (lf 14564335815) (lf 1117019159478976598) (lf 14564335815) (lf 14564335815)) (node (lf 135805189808295) (lf 6125012668180596998164) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 3473789) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 8265060165114212745244) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 6493920521460625080328) (lf 5436465227) (lf 5436465227)) (node (lf 7449747505) (lf 855785094336987158) (lf 7449747505) (lf 7449747505))) (node (node (lf 819742003734659206) (lf 12886040640) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12886417590) (lf 136351925076026) (lf 12886417590) (lf 12886417590)) (node (lf 53332287348761) (lf 7010555456314998652936) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711434936395595868) (lf 1044926379994693664) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 6375596055) (lf 119852807929867) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421873) (lf 1026920779055136822) (lf 106115691421873) (lf 106115691421873)) (node (lf 12986944728738600517664) (lf 8781343810401557757964) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211553) (lf 8781695104366632828964) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122313) (lf 3211615) (lf 1044953873154637912) (lf 1122313)) (node (lf 11745468587) (lf 8456421400) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874766020804) (lf 9150621013826612281444) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 8121032805) (lf 828759098391920660) (lf 8121032805) (lf 8121032805))) (node (node (lf 3288473613) (lf 1105944) (lf 3288473613) (lf 3288473613)) (node (lf 4362477613) (lf 11543429164) (lf 4362477613) (lf 4362477613)) (node (lf 16040714443) (lf 7969669054559328321544) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 8191327228716233981974) (lf 811059) (lf 811059))) (node (node (lf 50031738724379) (lf 16644104312) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 13691240524) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584816600607743361050) (lf 7969885227341442498568) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3252619) (lf 1044943972181000224) (lf 3252619) (lf 3252619))) (node (node (lf 87045020344130017658339344) (lf 1035951068658057312) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6644359235) (lf 1026922976333447226) (lf 6644359235) (lf 6644359235)) (node (lf 15504023779) (lf 7305658327697637818380) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 1044936279760633894) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 891813892698193962) (lf 1138821)) (node (lf 8338730055520019054755) (lf 981879282806915096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758931139) (lf 8486511185782886891584) (lf 13758931139) (lf 13758931139)) (node (lf 130307497435301) (lf 891813890684928012) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000834017446539126980612) (lf 3260783) (lf 8560262142076933308496) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 774704906270769180) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 936845487368699952) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 747680004065984534) (lf 1941613) (lf 1941613))) (node (node (lf 3422773267) (lf 819740897712504843) (lf 3422773267) (lf 3422773267)) (node (lf 837769598262853778) (lf 918828887755554860) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5839151171) (lf 1071931485487104008) (lf 5839151171) (lf 5839151171)) (node (lf 7986798679) (lf 7674638252865355120666) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286173) (lf 918836583665713163) (lf 1286173) (lf 1286173)) (node (lf 69823350956063) (lf 15436071014) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701911) (lf 6493920523659648335884) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244303) (lf 828755800930730020) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3162443) (lf 8191246178216592326704) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 918834384642424856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736546106338197510) (lf 1026932873683042380) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726957799) (lf 8781559983183671934988) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 253969) (lf 3408249) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 819740902544556060) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323595) (lf 6051162634893771505672) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735119) (lf 7305658333195195957270) (lf 8523735119) (lf 8523735119))) (node (node (lf 10537312389) (lf 1008900880973791243) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 123157516910646) (lf 100617327796375) (lf 100617327796375)) (node (lf 14497120404) (lf 7305658325498614562824) (lf 14497120404) (lf 14497120404)) (node (lf 141303956054201) (lf 882795691481792544) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 103364630364300) (lf 1026926277485690944) (lf 103364630364300) (lf 103364630364300)) (node (lf 864796144299327646) (lf 8043699250522946633782) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 122610177917086) (lf 7674521151578461880332) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162395) (lf 999900283352629284) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 891820490707484740) (lf 11074183301)) (node (lf 7046733833) (lf 1116998268757737496) (lf 7046733833) (lf 7046733833)) (node (lf 14564253833) (lf 8486511200076538052698) (lf 14564253833) (lf 14564253833)) (node (lf 9076843046387410583718) (lf 747678904554356756) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433739) (lf 3383707) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 8265123215508996046876) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 7969660047360073564168) (lf 5302214727) (lf 5302214727)) (node (lf 1657385143260479536) (lf 972878684648833046) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 819742003734659206) (lf 704523) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 119859653066816) (lf 136352328261814) (lf 136352328261814)) (node (lf 1549304248486510616) (lf 8560081958509419560968) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 17181802684) (lf 999895880608120864) (lf 17181802684) (lf 17181802684))) (node (node (lf 14966579355) (lf 123154631229526) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171377) (lf 7527136375461634375738) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490649) (lf 101164465258508) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326241) (lf 828759099599880230) (lf 3326241) (lf 3326241)))) (node (node (node (lf 79174032212100) (lf 3342687) (lf 1071984267011932264) (lf 79174032212100)) (node (lf 11745452195) (lf 1117012562409111576) (lf 11745452195) (lf 11745452195)) (node (lf 1044953874766020744) (lf 747674511809495052) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16712016103) (lf 999900282278887444) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435957257) (lf 112159246352408) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 126455380754476) (lf 106114751783085) (lf 106114751783085)) (node (lf 8781650092566125297862) (lf 693629111553441800) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 8781650060673777647638) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897410068490) (lf 1106046) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844221098) (lf 15435874390) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245001371) (lf 7969903241739952013320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 1044949469739221024) (lf 3482023) (lf 3482023))) (node (node (lf 87046201075363972785569808) (lf 123154631475296) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15235326147) (lf 1008908579568877626) (lf 15235326147) (lf 15235326147)) (node (lf 1892579) (lf 8191102043237306908684) (lf 1892579) (lf 1892579)) (node (lf 3457325) (lf 8781505954281794551846) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p41964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6e068879b0f3e232c45d8785106e01f4004843ca47b042491dc07305aa03ba919c1d1010a48ca91cc0db01da0c1a91bc4ef0b7d48d627e85bea467046c19191b2a463036c184522f89ae019c1fa843ea45b019c21f47a58f4a0342915c06702ce053a914c0d701d20c1a913c321048948963c48852a4471e6c0684815902a034245bc8d3116e1bea910c05f0281487e033804500f920563d088a1102945d6068917503f948761438302a43746343e1517b803603448bd87748fef21f43fb52198246485a0adc07102b5485e03881e302b120b645d882ca42b08c4909c20f056d4846091916a907b206441e520f87b20c228d1d1a301a1483602d82a32417083c115479d8f3a03428bec36701a245f40bc52098082019c07d81a100fa1eae3d58138a30f08348c3520780ce03cc04d807d240b1e243c9520382360532137c36704dd48062c6851d0b3615ca8ffc59b18e1458e0399162a3fb07748fdc2d70781479e07491e6a3f3021c13751f7a39647d613187eb1189472e38591caa3e70bcc1e951f187360f2a8f7c42b0c4147b615982b90212477a405c8d3101547ae8c687d8a3d322843fa51e781ae0c22886c06f00a644328f2c10923b5478e3a08360a3c3215c40c87988f2f1fdc43e8796a3bf0b5418451ab8116042415391aa903f206c40f51dd8b8216d28edc2a7060d476616a8244a3af1cc48eac757117e234c46851d3886218923f5c8af0fd5474606b80e32325473e038812302b5458e16a9162a39b22142eb51cb8e221cc28e4c8e110d7234c43548c185f60f2a40dc8c311811e8e3d180d090130f2c40d88088ecf1c6c2cf8766a38f07741e251c58cd243428e1c30f07420daa46ec8df11ba45223d5c7ab119a1e1a8e0c4f101dd46fe27e85baa343041c8d051bd80ae14f28b5c07103c245aa3f2c06b0f421f9406886c3047d46ee13887f181a245ec3f847ef91961fba8dcc2070c6608fa3f1c8bb0fc546de3ec878991761e220aec07102b946d60b381f6a36701a4068918b02a546c646f8808a35f03ac1e24791919a1e428d6c7830ecd223685e888ca357016c05951a98fc2469e46687f0a34b071c0d180d1013a468e3cd88cb0f1d4686045805101651dee41e80d10ef61e928cfc79f01a146761f8919b81a210fc3cf9199917620da8cbc3f50a9611128cac11b2311464e029807ea323024427580eea31f462c0685189a31203428c6c8bb0f6d462e3db88bb0f3d46263d090fb02991ece46587b2a2d303448b48784a30f0b84039832f0489461645087c4a3071ddc3ea518188da11d429b517f839e05323e0c8cd0f8120ce27a85be8eef232c419477389b201b40e980d10f361e7c3b98777109e20dc284859b087945f63e0917b919a1e728bcc7d503f145de08081f701a245d68b487d4833302340cc5173878a0b5c1f65171820e01fa0abc12302ad1ee63dc88a10fc945be3d988cb0f0945b63eb87e7919a1eaa3bcc7790fcd45ae1988156846b1f9c06887790f4508b6116802304690676046812b033945a6465879aa2cf035c06c83c4a2cb01cc1709163841a09128b0c07305c2083412348ad91ca1b7c3bfc77f1159457e85f872ea2bb009401c822aa2b71d943c1c8dd0f06233e4678756a2b310ac29b51578a0213328aac08d0339430627c85be877f1c4486043bd877e03a41de480781d60f023c0c781100d454e10b82190e1144961c89124a2a3159c8a7c67f0e8545362ca81ef0bad452e05384d2a2931c4489851478a4a451621285368efb23043be881f0795450e2928538a2671d5c2ec913311a14506393876d06aa1d1a89fd0f50075206e3c1881aa27b1c743b3513b83ea0f3289cc3cd064e44de40d880391be200a89ac0ed0b7944ce4698882a2631d343b347338e161cca897c149064d22e645c86fa90d321a446f87caa25b017c117512b90e2222c406512991be21a2893c77d100a0c9a42cc8df10b1449605381bea2471c8c2ab91218292153a88fc2dd0509447635984310999446e2b2876b0e85446635784950999445e3a687630dba237446f88a6a22b1cbc889c5d5110b23044618884a22308441078384a21f01bc886c10d00fd438e20090e2a217048c0a04c418cce19cc62051098ed61d2a883c141006a08c2882c38b0709440e06b80db0b6d440627c81e30b6d20464658810a1ff0e3c3af50fd907243ee45087b88c8b18ec3228708a1f30384073803aa1ef1d5c44888c311a943d610882130e1143ce03a87430e4a1132878c4fd01dd43be3928748a1db16742ec50eb80de01fa43ac8cb10e943a62b4874aa1cf142441988cb109d439616c86caa1c70244279849ca1c317843af50df8ede1d7a2dcc09107f6437a2dac5b901d616d286fc4bd09d6127286ec75707962344469881ca1b71c5c2ad8732a1b30e4c3af50d787221d7a86ac5710eae21a446f88cea1a7085414250d18e161cc430890cf917e223e469888ea19b1d5c3ff88af11ad432e35b875ea1931c1c37f81db03ba0d32863c06103854316287851701dd430e38587110e9a197c33186650d7243063988765217f22f485ec8df11b942ee0998196a1731c2c38b8732a16f149c294803aa16b1a9417b86e2a1671d44187839706d142c610a82db049942be2c6874f0b3614742b844b58d46164c25a50ad85ee1a9414950ab847a098a397c70b0e5d) (ReplayFast.packedGroup 6 0x36c2ff9294a627026c95c81f8a6230754191814ca45b0b1c103922ca61f03e402584ad013d4ace35692b2a61b06540cc81330b054c2e06b8306a61307840ac530782220c1a935c60724d54c162b585b6a60713bc2de5301806e049c094844d0c97192c3288708a5ff15ac2df52fd8a4a162297dc56906c14be620284030e1145f604382c922f91fc604382c906ce1fc297bc2d707b24bd2265c2ab09954bd60888308a5e7068c0fb52f189b620fa977c07103c203ba976c8af25d700d40a052e987be1d7a973c03f095a4b9603e9205a40a0272971c1e302bd4b86357869aa5bf45ac96ec02121d54b6e2fc8620a59f0f041e1838d259d4b662c68774a5af0b6418152d585b20c1a969c2cb233d4b461b382c90f7e1fbc968801504e54b461b381d102f14b3e18a8384a59b0f64965c2d706114b261d880eea58f0b5c0f29250a58b079487852c38d964b062ff869aa57f174c28452bd87e210f295dc6b1057149ce0f0807124e54ae63c887d6a56f13f494a52b589f21132878c2e521e14ace2fc869aa56317fc32f52afa44a1422956d1b703f14aae256809ca55338bc3178e3ca54f069c09d52a58ba607e2951c64108994a862c485bea53f036406b83c0855b0abc156875e87b70f6c1b0529d87b61d7a940c6af250147ae2e5854503f247ac0a7529b9056105294cc54b02a545e641f9178a52f4444115529585ca1b2a949d22303f1486e0a7921b02f54a461fc844ca51f0d8c1dd528d8c521132945d0f504654a2602a90eaa50f18bc942c3f1087d4a0e276844c8997132c05b42b58d620aca158c2b50eba0ac2940c22b04261a6a93fc6a1111549f617283c0a4f71abc3af5279806a08ca911d2230fb149de3d5807ca4a707840ae52498c3a08b2921c10b099202da919c6b1056d48b604d879704e148ae3c992238f5a04ea904c82507990ffe1ff83fd0e11481e0e9883ea3870b941e151b980a643aa8d6c8d1111217528d2c12323a205628cbc84d11a145fe091815886a3059c8bf434986921c041a8479f80e61e7a3b9c0850ee52b060418ac0a3271d348d647e5859e1f9289ec0f52349441e26f924884df021c13748df81fe142246dc08924852366166923291af01b48dc48d589c2465a469c119241123360419206877f1d341df48cb80be441a461c07524a522ee0e4922a9173136491648b58ea2470a457c05f045522963a6913c80fb019c03e45798e9e15e22bac74f0ae915c63a785708c271c343094179810a05e204fc083013d09c6043827082f702140bd417f810a05fa220c06d088110fe036843e8137020c04d44878112121a21ec06d087911160368444888701b4221417d810a05f211fc06b047d054e0348152829f01a40a7415180d205420a6c06902991216044848489130224244409d81060272050c083014112d628284b484e7021c139448b8112122a398c70b0e611d8e3a6876286d31d441b445778e9e15da2b9c74f0ae50dc63a8837086df1d441b7436d8ea20db21b5c75106d51cd638587348ecb1d343b247698e9a1da230ac70d0c29183e386860e8c231c3430848a380e2464a450c8c31171048646181209137230c44d485d91862172402c8c31009224646188909117234c45a484991a621223fdc8d30ff51f3646987cc90c722ec43147ad91761eb241fc8cb2445209e465883e904b209c412480f904e203a400c82710011fb641387ec8fa7209c3e9488991162222438c88b10e1217e445885e909b222c42647d191161f4244ec8af1139212e457884a912722bc44946fb91be1bea44bc8df112d206640c88a490ff206443f48679032219a42bc81910ad20c640c883090fb21f4451487b914221ea432c8a110c91f6e45087da8037233400d482b919a20aa3abc8db0ead234646c8756916b23443ab47a791ae1d5a3bac8d50ead1bee45a86fa82431e9c090401b8eea006a93ac36703a20b241d2517f823601a48bf526d838e49b28ecc07323b148063a792008ecf1d343b351518e4a454288fc08f223d1276048849c8177022c05d40b7811602da122c07304890936039824c849301cc124424780e6091a125c07304950a160478284a1a7023c869415f80e2057a05ac08b016902ce04580b28173022c05c415980e2056285dc08d2175065e0468196832b02340ca419b811a066a858c073216149ce17291c0a4e31acc3af526f82e607e20abc07102ad49b60428119034205e2935c60500751ffe45787fea4d31adc1c782b2a4cf1dbc932c38f2195480e35b84cc902b0744035832324051f1604287c48b43168c2d08815075547a602c8140889b01d422647c582fe1f14139481787160e0a3e2d1e90f890fae43e881687c70fac3ad83e2a4c7167c5934845903221123dfc8cb0f7d498604180f70522012404d525f857249760848308a4b702340ef9250a4b3049401d525781ae036c2df47f18fe209ca92ac055221d1e8627c866281a31e84068517180a201bc8b85253822213b407752518222489e27780ee80ff00ac011807e9583468c04f4ab7956e0e7456047b785b20c223d7c8a10f5d1e7e03380d100ce1e7c45d87b7244e0532927c3c903ed493604391b2a4971ddc3c2524980ce02243bd922ea48f1f0441a5245a3d607f2921c3f509154906088918aa47f20d4420c8cd1081462e04782d301dd20de068918b029d)) (q (ReplayFast.packedGroup 6 0x281c4cc876d21d2278c1e28a090b7a27e42cf8912925b0244047892d0e4a19e433a92b3140524b633c89610cca1f14147867514061ad42fb91ee924b1c943e2c76d0e891bce147838f0116023c95d8091011e51bc00f80310c1208c2147c28f125a26b44b089850e2e515449a83952706249438b870b127a51c4047808d117e22f4401888b0e9e1bcc64d8c8719160c941638207039e046c3e24935851e25844c2893d28aa037c069803113b12496a3089250b2224d24ecc2f5048a0c1c4d2cecb1fbe0c8c8144935a8b62692496c28f130a25843b6893b128e1d1433f89ab0122023c95989a9127a037c069801f00620c1c11782f5044a08f47c6428f92c224b43b7828f126a251e07080df0122023c37e872528f124d62b28746851f24b4a30828f12c2251c49a89d90122022c3578511099d2766045808d13a60264a2d89ef02ee372a4c4c67d0c4125361128614925b51844ef894d12c2516c49680e101ba02344ec85b71311277ea2d894d13b2277c2ce89e6929b25342cc89f313ff02440468586929b27fc4a64ec9a5aa0fb24ffc96128aa038406f80dd078a16f4489c08f011a3c9482c83a106ce244c0a48ec893e727fc4f5859f13e527fe2cd85a313fd263e1fa917a931305dc792493b81be24860188244923b4fd42eb428f92c224eca30828f1242516c4c781770122022c00f808f011a3c4c6e58099051a26249408f0c851f51544b0893b28c22474147945b12c90a3e38580df0116023c018808d0b2205dc18787511e26372c749828f0eae203c1b58323048a3c42a3ec5110bd951ee85e8764a8f31b2c34e54778d721d9272cce631cb2068c6d054758116023c15b82b10d6a511aa39c5630a6d51c6048808f0d5251be95989a8a8db39740d18d98a8d71c2c1d083bea8d31c5c3898998a8cf4b0c34c546581c20374048808d0b7a161a4b0c96106b925be112896ea8c71c2c8ea938292c32584a30c39128ad258606f8031048a515448e894d0eda23eca2d895112ca05dca30814912c151860468e8f047a45444ba545f9c8e364c0d18e48a25f1c8c897545d93de516e048808d25f951662c98774a8af022c04681bea8ab0374017815ea8a7239c44485d8a8a318e4384544f8f4e1dfc36e544d8f4e224c307544b856e512606f80d30611511e00f8031046151163a8888aa24f449c47154438d462342a20c3270f031e04464543f8e9e222aa1ec88f11161bc4308543b8ef610f2a1cc2db042a091aa1bd21f286b45bc0a6543385aa50a2a18c05d016d50be10d821d0e1150b643588830bad50ae04382bf0f4550a61068246a84f4e5c1c980b4a84b16f4a11c0d70a3150860888518a83f18cc221541d823620daa0dc08909c220faa0cc2611fed505e02c941582120a7c05b541383ba0dec0ca54118e321d92261c4c30ebd503e1698306a81b0b4c14e940b841e0a12a04c6a12771237646e88bca19f19cc30a90cf0e61501e25284a11b49501617b90dca8071b7ca00c77f11894c7e98f843ca7ff36b40b58d92a7fb47242b953fb8d3a1abc24e4ef190ce1e32777ceef1de218b475f53f9807e129404e53f78ade12120bcc1cf023605e29fac88911a14fce026813aa7e3023c16e80eea7df438c9f6c6af0d2d4fae2dc8da8a7d30b8412253e7822e046c6ca53e58262455241bc069106d4f8e145820723f14f8603193df8c3a08c29eec06300754f6e102828d23f14f6630093d78e521c229eac301071e1adc05482b6a7a70afc102828904e14f46273862b087d4f3e0ed812b02bd463e0e4918f02a14f360ee837b05ba0eea9e5c37b223d4f261ca93c784d60dfa155c2ab0617042405b43058616036418253c5875a0c541bf53c38162070a9e0c6790cea2e629dfc2d707894eee9dd83eca77b0e541f353bba58e17b29dcc5f10c214ede2eb93b59112239a9d9c76d0ebd4ec60928194a75f109429f53ad8d42233a9d5c7030c414ea613e8dc8a74f0b741e153a58a4a14da9d1c4fd0d954e860858518a73f1ad43af539d87264e6e358875ea7331e9c3bf86e2a72f042c05b53958b1a175a9c9c5630a714e462d18578a71f149429e538d87360db29c5c6a30ee94e0638885f9092a160c9c08694a71310ac29f53878ede17929c2c711270719e439853818d7216643b1537f84fa44129bec5990b094dee05484cea6f317e434a5377872a0e029bac4950b054dce44185d4a6e3062c2c2536f8da61d8a9b6c59d0ae94dae4638732a6d31be41b753678e221cca9b2c42709a54d8e16e83c0a6c320ac428535f83ea176a9aec5050d4612da9adc40d0c1d4d6609f853ca6af17f42fd803aa673165499c53558a4a160a9a9c18b26a314942c2534f903e0f329a6c2f7052d4d2e1c5875ea693158c8ac534784fa1a5a9a2c8710aed4d0e1c4875ea6834754397533f84fa0dfa437c84b10dd4cee044808326754cf68ea8732a677141425b5339810a020c99bc1f3035d4cd6900886d10361cca1b8c30f07420dc28e3c2dd06f6471a999c02104554cc6892839101de022c0df52b983ee4ae404d532f80ba02d21d5c36707554cb602f8230a6571e4441a532980d2152c46a90fd02a54c9e0d4809a874b0b0c1e483a4a64b17fc34a532385860f243d183eb07494c86022843f263f492c03e531d80a202d298dc1db0256065298cc6b709a14c5e2be90baa62b) (q (ReplayFast.packedGroup 6 0x54fe383834ea2df45bc03e444187e21102a9ec10b01715156103945498f71c7c38a871b18f554ee08885e6aa7324f436f54878266521a878c06f020e43c298ec107263954de14e861d2a6b083c117553383be4ec2a98c0f909ba2b02a97c6030075457e388915f0ec554b61f984a1090954ae1e283c307120e12a7ec1330b0245527c8cf9104aa53f2a94c4f50afe16ea8b5c12b22d5549e357860509261a52a92ca95044a2aba1a3c09100e20d1c19f91530e12102401d55238cba19641a3815eaa4309f4159551f8d761d94471880511360c9437b8636aa3b1bf438191532a370b54123551980ba02ca9b0c41126c21422a8bc08500da150c0e9877b2579051e1f884d9095a012c9878ac10f26051c8cc843caa2b1a9c3074f138e2617c47898730aa27209c243536b83524daaa88c6a10db942fe3b190bf0e65543e9748360aa1b1774982550b8afe065aa84c1c9020220da2f1c5e30ebd541e8fc87f728554ae60d480f52571208e4448822aa0b1bfc3838352aa07075ca80c54b029d53fe8a185b8a6d70a4404d485f8e2a153442f936aa9fb09447d554f9835253e2a7dc087040e006aa7cc0f501394a9e02392a6a9ef10349c754f58dfe14e2a6dc04701ea536aa79c62129e31c0c29e54ef8bee1882a76c8c50e6953ae4208486a9d352dc974c3e125d118d635d8634a9cf1aec1ce9410a9cb1c5439954e391ba472aa70c5370a4a16faa6fc169039207f2a6ec839233243ec8cf800f029d357e2fb86229a93357c6a4513d810a44f2330c8410fc1197633086fd0cb93d960e48f029db33b640b38f64a9b706a491554d98e221d8aa6bc4950d2952f635b80b109a552ee1cd9148a83b0e341e04cff87ea121265ec1cf283932ee65d8cd11972068c6674cbb997632f40d38cfe997706a40d08cbaa45748ac04e5321871a52f24a6c6a9129927de0e4883e93b716348c9491d8d4224724c5c56713151f1639383550f89262e99089f71316140403a806f08fe23dc00e802b200e09444ed94baa64327dc03794cd1b0d3ab62a38eac9fc30fc49904f919f22096c7f0498785f6261aa6ac24f04a23572a69c3f1082153461f88ea6a99f0e541a954bb80e201bc84aceb71a5e059c7a3500780e601c40378d451d833b040b38f5293ef257447b855712d126460b58eac931753342b38073003a00ac4c589b51322404412c8251214a3f4c4edc681046126462b3898b00e2276c77a899113ed3a9e3c38d1b905610424fbc9b500e201cc76180e504aa4bd4769499180e601c44ed8ec30ace262ca67876d06aa26444f0c725229d26464f08557132208f44fb49e1a97623f24edc567131626d4a67807500e6151c0b5900713b61db41aa88fd047a454448449db80ea262c2a390950ace26d40398075200e039412a92f5207d26d603a807100de361c67c85471af1262e2b3806f1316361c038806f19f224040b48d1a9317159ca6794d100ea01cc4da8355131608f44f087250cfe4ac24dac9db136a534c480807103ea3a9aa69c567136a276c48081f502d63e0aa68c07100e601bc8088d471d8605ac48054cf8ace5334038807500e641d483990671dc23fd42a394cf0e4a1c9c4f0823d1315533e83a807520ce01c4770854701ca1d1c3b689b525ea0bec81a54cd81ce038c2de54cb9ad205a467754c982c233ba731ce6302ce05b47264e639cc6058c751509d847e1ee40a9509b82ce3dba73fcd6b1dc2058c73f5017a1364054803862b202d426ea64909b0c5a4272a64c62f0c6642a2a63d0670c6641f2a62c6bb0ec5530e1ce88a529830f2ca5fc82511d1357e1278d5ea7870e4c9e154bd831606f2a53d4a7224552ee11e8908a973344412b8d12a96f039406a8308a96b09641308f4ca9670e241f454b182ce3d9aa57c25504a23e9aa56c07500e652ae2fb865ea953095481654a790b22202a52d0eb00460912a51c78b107210f4004807ca9431a443498658874b072c1d25139839e074489c549f8e061c1c10f549d8262049c0de549b87160e02a4cc1db02b1525e4168842a92b1924a1454939ec209547ab54918d8e523e2ff8658a91b0a84183548b898a52261fd849c81ef0b1407b919ea90f15f48aa5485a2a60912a41c38d0ebd52062b7817ea8ff073c08d8152a8e31024384546f81aa034c1fd8061007551a62bf90e2a8ab0b1c11f53f58a6a11fa9e2c1b327614b0621b805f0c494a0e0fa934f0e694a061c981bf038604948aa517b87124f1287fc073048e00c40774f13917e223c307486990d206ba786c76f21fd326e23e92830901322e2b3914494031c4439749f98eba27ce0df81bd00b202da4f3c49509a126262fb898893bf17e413b869693b31e9c42584ba933716342ce8570932b164c8cb84b4930b0e4c35b80b1056d24d602e80ba9227024404792c0851f0a3c4a38961051e1db42b387468de70ba436f428f8122023c14792b30d050a3e49a94690de60a3c1c789130e6222fc44780910116023c95986b10d36280415c85ef0d42088430849138de6037c0188245051e0e3c4b08091011e24b495989130d422652489c9130122022c04792b30d62265415b82b905d2088436f9409127b224445549138122023c35c8912926b1bcc06f8031048a2584503899b125b08f47fb49138d621a62379c679125a1994379896128aa038406f80dd0cde) (ReplayFast.packedGroup 6 0x14f2b40c4f50b7959fe29b8759275559f6b3d8b8d0b362e0ab3dc59f0b3a2de2b3cd677146215645bd56778ab615545165675871a06f28eac70b23a959ce2c9858d16d959c61c08383011e59b2b37c08d011e0e0a53fca7f0aae311ab36c31b063a00eaaafc5932abd59ae39996698e2e1c545d75667a4720fa2b32c40b0075598e2828593235959862cd9373215d597e2ad8a76a32b01a48ca565d8cf61d22b2dc76d22a159662cf85552baa5362b2bc55b14d9595635d9116aca71bfc2978742aca353043b2564f8b465362b26d4032395592e35d866d0db94f1e18a93c6ab6b1accada56498d66520ab23c59f0aaa457ab22d0f50455576628e95d8ac8742b43ff882107955906445881d07a558fe35c86de896f141404c84b6a29b167c8a6563d90da2174891563b80b202ca0d6c1ef035956062ca9580ac731aa478956378a3a15c2621c59d188558d62c9858d186558ce1ce8766ac63131429f562f8e52180c384562d8b4616746274ae595ca31842c88aea95cb16342ca8ae4ac572dbc2c78b84ab2702b4ac95629836614f2b13d627155a16445c256278b1a1654555533d8e164cf2604cc091816163c60b4c098b1a164c6044c37986e163c62e4c498e221c5462456258e261c5462c53418e164d02b11c0eb032d5886382837eac3f0c541db837e95b7587c56d859315d5587e2cb859518715876b0e85930b2a2b62b0ecc370b2e2b9ab0dcc710b2630fab0cd61916de165c55656198b261654553561796e2165c55756158a4a4dde031805f0a7945268a4817526ed584e18a87270e111df63be8730ac23444c500560f862a0e1ab06c6a91115577eaef872eac17168c6255609a15e2e0ab03c59b18a958166d3854b1b5d580e2cf8762912f225c45e51c58be21c4c8e25601862a57fe394834eabfb20948f955fb8b021c22afcc1f303da28c2a38c40728e157de1c493b2abeb0e2418a83ad07010a668668298a66f016c05a43cf8fa620940f9838b220a0dfc0ba8395266e0f3c04982e9056d57ce08580b4abe314b40c98584abdf1a9c78955ed88ee015c23f5209a41223a2af5c31507720dfaaf4c7110e3231daaf3d1052bcb0dfc0ee8196abc743dc30855e1815e0adaaefc8bf10d642baaeec1f303da2a0aaedc091216e14dc29c83fb027a00eaaecc5a30ae1575e38d85a3232557569da85d4aad3024401d81412ad1296e52d8accaba703ac1e15259812214dc29c83fb24b1310e2cf8c42aba310cc9ac55cf871e4ecaae6c53d2b9704940a055c98e161c345cc55c7873a4d3aa8bc7152a2d571616e95c383ba0f02411c82307a54dce4359372ab5f1a84ad755c1806a4552adfc51301dd56f63b5875eab771c741ce8764ab7310241fd8620ab6f19b4a62958dab1a238aadac427131156ce0ed812b032d56c633986deab131d34ac455af8ce64752ad6c67b0bee569aa77c67b29dd531638c94c4ab5755c436f95a9849e18daad3c7250cb156968758478989b168c62655a3a2522202ad0c0250461567e18082ba910b221439a559d91ba1ccaacdc7151705566633f865aab2f039401d559580c6134aac9c42909a54d3e9a790b8ab2310d4ac7c2290c49563640d91caa8231aeca08558b886a134aac4c88b117e472a8c7c069231d561e317915eab0b1d3444588bf1401560e350875694b707bc52d558183e606b2abfc1f5141955f623784570cb955ee35d946aaaf31d34388933ca3ab475439a55778e221c5c5a355178aaa4cf2941c55b25054c4e07a9312a7031abc9c051eb839a47aa8bec1d122f91fc60e887f0a96b1394a8b4f138cd23c4a9b5c10126d518d638c8634a94703fca515493a96a524a07bc08301ed24b6338892ca4df03ec937542589de5092994c1d726510eae16483aaa60313ec980510781fe441a878c08b21e154863589520a54f046495354fb80d653eaa40c1d32901507e273941ea55703e49555327808e4c9a9c8c51d27214db62c6936ca6771a8c99d52e781f24b9a137c2c904dd55d6271848a91b7137c46d48d78596235a46ac06d11a9234e0b688d2919b00fc46643bf8e160efa876c58d21d9553610b954caa6f018ca9b552d89ae54b2a94c1df2a5155ce0ef950aa9f3011ca7c49df8d62277aa4cc12b293155c63339408aadf0e74452556d83ca470aa13c10b284d132e08584caa5bf043496f50e98ed643a286dc70b21b54de63569378a90f077ca43551d8c7a547298bc1df262d434e16d90d2aad716342c989c6aad30fec29e55678316161aab2c5850e0e0e12ab1c4fd2ac30b7c077555f8a0a17524a0c6b10d5a2502aaec5630bc9556e3368730aab308341225557862a0d2a3fec7590a6e1bfc3a34295852a1ac417a89388ff314dc37f8742852b1d6434f829512f21ac435687f9127225b43fe82250cea22449dc915112e51fe634f8083010e555a14ac6790d3e02140448083010e555435886ad0d5e24e44b68959044a0a543fe87f91002206c448912911661cbc4a686110dc6154c20684a90dea15dc9d28962aaaf1ac4356893912da089414a55558e2a257aaa9c66b044a1aa49dc555185aa092a132c66b044a1aa413293b9111e1fa2aa7c035004208c23cdc79b0006004c98f554d86560922aa5c20d0491552624e92b2aa8f1a8430755458e0a197aaa1c5f90d5a188a9fdd3fb0d2d550637194010e69)))) (q (q (ReplayFast.packedGroup 6 0x2eae5d58bb8a14f429c69394af1f1d5ce61a79737825e1c22b96c5f90d36482c311571b862e5cdab8bc07301ca5c5a921c05d2485429eb96971a863f0c7c34b508ba14e422c3b090a4ae6f0c6401d50bf85c6091a5f5c711217d2ee65f583a117715cd67f98fbd04a235a2b99c1e107815cc67fa90352e5f09546b5572d84b6093c69d572b9ada40dc12a8ff6ae5342dc01d813d0a715c9e2cc958cae4b02c426757238e0e0d2ab90c39b073a2e8ab8fca2f0b4628b253cc39b06d129461cb8a5094db29b453c85a314dd2a06540971d8b3629dab8dcfdf295e35523cdc06d0f352eae1ce839b17555c4e0f18348ae1706142c457098e4e47baa56c12702521c22a4ec67b0e4a197a8f7c31906951ceeb848fdf04b2355218fc6b10bf21cec31182270c42018c34d83fb063e02441c9970b23de1d7c3b897130bf21c94a568709293a00eab89c31f0d6217e434d873b0c42188c03182272e160fec8f784f701221b2c07280e900760624b8954c385f6530ab85c3fb09ee02441c9849d2916261416c830901aa00ec9e18125037d1cee358970b063e1ac41c9861d0e7653bc3b8875e8e7717e4358869b09ee1b2c1148227063e17e4358869b09ee024407280e905b21cec24d803b031214b4b89c5bd0b091cee35889850bf21a6c24e84070d620e4c15b861d0e764a02ad2c39b28211cee39d875ea5031dc4156431f8bf21ac434d84f7012200b41c9875f2e16089c1149281063e569431083fb093a5c6c39486c9295a5c4ab8dc62107f613dc24e91ef01221b2c072803b031216142ef95daab4b1ac42fc869b09ee5c2c30e95a513121b2ab8cc58f2bad327e64f9398ae2f01c407183c106915c4e1c9803b2e260624b8ac0a5037d5c4e07781850b6600ecb88c52d0b095c1e39891cb2b35569635885f90d3613dc1c9875f2e16187401692810452089c07280d90d925694b83849cae1f0d84b43570d8e263162ad2c091093600ec0c4852d0b0a177c2f0844d2b49589639891cb2c494a060588985092a0b6418480d725015c2e1c982b9056602943db51ef89ee024437f852d00760394a5686ca863f0e4c35885f90d3600b4ade822704520c7c8f7570984ae098469d431f89ee0244b84849b063e14b401d80e50cfa1b2a18fc49b0bf25c2c31f8709293a0c7ab85c4f701221b2c072803b0e565274384570989ee17e424e8037080e0c7c384863f0e555c0611e8b34aacb1a8ca31402d872617e4358827d0d2e00b4b80818b2aca0e0c17281e5259d5c06b84802d0bf21ac413e86970d3613dcb80849d080e0fec31083930ebe1dc439dc73b0a6d5c26b8086b10bf209f434d869709ee12741fd9707880e51cab82c2fb16cd5c0601685f90d6209f434d80910d2e0e4c0589591130a124c15c82d9044e0c2406a803b030e06faac6d58d29b159263f787d4ac531ac439694cd8ee24d2a016c5f90d6209f434b869b01225c0ca66802d04fa17e4358869b0d2e13dcb8096490e020244ac88985092659b4872867d295900b613e85f90d621a6c34b84f72e02592438383930122127401683fb25920e0c0c180ef05fe58a415b52c9875e4b22a66d7010726062cab28383299a4b12b81c6b11e1959260488393220a0dfc0c1818b075e03bc016849d2c920f744c257018726029418082b6adff016c05b56fd89f211fab7dc673073a0efab7cc47f2bda43aab7bcb770b1e2e32b7ac18b0b115bce37f8536ade340cc83886d720f15bbe29396ed883e14dab75c0d901ae0f0a2a7c71b0a9d44862d19120add30b5c1e156e7873a0f2a890c51d22415abeb5788ceadcb52fc3b256e390822142b70c7250ed615a48a753fd8e36168c28e93fd0ec551f63b5856928f95b7e38d915a8a1b145428680eeadbb2a0c2ac8c4aaa5f15542ad8a70aa2f1c2ca8b53c9a7920f2aa67c6012a5d153e42c90bd0a3a168c2a791310286533a8a4c5a322915b6e2ac8a88adb3107c29e5149917e22f443590bd229215cab65d6cb24015b5e2b5967cab3b1c44ace489391261842b6ac2f7216a17441e95657881a14fa99ac555266956be2aa9656aa0f4784284477d8ce61df2a76c8270f1d224e44994eca1570afca8348958e1a56ba3f6c8950fda42aaa3dd47b114d5b4e068887b0b555b4638d851d0b464ff489856cf815a070ab66c8912ae15b2e0ba81bca76f4edc898542d8b1a155ca1690aead930bec33a86dead8f20748f952638b3a498a536c59d0b3e29b2b62d6bd0795099611e8264ad8708f431b56c189ea16daadfc50b2b7d5afe0c592fcac7b14742cd963d24014be697c844ca90b0b8ca4256bd8efe208299ac71526695aee097815aa94f529c2ea51578906455aabcc70b2af14dce2c693730ae15ae60fa95fd0ead5ade17a86e2ad6b0bd436f56b385ea5502b58c7e710695abe8948572ad5b167ca6256ab80ba0702b54c51d0b36448ab53c32f06fd5a96b408588a74f0e149d38380ad470bdc36f56a185ea5a7e17d8b14ad3b222c4708762ad3714042cc85d4ad33233c85e94d8ad2f0b8c1225113a2261cca9ebc5f727ad1df617b877cab171acc056958aad2b1c743b2429385ea0a4aa8fc71d2a3d5a4e17983caad2313bc24684ccad1f02340139670ad1b427c7c285cd21495a2eb36837ead0b1634b4256898e221c5c3898bdaad0f05641a45685a402166c9b95683827a) (q (ReplayFast.packedGroup 6 0x1dbcc09436b861e0daac0cd18b22f60d72c0bc1df03295df60f1815c92bb2574bbe8cd6b02b0384a2d85beb027158c2f65811810e02146e45223822e07240b081a9008e488c0fe524583924912c07c1c9301a4916922814cb01b05846d058098ede6022c05cfed0646414ac04c46708d617b23ccc8310f312ba602a823104561ad43104acf87261ac4ade4a1595d228540fa8aceb00f28c4516859f147160163b585eca54b040c9525803842a0b6c1225801849603a40ae57ff821a477abfec4f308021132a60d41105f65302bfdd7fb03ea07cc50857fb94aa07bc5644aed95da308c53081ef15a52bb6bfd8aed03da2a22bfdc1f503e62862bfcc2d924624392bfbc4e909ba17524a4c6ad12915fd627486c4afe712542c457f185c6092a9cac59b27295fbe0318232afdb4544215875929dd5fae27a849c90ef16ac0bd87c110ed4ece35793b297fb2ff41d08bceafd342dc29b57e78b520342bf2c3b507c55f8e44e88e4aae3126c2c1488da8222234ab857e18caa11f2befc70b0b2e5622beec06320354e8626093a0a6df220c470936f0ba95f6e2b78f10afb318cc3169068a24f1c7489388a4afaf1abca4157d58366065abe9d15304915de60208119034203ec0bd977900f95f46aa6844d25f200e419b8248af9f075c2a29748af9b139495e57cb89b2151c95e5227821e01bc0f29226a7df10049f785ff08995efe26f83f508794b9608c81c702f54a6625392e4843b0a1410e8694a4ef172c0e6926e9c9704acab9497f808249da4bbc1d7253125c608584eb098202d4012849c92bb05b40b38e4a929317e434b48f782ce3ada46ec8dd12d201d4039807111ee154cbdf895d29ca22f485e897f0b3e1d9c5f583950d7225dc4a483530e0a198ca62897092ef25a407380e30b7a23dcbdf895d12fe154ca7288bd217a25dcbdf83210e5a0d724bbc0730b3e25dc3b357c18bfe4d1abdcc71b224e1d9a4c5d7b9131526d63bc823e91ef23dc4bf49958d4626524bbd7c11fe923de4b480e701c616f4be5898b12ba26d44bb855500e23bdc47b81671f055f2e4b4859f12b95f26a5f9742af8f41943178ff2af8b164c445509b9dc2426c6b557c3a0ba18cc829558783163dd61c683809eab109429e4ec382ee48026a3c30f064923764b4895d01ce038c03a807100de16f44bf859f11ba3bb46bc88f702ce3dd246ec96912ba25fc2cf80e701c616f4bdf855511ba25a44ae897f0b3e01cc03880e701c616f4761806f1a8e23dc0b38f5491bb01d4039958712e21ca446e86650cba1ae45f548dd92921cb446e835d2f81561e3199586af8301c41918ee0af7f25a44bb895d1316167c4bf57bd81f607dcbddd1b700f95ee6487859f12015ede071802926861d7c1c88194af6b202c1b45401a8021cc2bd9c16302c23472bd8c07300e21c1437e834eaf5f34ec3198d64af5b11a429e57ab861e0e5c192533f87164cfaa4ec5f700ea01cca4e55ab8be21a8447088e311ca223c44d877f2b555ea69a3827d2c415e9e33c82f50d4a59329a3c6b1268d5e962158988af47195485f536b808e4daa1d5c1d10755528e0b094a2af4302c498c568f803e5a3abcfc76f0bd5564635b9590af3b1acc8e950f183ca43c2a90c38b2a41279e35789e6a64f03d4993533b8b264ceabb3c6b52ecd2fee3a68bfa828f01a40a3491d8e1a24728c4c069231144e60e39138a647072c99154dd80d25372a51c1c92e914c7e0b394a321f622ec00b8005263d5e6e02a913eac1b1c34b0657998baa4ed4898543d8e1a50f2bcbc30105fe03babcac58f0ee95e4e2b185e8aa231ae4a885791881a51ca73ec1f30b2a175a500ce7d1ad2058c76f48dd91ba2802bc7c59d1149567e052959eaf1b1a5c8698662af17022c04884d0af130234048858886670ccc3845787811a022c0dd57858dfe1c0409a5783871a023404780dd01be4b3cb475673820e02dab15d6732c555e062fd84230c415dfe0dd80d7016d565e06f9596aefb05b40b08cecaef71c1437e834caef31f043c357778ca61c22bbac39103855dce1cd8a3aaee307941e0576f8e52197a5dcc729216e2ee2bb6c5932a2d5dae292852922a95da69b181dd037d5ceeb9d803aaecf17f4113862298530c648aa4bdd97ba30a2bb2cfe904a23582b86c03b030e59c263dcc7b2e195d8e2cf91aca9930ce43844e639cc63454a648cd8acc31634b3057618ea22d625fdc74f0ea22feabafc4230a4e14f2baec7611f6d5d6e046808f07095d663ad81c2ab830e6cb495585ab820a1280dc0912b093e962dd95291c3307941c04ded9bda406c70c828d1f6137b66f68289052238326f6cded05163e92582c39d07362c12babc39b06d55d569818586aea7034c06f8302ae230624b88575185a60b6434b574fab16482ab96c5f90c465cb40318620a557012c955574d83ba4552999c035266556161fd803aa6131c2cac24e67a612399c66f81671ca13e062e587610b923e02ba5c00f107d5d2608b814ea613346467b816d1d4934660b081631a31101e203849c98c30d3c984834a863f17e418f4c47ac5a311c2cf8c60ae8f35a481982551fe55d161708246997b06040de4c058a9632f25eecc05072e2f72ba1c39b07995d0624d9378ae7f415c83a876120f15cf60c28584ae7704f40c39674a8831c44a209366a95f1ca45dcd71b0e11) (ReplayFast.packedGroup 6 0xf6e39f83da99e701a40368cf29f8b532c7e484dd1f89532e26c84e71fa1528e2e681faa92f019c07e82bf01a1503e3ae81bea80300e4018802b00460e34b4553db841a4cb2976c59d29b1445638a859b22294a9e0d4804701ea026c35594f8a527045c0e49292a4c30fcc24394970825488e0289672a423016c9cb51758d0624548274edf80c214da1b4c3a1061e0da272fd5fb070933c638b938299d7397c6758cf09da31acc3134ec7824a04a42c24e958cce1aec38c91169cbf06a46784c27835206846e34be98dfe5c8a5dbcc2717d20e845db4e578a8e528a6bfc1cb02061e92404d0b3072e20226bdcd7b1f8240dc1278ff69af735ec12e82531fbd35ee7d382571f1d354e6a98d9a9aef4ac43654d539cae068c72f4cf19bbe06846e54ceb834e3c1a48ac679122928661128b989243500437149179682089457749158cea19bc63b452f924203ba261c2551c0107fe021807c83571dbc1e385c1012603d4c0481ab0a5e14d42f685e91d2a07fc5088915072239443af84c3143223dc48b83d9141e49843ca825b04ba1f6c0fd81c91aed245e07a98090a5e14d474a81ff035624543b783910ebe17a40498e510986286447b80490bda518403083c70b820fa420d8465122e33ac143809b0f2a1f6c0fd81cb039233c2675c11119d60c1a48bc167122d33ae07282d905a65ca4303869c94331dbca3083910c3e28641f482a9045928663b785ed0bd21ac430f97ef0056084c1078517258a1a7248ad8090a5e14d474a81ff03560f1c2e08915050e3c3435a8a19119623da50cc0f50092026c3c787950fde1f6c0fd81c50196072c0e381c90fba04949d8836327b628640b98ec706f63b9a50cccf1282633aa48ad8090a5e14d474a81ff122a286447b4a11a99605cc0b38ede922b1dbc29785350bda11942e083c7301206ac29785350ede17b42f48e9503fe28440248915051a04446bd816702d2503c6a94d7b922e503c675491782e6097c77c491581ea245448b809b258e1e543ed81fb0396072467881731dcd28460ff8e950ede14bc29a85ed3012283c5088a1911ee096c12e8d7788ca33ea50cc52f00c24bb2508c0f5301214bc29a8e9503fe01840d583c70b8207240fd87d70f22498497688f6941f283c0b981671da1283e5088cec91ef283c0b988f6942305a46ae4a0f9a5e05a467349f78496091c19b9152920b00fc04d48ed8236053a0ffc8ed078e17040d580f503fe1f643c48e950ede14bc29a85ed3012024c041842b08ca113ca2f85c1078e07fc3ec886313ee46643ea876f0bd2283c72881df28c217044fb876f0bda28444838905218a0af450c86790ac1286667b8d771afe072426f883e942319cc33385611aee60746bf4a0f8cea284a4fbccfb1b1260546bd48ed8ede14bc29a85e90bda16e40d580930afe39445088a190e3612f450785b301220f1c2e080f503fe1f643c487d51d2a1664c0488ec91df52b40a048ed91da23bc28080f5010610ac23290c528be284c15e86a70cea445c35f89f719f53c8687a932c9d37046c0bd4e998d9209fc34b4e958a5e1dbc29a8e93a43217a2748d25701dd39461c881be99b750bc142452fb0121dbc66d852f02de158c2f685e91a16399a261c4c31af313d42bf94889ae707741bd930c99c735e42b78d728a5f03d4c0481ab01265dd466d85c1078e488c728876f03fe1f643d692a70ac617b42f4852f1a16338a728c5c1078e03d466d81ab02da07fc3ec878928bd336e3b78cdb3025391e27a948899b71dbcc0481ab01265dd466d803f2f260f1c66f876f0bba342c2978e511c8e05cc0e397bc99bf07240b397bc99b75e4c2ee8d0b19be113c66d4e5b87ea15bc2454cdf99be33340b485471421342e2ee81e30a7214a40ac4d05842a190c1234d038ad6065a667d42f223d1f7672d8d0b02ce3a62297c5e9262e14e21d3c2c322e906aea6f875d30361dbc29781a33012333c0d583e907da48441d38ce31d2211941308e9a874f14bc030819f2b9506ae2e083c701ea602429780610a6a1f74667981b29be1d7434f876f0bd213bc0d581a3033e020c088841b089e0e9ca2f878b2b960f1c3ed81fd0396340c1ec8e949a073c8474943a7874e572c68347dd833e572cc1043a78ede17a42e083a707b2572c68143a7878e1f741d395332216338a1d3c3632d1e0e9c07181df2ce11f766828cf1025605021d3c11109de48ec0e581fd0fb21f743ed886307d60e9c15e82cd24a201c467443a780da166406883a709be139c3a6981f0ac21c2cb4c581f9a1633dc7258d7e999f606c297853500c2067cc0483c70b82572c66758158a8e1572667c1c9028601840d180f53042333c0fe87d90f12218ca2f855d0a8e113c68354dfb0361dbc29785350bd201840d1819f01ea60241e385c1268654cc3af9821089e6054667981f29be1f643c4886328be15742a38d06b02b067c8854f2183c60f1c3ed81fd0396055c79081e307666054977581f878e60840d1819f01ea338ca2f878b0fb607f40e5981f1d2560860d1819f0282048c72d8cceb03f0f5474ad10b1d2960761fa84df087d517e01f807c9cb705cc0b48ce2999f03d46858e99007e07240b397bb03f914be9c980f5301206a40d1819f01261dbc1e385c10a5e14a42f49317199e396c01f817300fa1e2c3ed94df03fa517c0e28158b037))) (q (ReplayFast.packedGroup 6 0x2c365db8c03072e2f6a585cbd7184a0e5c6004b05960a2ed41d08be6960b0e741cd8ba694c32edc1ce839b175129465288b0716160e8458e4a51960a2c241cb8b0c948f28f45288a60947b28f45234bdd9eda34540b58ea297572eac5ee4e83a1722f5a5f2cbb307422f92724c16b02e205cc7244db981f646d2662c38b19890a26741828d051236e2741cdb505163ac272ece5d1d06129c6d54e5d895a12846d44e5589f65e8c32a80390899386e0e4854702a137ce08b918893df021c4f74de7a34e09ba6edd4eb10a135c619088d69adb13ec2264d49a87250cc15c4d41906e537469ec017087934e669c8fc11fee09446b64d399a7209641298d269a733e3c12f8d3a998b44140ee837e8987130c69c8cc504ae330269cc25904c237ca261ce1b0986332a69bc73b2e5528f6bb98a3c9a6b524ca5c8d1c9a53094c12c8d349a43348479b82591a1d348612f82531a212e961cd839d174934062dd946501dd30560988194935b352469089ad1a02352469089ad1a492fe65fc8bcb072e3052690cd4904ba097c1298d389a03095c690482383ea208c2eb4ce387364372504c44f0c41281e28285da940b0244047808d070e1c1c2c440278cf2009a4f1c6b313c527ae21593ab28e5278e218978a939b158c9c449c98e22456a4d4c9a9139a16344e449a98b1e164c4f540279352009c070803313c61132501c08b011e1d643ad82b893df0b248c449e3aea645424e8c3892eb527062c7945c8ef71ac44894745a25615da297c03308990a3e38087050cb102563529404804f025406f80d31352009c3a2828f06070c24a3a428f851e009c06980df0606097c13080670122022c040801f011e00c4046822b0a5e3e9c7d68f0b1f56379c7ce8247066a0cbc26f83f501e618a47588fa9087e073c164877a8e8b0a3c393875b0e8926fea368e54928f376478081a71cb91d1633285670e850a3e0138357051d14be06f80d3003e00c4181822b13590a3e332828f128e1d12147c0e101be0244047875928cd009e33287c5004e2584492828e804f009c06e80e101a6037c33287c50a5e023c0468d232a561c1449d8d56935b0964130825f1f19263e26f898e93571ad478649a9b09e338a4ccc3152eb525d6047808d062a44124b7c1a71bb5250e4f78943197e0a24662494385160a346924095b09e025249dc7012a89242e6cc860d1b49025604a823381a6007c8754095812a24ec06f80dd0cca08cc4858a07141226ac3e283c113820e6c06f801f0062091c1188d3d04a634a2485c233012a24ec4d686650c5e19ac06f80dd0062280c50289a90f8a0f044df839b048e34f2119c095127626b406f801f011e00c40468315220a08cc4ba862f0cd6250c4b782471a41025649d89ad01ba00bc00f8031012a18bc4cc890b02be08c44f1814904a6339a4a2c3a12325025606f80e10d96037c018824d0122350426f808b19820234680808f1a6e01b406e8d4b0c561a6434e86b10d5e1c144a289d12a5635c404c809522fa34f24f1c62f13c535c60468d0101ba00bc08d815f19d1355e07080df0122023ca3c493b81be0374047808d1276355c38087292a55355e332948f0cca4ac449d80df00625a3cc3280e101be0244047866525861d643a28ce29a9f068c0fc493b9276338a6a6d199087d254641e8d7e927719944a8872512764ac24a8c08d011e583c33287c51a9a260c4a8839b12ad353600f8031046234a406f80d304ba0c246ab4d23811e02346834817811e023440b4d0787120e0a46ac8d5248e5202671c675140527be6618d23052235324d6c66530c2338c6b289ef135a5e2407080dd0b7d26b606f80dd011e023437f87030e0e197cc31808d1a0e023c6a78d71070e26b2c32c0df01ba023c0469863865e54aa4f7c08d1a0e02444f749ad86ce26b2ba9c7591225338e04580df01a6007c04780310cca338c3e282311a565d4cc2fc30905615d4eba9825d1ab1338e06f8031048a34fc00f985e93df161c67189eeb0c3037c00f8031048e34fcc2fc253046234aac2ec567275d616e3598620a9e310c4a78979cb0b300dc29598578b12605c2c158558716064c13c968a832700ec0c99670b0a712342d88582b0a317e401b827d063a4d1c959910509ee064c24e584f811e0244959558f8d6a10dcac7584d84fa0e2ca90984b8572612608480b4b08f17f4113979cadcb0e6cb729742b08b50e4a8e8696b087165444555b18d4256c2c20c48f099960fe1728696b07b13dc94a583b950e141453558398b324dd2c1bcb8f306b089457d50cf8d42433ac19c77710c160c60c595f4b05f1ae49a3524ba4965efac16c27d22f560ae2e08518b0531ddc414581f88fa11fcc0f982789924cbac12c5f12899608e07f921eb04307942f451278742449ac0fc10b020e11fa540c04d29a529b65368a811511606e38e874d0742456ac04c6b12fdf17fc34b422f84fa0a0c11756c38e425b0a86ec75121b95dd6a56803aae470d2c1a781e12e720562a99c5892a66160ab4cc6b90db95a3e19d8244ace7016405d55fb84424342ab3c5f729bf1acc2188620a9971d3c3ba4fe78d6a188a7e4c4310a6d351e24a95668f030e8438b86711a8e1e048e54f9989fa13d49924e1983be38626a3c23d1a8d35267cc8d491a653e667cc825504a23ed27cccf9904b63f9a679c06719e5) (q (ReplayFast.packedGroup 6 0x364c07d81c500ce07846d182d103b6365404287a310fa078c6d787612fea18cc22e8da6b16762cc6d058b189d262c46d781e327fd62ce07482591b3662046c9989f866a627ac58c4e709ba369c22b8daab103059c6cb54378a96110a9f0d3d11b6232e407d8da3038a03a403393e106425564c01824b1b32367432486431b4e36cc27398630f1207fa9f0d3d11b6232e407d8da301d64f846cc825b1b3e368495d8db327d6369c32497d0a577035c074864325aa0c24a1c838f25754fae0e282d109ce4fac2a58daf03be36549f3808523114faea6e918f010e004c6ce84450c5250e29f0d3d11b6232e407d80e9041a5254a148da70c52190c6d984e71fc24f846d253d1997203ec6d181c501d2038c06e93d11b665d2c12f8d991b420834aac943331660cdc19583210c5219346d38709316236bc0ef8d9527ce0d44a1b87bd21f6369441e878b27ba01f42968009117210fc6d584df27d55d2e65c82611b3d4f46c4a8cb901f64f446ca81df1b5e13a4c408da3038a03a407180dd00ce097c6cc8da1041a5564c58943306420cdc1958da70c9e1c2409993dd1b4a487ca1b974b0f0962ce0748655285162c607d81c501ae03a42a584e50f360b0c1648d9f1b3a62b614e8306a7a3620465c98b11b4e139c9e898acb16332e4c5893d1841a4f42c58c11b310232e4c5684dd1b564f440e280e9197255641909437089e3692c56c11b010a0714074879eb10332e416582d1058a36746d18d9f31024f42c54c321048962068b183b92819052e10a8d9d010e08346cc8d9331020b842a58daf03ca080431498a9315a36a40a598af9b56044412d8d9eb15b090c10a821705c2079492b857f2a5562ae2bd93fab15336646c9854b1b5e0804018802b004603bc27784f51b5636a40a598a7a1d632e20a5c3f500da010c9179107106a052c00d5881842a36741068d99007200c401582cb1b6662049628daf0a96369cc52c6551ad962061658db3057e367cc40987cb14707840af53d184be36629c4c21530064ac4220490b85860b446cf8db3022213c491d4441821a0b5412390eb0e52364c6cb98871b6200f402a8057121636841978da3088236946d88dab1b2e040c034810d2712117c6d384d907e24f4441a91991056618c2098d9d294239729c4cdab1b6211dc32a93888883015c6d286291b2e0c842388dad02d2116c6d385471c3643f422058a181fe136403682d529323654042989d0c52190c21f8db32332627c1a08da305a207448cf589f848a00d40ad589d85aa50cc12598611b31626e26b83f3090d6266c4a8db2b12f1b4c6d558958daa367a785cf0b1b3d624e1298d98b123116c7d6542b8c5262346d582db1b3a021c16a8d9f05c636cc03482bd285620fc43e87d50d8a623e07680e90ec236bc2de85c10bba365c6d683c902d207f2c46c2d51b3e0b8ca3c509d83aa01a41918011233e46cc3f18015047d004600780112139622e15e82d505ae366c6d18207064651fe11f87b928fd62261e4883f0faa1e8c1f58321066a0e9493a8d9306c636540b391891b720454c3358878392072cc42cd930682368ac40c6431b62036c06b80d901a6620465c810f30da620ea028daab103190c12f8db0ae6f04b4b9b587f8da636c2c3ec1111b5661f40868cb904a2366c06c98811b4e61fc12358819b2e043465c81670392021c03381111b5603c498f854b03fe36bc3c28789107e618c1658da3256e36cac3fc03901b61132c3ec4d709b261ee6d497fd1b4d61e61ec956cb0ef059ca7552a183ca1a449505875821e36ac0868d9f08c25e8ac39c45b1b5561c604880271b5236c42398dab08c251746d3586f8c521b2ac36c06f021a03bac35c29d060961a61b19867833e0652c32c1cb058620fac31c0870592467a920c2c1058e367c9208d9ca36b13c48da586184a2368419a8d9aa7bb0ffc9ee57ff9b420cd46c953d1887e4f44314862f1b66366c03f90beaf471b6c6d8572b82560562a2ed45d2e56367aa2ed45d1b5e11b4a038da5021a040c26b847521d636b401092bf10a64664be592171b25517623694070206135c2e6850910a64664a2e97beaee71b2c6d9572bae5607240e38d9329323652b95cd0500da022426b8103107e213c23a810309ae36b4b9592beaea7036406d86ca9a0b0af415f82c1058a36746cd8d051b655cae23694069edb075c0e98f6d1b255a3e36b8d9eac1f096c65c5493842a08341c592ba9bcf085410682b11b56136403682871b2e040ca49838f0386379caa2c3d91b4153ae0af8d929bcf08546ce8087042e080401a8da306fe4b7c16481950f3a379c6ca54b989ba36caa49c215041a5ffc158548f9b3209746cf4fc189ca3f046d754798dae36caa36c6d71b5551762a1945188ea36b2a02c6db1b3d4e263698db2a5bf072c6cb52b1866a3682923c32f1b41489e1908d9d279a36528dac5dd0b7945f623986d51b61441612b82551b6232e436b90b988e636aa7e0c4df09b236a46d58091244d3eb636d8daa9f530e340e14f9da87236727c6c25b1b313db69e78d949eb307140ae495192a236c4785c25324aa36624a8c4611b4e11b46d28087059e01ac31984e707e2365c6d092df1b4611cc21f89511b553966153924299d718fca284c03872602940e14be78ba617247a44bdb8b9a3d625dbc6a90d4e2c925d4cceb1cb1) (ReplayFast.packedGroup 6 0x4f9cc5c85d302d262c4922423b82a236ac0e28d9722de32e411d8da303c207740f28d9327ce36bc2e692bb296a36b42a283a9029d52d68b78cb91c36117c6d352bb9c36369c0b492ae847705446d598b9047645bc65c92bb1b2e386c6d3807f1b3601ac0e282cd01a21f6cc4f8d9303c636bc2e698b103fa117ca5a58b181ae03a41e383c90612367aa5ac1e3296a36bac4fc07f1b3601ac0a88dab31724aec0e282cd233e1f8c70d8da7064608fc00a845f231254060b48daca57705446d598b91c36369c03f8d9b010a03246ca81db03ba077c6c98da31b5e42742a292af88be36b28b7cd9702a236acc5c807f1b364abc0428003001e36540ed81dd1b26368c0b3916f26214abe03f8d9b2576365c0a88dab3172386c6d3807f1b36627c6d984531b4a62c416682c71b4636740f295010d2236bc90f8e5d0b9a4abac58ce1b1b4e114c6d281511b5662e403f8d9b00d607148cf8789243e1174c58589f82a236acc5c8e1b1b4e01fc6cd806b038a627c167919f0f1262f690f84531b4962e60818d96847718a470d8da702a236ac11d8cb91b2e115422f8da51b5a174c70d8da72ffa05446d58da91cba0fccbb9cddb0a1108eebb9807f0476366abb9ce1b1b4e01fc6cd97733172369422992bab17362c403f8d9b00d6071490f8785047a1ecc41f8085001e36540a681db1b255dce70d8da700fe366ca0fc45d257709646d84e1b82a236ac03f8d9b00d6071407580e909b2386c6c981e103b6078c6d18d951b5e365c16680850206467c8cc941f19724aec2a18dad2ee636ccc37843f04b20fc46d884691b495dce0a88dab283e32e403f8d9b00d6386c6c98d97020613640ed8d95010a07140f08da3059a467c3c49199313e18cc03e8009087d4aee03f8d9b1c36364c0f08da3059a07140ed8d95010a05446d58d97020601ac26c919f233203ac07492baa83f05446d584d91c36364c0ed8d95010a071403f8d9b00d6365c08181e11b460b348cf919903c636bc07580e9250e36b42a192bb8886507c31497729c3705446d584d900fe366c03581c51c3636b46cb81032576152c6d781e503be368c6ca93e7059a0c8c042919f231246640b393eb99724a1e23a846b1b624a1c6d252bb82a236ac6cb810309b201fc6cd806b038a4fac6d181dd1b2a021495d98b9233e466422158b9a57605446d58d9727d6368c0f28daf0b9a1364081931f1972386c6d6807f1b360b3c1638db31b3a11ac2218da52332214c28486911cb94aee0a88dab1b2e1364081931f1972386c6d6807f2576366a9f5c1511b56365c26c8103263e32e470d8dad00fe366c166909d257718bc785c4751b61386e6cb854702a236ac2e981691c360ea63de88670ab9054603f8d9b02a232e41d48db131723c2a70dc16900fe366c70d92bb27d562e61d48db100fe1f9612b8d9a875305442398cb882a362e46d881511b4607840ee81e52a02365c6c993e71b5e03ec23284591b4a369c022916f2a050546c5c8db100fe366c0e280e9059a05446c981db03c636546d78d97010a03ec1d498bd1b3e62fcc6187d50fc9630e03f8d9b00d6071441f84e5318311646d358bf878e4bd2c5ec07f102b09546cd47e583fa172c2378dac875362e41d48db082a362e46d88151075311bcc58415180fe366c19181c5075220540a88d9503be36bc2a2854b1b5a115c6d343a980fe366c19182cd038a03ac07487bb21f60fac3bc825104aa36646cf930725ea0a741e38d971b3a0ea407d8087040e51543f2862921ca36cac5dc29d260d62e603f98b784b2366aa80c1e11b2e059c6c954a58d2236729f5c3231b454f863488da8a7a304046cb52bb838a07840ee81e51b264f9ca808daea1fb491c6d14fad8c92091a0aac4e5286d01fe06b80e91f5a0554a52807f2ffd3eb603f8d9301ae03a47d68cb921d6008c95882449f5b01fc6c980e9313e36cc6d092bb066a556203fcfad00fe32e4c4081549f5b035c0748245004608347d690eb1972627c95d8db29f5b03a4122802301ae43ac0aa407f80fe18a46cb8fad0c8619246d98da721fa05a4a2850fd88da36941908d972172139c1f8810327d610fc6d1883903ba079487d93e712ee36ba7d6c243028636c42208d9f04ba366402a82310bee2ba42338fac80ff035c074807f048d191e2738db282ab03a465c81552852092c6cc98611b26368419793e082ab4f446d88cb900ce071406b80e90c52190c32486471b66369c27390fd1b2607840ed8da31b2a365c168808501f63f843ce8da5234e0554122980304023674137828705ea0cfe1838d9e82ab038c06e824330c20cfc0aa93dd1b3143f69e88db10c8636cc3248da709ce62dc87e8daf03ca4f82c5bccb901ae03a4122820d1b32096c6cf83091972368412d8d9f07b24f869f08d96a1fb369c2a58629038a0c8487e58b58f7a62ce41e9436a7a332e4074825f1b323684aac8335065e364c9e88d96a1fb50dc87e8150a577366412f825b1b624aec6cf54b59b5a035c07498b11972365c87581690046364c6d094b51b360cd412254b59b5a62c465c8d9702d2364c0ed8d9501ae43ac02a8d99059a52d41298db08b5f150cbe685af10f620e2a5ac173197211b46d2846108e6369c6d581032969627ec4f98b19b5a05cc6cb589f9b2e03a40b38d931b4262c4c4f8d9ab16362c4c598db102ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9442283391b6644146cf954506110ce626a84fb09fa13dc6d38daf1cb636a2101c6571b3601ac0958d95010a0d140e88203045e0ce426a84fb09fa13dc3d28da71b5e36a44228e5a8673080c32b8d9b025e04b4017833919d621ec6d8489fa34e09ca43dc07f04ae09646cf986d19710ce63658202845f00a4017807f01e262e407784f11b55080e0958d9503a2195c6cd8345022a00a4017807f1b66080c07898b901de36ac27684ef1b4e36bc3198761045e227cbfa422fb17236ac2778daf09d636a42b780c3230a21ec0bd85ad03e2365a101cdb3256204ac6ca8085068a074432b8d9b00d65ce43d288450f4621f41018daf045e18cc3168da71b625ff422c8da908a636ac2b7952d1b4908be3b083452fe9080eb9c8037256a369c6d0977d0cae366c319806b02563654042834503a21e8c3bc812f025a0084190833928aa08fc3848d9d040644146cc8d9f0bf208bca06573989ce138cc3d52b180fe4ac4394815ca56304bc09685ff0e11195e95897388c9f193c32b8708a1fb01fc0ae4345857a00d41a290fd04895d2e6d58111021e5d2a87ed7771b6643f46d38345019e045403f83210632629431486c7223e04bc2968d930b7e36bcc5a8976b14b0d1415e980f806a091abbbc345057a00d412282d1301e368a87ec3452eee43f41a2803705a262946d9580fa48e0d12bbbc345057a5ce601a8244a90352046d45241848e447e3269776891316fc6d743459b360b1c6ce82cd1b46447c1bd8345059e36cc03f84891b5e1f26950852d0b7d12266cd82c71b3a0b3c6d986911b520b346d1911f06f636541b182c11b3e01fc01782bd068a61b465c80291b2e49046d580cf022a15bca4087c30f921e24422848b091200241fa94071b4e1144a1b8daca23f366c1608d9f00fe00bc15e8345059a368c01480ef058e367401a911f06024d8a1a2c0291b3649046d582c71b3a0b046cf82cd1b460b3c6d980c1057a045403f84fd1b5e63141e283c106420c646cb83c707b21a3c2e69739068a603c6c958c5859e36cc27b8da909f6369c1fa84fd1b5e0b1c6ce82cd1b46033c08a836306f636542b794810f925b4e422848aa4830b3c6d9807f09e2490272ec1d91eb20cc46d1463b80ce01d42e4855309b662e403f919f107e1e24427921f11be62fc9ff849f0122100427990e30ad6113472e815d0c76008429694ae9cbb019c2e498b900fe5b4c2a281591b25376e26e85011b523974c5f83f31bb562ee01c844d2ffa35b46d48db309f236bc26a987f08ba11842298dad19723694a0385c907e6376c46f58a18d0624546d8547f859e152c319947e9f3b137427384e31b56369c6d48091118539560ea80693172059cc5098ab0f0a1e243bb87b3029a003c00b989d1b6639546d384d91172618c3148f9cb15762e403e58a183aa01a4c5c800300120014021814d1b321ef48c69433107a18a445c8da70caa36ccc4ec4dd05a2467ac3ec06b1b3a021c3c2883f25bf4b7c6d154fb80fe05628cec7850eee1e1c97b845908ca11bc6d18da71b4a36b416683f1233a367410394fb022a61f416c8db309ce18cc21f587da33a367497b8da30f161f6c3c287ef00fe4bd498383c7050e365c8fc826f02e6072c1b18d9530ce07da8cec2d3317516be2e681cd1b4e13648ce862b1b6211d46d686bb0b5d46762e681cd0b32369c26c85010da636c423a8dad0bce150c2d786c113ba46721a3cda51b4e0fc426c806d012262e403f84f5313a36cc6cb834700de0434c36923b23160b5c6cd8d9d1b4618cc0e58d4d30c50d1e04884f5313a36cc6cb8da71b4a140403f8cb908f6628431486331b3650cc16a923b2a3a366403294392aa2091c6ce8035007261f4c5583471b2562861f884d900da62e47f0843f02ce20f46d08d9331425df4a4c8d9b066236541678da3010a35fac4ec4f51b4e3694280807f05b261b423d8d9700fe13d416c986d19721364c5c989d0c523f840b38d9300e2485cbbe8021006e04bc31c94aeb13b01141f884d900da62e434892b71b3a368c04381cb0592467c3ce8789243e059c6c9989d242e366c08a94faa99320f46d2807f318a369c26c97cb257a1b5c6c985431b6636bc34681592efa368418c812f2991631636d86d71b6236ccc61c6412ff962fec5c85011b52397426b8508b17b13ec03f82d930da009c2308db0b1630b94907c10d241d470616c91c0b13f095c2398db0b0c30fc42738629087e20f43c6804529bb50dc6cb54b5a20a367aa1bc0fb27af05cc03e4d719ae24aee0e68d969ae362e4273806d0596021c06887a521f620f495d8d710c66366caa88321313a364c2a58d3d12ed35c604382cb09ce4aec03698b90f461de43d2883d00fe50dc6c9989d1b3635c40ae52bb80da62e43d2883d00fe18a4a1b8d9302b2057418c812f30c24f5caa78d98a33b62e4036846d1b2e36940e6919ca55f0b2c13852458c5249146cd82d52aa20c24183838f1a921ad434183551b41491631486331b6613f48724e1b9b3e36c436a8db28753537421e423b80fe0af4162986d1b3d05463bc945480ff05446d598b91c36369c03f8d9b0476136c6d781e303ca077c6c98da31b2a365c19183a91972059c1a8825921f636c43c598bca2df487c6d243a99c36369c957807f1b3605446d5823b09b636bc0f28da303c6364c1918d9703be) (q (ReplayFast.packedGroup 6 0xf54b3687c907093e6603d8d93026a366c24483231b460c846cf82030f8e36cc0ba86571b4e00dc0108029005e01fc26f8da90d22396e1e2966d2a5512266cf8203026a366c32b8da70672368c2448bb99f82507a244cd9f0672368c9e887c71b6601ec6c981cf010a195c6d38345022a46cc2a592b71b5d0ce610193d10f8e36cc09a8d9b00f6364c0e780850cae369c0348345005200bc03f84890f3a2364a5c88410a9636746d7833901de1a446d483f5091623562b592568913195c6d38029005e01fc26a84d901de36ac087941e84074f443e38db3026a366c03d8d93039e195c6d3811500fe03b417282df1b4636741918367040652e40bf84e50ad612223e3c1351b3601ec6c987c711aa367c9e88e5b177232e419192f71b4523563e380ed0cae369c09a8d9b0c6601ec6c981cf022a01fc16982d71b3a368c103988b06ce0c8ca3f854711ae2ee46d78dad0fc262e43e08dab2a1a05fa3e3c6571b4e04d46cd863300f6364c08a8029005e01fc3e38f9901e262e49e8828f01de36ac6cf832309de13ac6d18da11b5e36a41ec928f11a93e6609a8d9b296a01ec6c981351b362ee46d083231b461f1c03f94c89773195c6d384e700f6364c0e78345010a01a43d2883d0f461de409a8d9b0c6600623e3c6571b4e139c09a8d9b0c6601ec6c981cf010a01a41a28321051e19363d187a50ef220f400cc23f003210fa147c6571b4e01ec6c98115005200bc03f80f1317203bc6d584ef09d636bc9948da8826b00d4147813527a2546c6cf413582ea0a3c09a80350c9a0b6c17082d51b3a368c6cf87c729711936147980e826b195c6d3807b005200bc01a807f09aa139c2728db31b5e0b8c12680ef063204d42969256851f00d414782e107d7491c122428f851e36c41f598b91b5611cc5278cb887d70a3c6d8863d006e0084014802f006a0fac6cf8bb923b10fae03d8d931b460a3c6d886431b6618f432680690cae369c27381cf068a02143d183eb107e1f5408a91b32172151c6d6854b1b5e00d4a5c8d9d251a0d8c14286b11f3201fc36b85bd0bba36aa946c07b1b260214034928ca97301ec6c9808500d20d9c946d3231b2d42e60e782db05aa62346ce8d9f1b56623c1d5464d8cae369c6d984e700f6364c0e7808500d20d1408a8037006a0c8487e8d9f27a20914c01879d01da36743e0836702fe15ac9fd428f82ea195c6d3807b005200bc03f8665051e0b8c32684d509b25d2c077464d80f6195c0ba8665051e0b8c117864d1b26073c0428da700d20d1408a8037004200a4017803500fe034487d90b912ee36bc27e85bf0a5a52bc122428faf0a0a3c32c87030269227e2768daa8caf01ec6c98657113e366c6d083231b464a3465c832100fe4bdca5c8d9f29930f641e154b9a51a507e12a8cb8a5ef0b5c70dc2551b3d227e44f8657064200d432a864923b2386a946c657064201ec6c9803525ee4a346d152f7913e00a4017807f08961184c3a8db101de0b9416b9898a51b0c8c6cd8245311a61ca8b7c07b1b2600a4017807f22dd227e01b889f089945be96381111b4648ec1918d9a913f195c190807b1b260d1408a803501da135427c84f309da09346d78da91b56366c0eb80893172227c41b8d9325ee32e4a0f93fe913f13b46d598b900f6364c03484d509f236bc0eb834509e636a4044883f0f0a195c0a485451b5a114422f8da5243e32e232bc07b1b260d1408a865709aa13e427984ed09f636bc6d48dab1b66075c04498b9236615146d6845d30fd195e03d950121f61e2ca5c8cb922de366c44f8d9f251a4ffc22e8656a51b4f4490f82611b4a114c6d8489f806a01fc44f82d5251945bea5c8cb92a0243ec3c5825522de367c061889ea97354043de885708b6115422f8d971b5636946d685d3317e53246cf889f317a52e28b7c07b04b236c422e845327fe45baa80c07b1b265404b69c1c91b2d540603d8d93022a053497b9311b10232e297bc45f2a02365a44fc07b1b2601a41a28115006e4bdc16c82d505ae0b4c6d98d9b1b4636740ea8087113e467cc5c8dab08ae11646d8862d28aa1de422d87bb19724ffc98847b98f72515297bc07b1b260d1408a8029005e01fc077986d01e232e46cb8167039205348c490fb00061e2c03e528d9f3a36cc32a8246a1fb0b5485cc0353151227e3f1928d28a91f1e19082488caf09846d842038f8e0fac3fb8207064609bc179927480f7080c03d8db305c6366c01080d905b2367c322c255314d01ee32b820302563654042812f025a0d1485c8d9f05a60b546ce8d9b113e01ec4a88cb904b236c487e86451b4d43f66cd806b09ce1e74527c0fb1b2d01ee44f82032172367c16a8d9b00d604ac6ca82d71b460b4c6ce8367025a0e1c32b8085068a5ce43ce90fd1b4e18cc4a88cb900f6293a87ec20301da00dc226489f8256365410190b91b3e0b5c6d182d31b3a0d9c16a8d9b040e0d1444f50b9a20a366c6d0833521f9396e36a86d7217236c232bc12b1b2a071c6cb4203805e00a403f8e5b01de080c6d186571b364bdc6d991051b3e368419883d92dd54bde01786571b36396c43d8db1025e04b467586caa5630fd4b6987a49cb7396c1018da30cae366cc5c822f1b5636cc8828d9f25ee368272dc2031b46396c6d083311eb1396e26a80db0406368c32b8d9b00d604ac6ca8085068a) (ReplayFast.packedGroup 6 0x8d6171864321fd080e6d882030c86366c2398cb908de11946d68da5008a36846cb80fb286e4674117c2511b31080e27890e482ff0044a7d41538d620aea0a8c1cd283504d61e481fc80f304448e040199972006403c8d9f00e6366c6d080e501aa09446cc8307055253a200cc07b00fe006416c925080f702440138da91b62137cc60407980e6205200cc0191b3d00a63ec8789286d006665c84d500fe00642de807f218900661718814802300dc32b8da7026a365400884d509ca137c26c8daf1b5236ac2bf849d0a2254a2008c1351b2a01ec6c98345022a00a4017807f002236bc00c807902a236cc0bf84fd01de054c6d5925b021e365c6cf8cb902ce54220a9cd9700f205446d9817f002236bc1178019049a366c32b8da700f6364c0348345022a072498f8837233e32e40b49199040505460088daf00f208bc00c81351b2a195c6d3807b1b26008401481511b3e496c6d58d97263e443c65c4151849a02fe8828d9a80f300641268d9b0cae369c03d8d93068a02fc03c8db30c6642746d182d7296902fe0768019049a366c0088daf0cae369c03d8d93022a02fcc5c93d11b56367c8b782d905a6054c6d98d9d0f7618cc0a84079803209346cd807b1b260d1408a82e505be368c6ce81d50646493200cc24d1b3600446d786571b4e01ec6c9807f0a8e36b400c98b927a208bc6d58d9f01da17748b782d905a616dc6d98d9d0c665154330828e803301ec6c996d3049a366c03c8da300320b5c1728d9f220a36ca00cc34300f6364c1268d9b0032368419080791b46195c6d385471b5a04d46ca8069068a01fc3ce91a7046e08d46cf83d9279a0eec6ce836323f20a1c182423584aa095c6024019802236bc11a83eb1b6605fc27e986f003101e632b8da700f6364c2a38dad049a366c0348345022a0c8c1f58db302fe467c3ce91892332006421d824d1b36195c6d3807b1b2601a408a8239003601e49f5401980f6364c1a28069233e1f8c8cc824d1b36195c00c8da687d708d41268d9b0cae369c03d8d9300d20d14319864d068700446d781351b2a00a4017807f011236a427a857f1d210ce62bf85be846b08d46cf80d9049a366c0108644846b09346cd86571b4e01ec6c98069068a0b641698db31b3a18cc043823528a909360088daf049a0b6c6ce8087068a0b546cf93d100f6364c03482e11b4607543d28845051e03b403f85be851f04d46ca86571b4e15ac2bf88db1b510936147807b1b26093419c8db306864c4219cc1351b2a04cc09880352481093614780111b5e08bc09a8d95026604c403d8d93068a045401a83391972365c0e483431b66447c0bf824d064246221a1c1351b2a04cc03d8037004200a40178035048a091ca57863d08825a3a19cc07b1b260a3c0088daf045e0d1408a803506721e7c0ea8da3006a0faa19cc0111b5e04d46ca803700fe02240018da900fa13d42bf849d0f1a16dc24f88570b821422147c0111b5e08bc09a8d950cae369c03d8d93068a0454014802f006a01fc6d584ef1b2e03bc0e4810f1972059c14785471b5a17742db857f1b5202243cf428f8cae369c1a2879a845f00a4017807f01e262e407784ef1b55004601a80111b3608bc17098a90022366c11782e100f6364c0eb86571b4e152c09a8d95026604c41a28115006a25dc3de883d051e46cc0438089002636746d484450c52093434983430e110a3e01a828e845f00446cd80351b4608bc19c93d11b3e0b54147c28f0c52091a19ccda30cae369c08a807b1b2608bc0eb854b068a46cc0bf8db30ec22792117c0111b3643f46cf93d1064201ec6c981d7006a0924a158244802301ec6c9801106461ee46d140118672367c32b8da7045e36cc319848900f6364c0eb854b068a0454147801123651ee619c8d9f0cae369c1178db30c66122403f832129923682244c6571b4e01ec6c9811505a60b5c6ce8da306461ee44bb422f82fe365c19c8d9f05b208bc03d8d9303ae195c6d3854b068a045441b91b302ce60341918cb93162368a19cc07b1b26075c32b8da70a9601a41a2811527a2095465c8d97220a36cc0bf88370f4a05a441e8203a50e36b20bfc08701124f846ce41358cae369c03d8d9300d20d1404281cf0f8e367c24493d10c5204d46d784e531661e9209ac3391b461f1c6cf8203026a366c32b8da717720ce46d1802f0f8e367c101802900fe4f443e480ef00f6364c0e7808500d20d1408a879d0f82396c19083c506c623540bf4e5b810a04d46cd807b1b26073c3e38d9f27a2195c6d38345022a46cc2a3825504ae36b4602cf0b19710ce63e38d9f026a366c03d8d9306460ce23e3c7c71b6604d46cd807b1b26073c04286571b4e0d1408a8029005e01fc16c822f0f9203bcc3681111972365c6d5816709b2368460291891b5e0c8419198791b451f263e38db300f6364c0e780850cae369c034834509aa13dc27e87a51b5236bc41e87c889131f1c6d9807b1b26073c04286571b4e01a41a28d9f27a23e643d2883d091213dc27e8da91b5e1f261fa854b087912266cf807b1b2604d46cd84890646368c190820302ea00dc0108029005e01fc72d807b1b2601fc0ba87c71b66367c1018489064204d46cd83231b4636843e48daf27a2073c1a2808500d23e643ce87c1022a01fc1e2869106c652023e4c02f005200dc010956d078a))) (q (ReplayFast.packedGroup 6 0x364c11d8cb92da6441c1668342846b369c032823b197236ac1678da9245e20ec3bc843b046a366c16394550752441c1908f591b2508d613582cf00f60cfc6d8807f2a3a08d434e443b859e36a46d38dab0876477c6cd443b80ca08ec65c922f106a469c10382c7220e1edc6d992df255e0b5c90e42cf9b4e36ac26c823b197262e403d8067002201fc048923b1b360b3c1f58d9d06121edc16b8db31b464b7cc3187e311ae0c8419194ea87d701fca5b918a859f01ec03f80912476366c6d38065059e36cc16c80ef00e2364ca5283a989b208ec65c98b900ce36841ec8da325be0c8cc3187e328a90b3e26c823b197262e40328067002201fc16782511b3236841ec8d971b46072c2448d9d30fa618c8cc87e3087e235c004832130ee01f21a1d5451b450b4ec019163057108be1268d9680f703b418384d501da08ec65c8067002201fc143822f0eba0c2415082a91b3a3664043820504a2366c6d083d91b2e070c6d180fb039601ec16487a323b21fdca49826f07d508be076830925d23682032c3431b3601943db8db30c66369c19f8db100ca1edc6d9845908ba114c6d28dad0c525ff46d58ddb0ba6365a032c3431b360cfc6d8823b1972019496a83071b660af416b82d30c66369c2298da5008a0cfc6d8823b1972116422e8dab1b5a62e426e987d29b901961a18d9b0c520cfc6d8807f05fe0ea46d5822f1b4e01d40328d9d010e0b1c21d8daf09f214bc077443b88a6369422e8dad047632e495d863a80cb0cfc6d8845300ea08ec008807f053a462c0328447317643e2117c33f0686366c1d48dab050e36c411d8cb909b2491421d8d9d053a08ba21dcdaf317208ec65c8067010e0b1c10395451b4607648dd43a99b62080c6d9863331810d0e314833f1b620b54a1994392aa20d0c6d592f5060e0e3c15c86b5314211bc8a043438c520cfc6d894391b3a01fc1a18db305aa43fc1d48da7047632e46b892451b5d0d0e16a92d506120e3c3588d48867f0d0c314833e87530b5411d8cb9051e227a1a1c23b19720d0c03998b68687009c11d8cb9002201fc12c825f067e366c6cc8da12476458c106833709aa0cac52793dd1b4a112c6d38fe10686365a1a3d153048d0cfe11d8cb904b2097c6cd94331b3108ee19f86290c7a08ec21d8d9e847718f411d8db3068e36c4013806f00fe0ea46d584f101de0b8c3f243a9868e5e8a19fc3471b6218041d48da7068e36c419f8d9b0c5e10ec12b8d9e88770ea46d3823b1b660d1c6d880271b2e01bc03f807905b210ec6d580ef1b5262e426c84fd07ea36bc21f85cd2332214c284940700af015c875433f8752369c11d8db3068e36c4013806f00fe0b8c85f863d01de13c46d58de70db60cfa31ec3471b621806086810f3105110602a920a875308ec6d998bd1b3e0d1cc488db084770d1c6d8823b0c56369c22d989684770d1c6d884411b36624c1d48dab0476369c27384671b4a0fc421f883b0ef211046cd8601021e45f46cf84891b3a25446d08d930646368c16b920e8c03043c1a38db128aa095c1298d9d0b5f367c6cc848985a662b2220c48912e608ec6d384e7075236ac2338da507e210fc41e806d1b2e50e46ce82cb0b5e621c3d293d11b3e50cc22045af868e36c4aa8954b291d122611d8da709ce0d1c6d883a91b56119c6d283f1087e466403686b9004e365c037801100fe19742448055041a00ec30086592a461ca46c99163300645940e48d9f1b3a368c9e8986289131ae41a3823b0cba36c4220938931291116162919e88830d1c6d883a91b56119c6cc823b1b4e139c6d283f1087e20d48d3810f1b3a523c10282d5080b0c1c14392ae847708ec2768dab07530d1cc3f423b868e36c4013806f002208ec6cf825704ba366c6cc8055041a00ec1fc840515d108ee1a38db1004e08ec6cb806f00fe04348c5986d2476367416b8d9b010e081c4a88da300d6364c0e5845b064636ac11f98b90fc662721a3c34708c2369a1a3c3471b3e34142398dab3172365c0bf8d9328a2004e26c81c902d2151c1d480131a810ea60b483a8868f365cc388441068e36ca220c4731b56365c03f98bd0876369ca2e8da8868f11b46d284731b56365c2308da70b5e51746d783471b5110ee27b82d930d90fae0ca8d94875307242a383a88777136494243a59b6613dc6d484fd1b5e022403698b909aa083410a8d991b3a0afc1d287a30fee4f4a1d2cf6d03ae0764c42428f851e13ec6d9987f068b62ec7d6428f851e01fc87f423980fe13e411c82d5051e43fa11cc4f91b3e113401c90bf28f101ee6d083451b3e0b5416480870686621c07d832100e601fc19a82391b2636ac03d918f13de4f9c046925b1186581203dc11100fe135403d923a868b0b240438343310e03ec190806700fe098412d8da11b62366419a9889041a364c1a2807d00e6004401e80451b4a406c2298da909be369a1a2c3c90f0a0d14408836307490d16008807f0f0a1e2c40887db24ea36e4c338d948687059cbff428faaa2365c0888dab049b368411cc321066a0cbc6c98e551b4502fe27382c527a208e46ce8087017e36b48c3954b1b460cd46c993ff0a8e07546a04239a87202fa11bc5f90c49080e6d88237021e32e41018d9f09e2205406c86430d9508de6d88203046e367a09ac1cb026908de278807f046a366c12a989f1971) (q (ReplayFast.packedGroup 6 0x66c8bd82152ad210b429e47bb8d8a5d64a45853c8f730e441c4819b0f3f00dc7aa849c8ef3077c8aa46f38ef21ca41a683151851051e0a3834d0e521bca3cdca010f3639340b88cee8f3705ac0b28cd88ef350e48bd9155006a00dc12390bf01da4fea379d77b06920f8c16a864728720e441f38759019e61120a3c091069201cc3628317062a0c648aa819b01d2035c07581c503be0f8c1238fad060e18a432181472e36574424e41478c9a0f1c01283fb21d6051ca938518828f33cc143819f297a14f40d986f321361de476c879b1bbe3dcc7b18ea31ed63d9c07c82d1028d1e6e0b380fb1db63b74a51918307751de66638d631ac235bc6b3804b095a0b44a9846f394da28c4839850514551b1637f87070699198685f86968caf3bfc6c781631d1919363b7839107cd191ea1c917b0336066401a80e9048d1916393863da9320d3231dc6a10cce17c436e893d0c1d18065088bdc85331aac04c85970531111635a862487532e5431486ff0e021c3c1d48b7b088a0d145c245af98ba14be35697a489131ae44a44445871a14742d1848926ce56745f588bf117a11141ca886b10b2163c1c0854d02ea139c9c883f5090e353442144898ab228c2222c51d22910ea65bd8b5107522e542028a30868b0e341a2443b8236486a202c3a1061e05242ac944087d71ac4c0482b30d721bca1d4c729167d0e9629c84630a790d46224840a868b4dc4b7a8e192d010d0e35c848326f10cfe0f285bc86471ac413e869a859f1254970428f8166042c88c42738eb21334268824d821602ca11dc6b72e4908e638286fd069508d609297d4845f04042224203947a291c1ce83a11491075e1c883e882ff040c978414b80ba406a067c6cb09ee1a6a05fc08b071a02b4b86407f891e01ee357932480cb1314a184019a826300c9e54011802208ec65c80191b360b0416682c704a2367c6d18d9d1b3236841ec986a8033365c00880cf00ca034c11d8cb900fe00646d182c31216367c6d5824d0405006600880cf017d004600880191b4e019406d80d901a601ec6cd814b09ba135c6d98da9080221ec9518db08297019411d8cb91b56044470d407b80ca08ec65c807b1b3262bc00c8da7047632e426d84dd1b5e36cc32a8238803308ec26c84e709ca36ac6d980191b5d01ee106806501b208ec65c824700f6367c1308db1292a190c3238da680f7019406c807f02223e746d58db309b219546d34011802201ec6cd80bfa48e05fc6c9806501e2036411d8cb9048a092c8b28d9904b6097c6cf8db1022219246d58d971b4e052c98f407b802205fc6c9806501e2036c06c80d3047632e4033825510f609446cf8db11b32368408883d91b56365c0b381c9017e20fc8cf87852332487c03d8da5001200148c4823d1172114c6d340bf82fe364c6cb81c9047632e40b38087010a489c05f407b80ca03c411d807d197100460bf8d9300ca03c411d8cb900ce368c0ea807b1b3e365c0b380111b360c8c12c82511b62075c6cc401180f6367c0088da3040708ec65c91631b32010c032817f1b26365c0b381111b560754078806730063674c318789315501ee11d8cb9102a004403280d92ab2080c6cc40119b4601ec0088d9a840708ecb0740118022003c001832102fe364c0ea806501e208ec65c8d9702ce50d403e4011864205fc6c981d500ca03c406c823b1972019c41f919f0faa46648c68011040608bc6cf8da504c2096c6d88d99292a50a46d38629077500460bf8d9303aa0194078823b1972019c008807f1b5604446cb8d9f06a20f249918d9530d236e2117c23b1972019406a80d30022080c6cf8da106560cdc7c6820d27b9080e11d822f197101ee190817f1b26368c0ea806501e208ec65c806700f6094412c82551b3236c46cf81d7817e20fc8c48785000a01f205fc06502fe364c078823b1972021c0078d9d029a54dc87d8da50f16487a03dc17f1b2608ec988406580ca01ec6cd823b283d01ee032807b05c636cca36807b05c636cc032823b1972096c6cc82611b62368422c846f08ca369c6d68da530c202fa03dc07300ca4f4411d8cb900ce01fc03d8dab232236a404481d71b4e137c1fa826104b6080c6cc8da11b6650a48c39559066a0b143148da31b2607548cd41d780f636ac039807f09da03bc01384591b6101ee03282e900f650146d8407b80ca01ec321947880f701ec6d3806505d201fcb478247074a43fa03dc6490689019611d8cb91b3e0cfc6d8807b046a36ac0328d9b05aa19241474065846a36ac6cf807b00ea01fc0eb806509ba135c6d98da905b2024407740658752075c1678d9d058e021c11d8cb91b4208d46d598b91b3e01ec03a806500ce01fc8cf87e328aa0c841398db305b21edc077896107b2348a139cd9f00ca0b3c6ce82c7046a36acc5c823b1972019c1d48087233e1f8ca2a87a30fee1e9440c820706860b5c36282730742368a1d4cda11b3e4b3496f41d7859e367410382c7047632e46d082351b5662e46cf807b00ce03b426a84f909f636bc6d983431cba075c6c94343810e1e8c3fb8404859f08ec65c82510b5d08d66cf833f1b62116403dc065067e36c46d3807b040636cc2328da507e208ec65c84651b4a01142378dad09ce10fc41e878d29b901ee03d8da700ca01fc6d582cf1b5208d46ce808f231648ec6cd83eb00e2) (ReplayFast.packedGroup 6 0xafc8cf4e09810e020c704523f99fe48fcbdf53d184fa2522904d20928214f362a185451dc94eee38087050cb54ee6267951909994e8627b9488a717125403d53898a5205029becfc90e065e729b2c6b9245d4d7613d8607043d4ca638686a128894c8e135836ca63f2d7c5528177169144ae895936ca62b5d4497a53118a0a1b8a97bc42723054bc6389955aa5cb0e6c40f52df9f7a40cc1278ff2a51b03e494652d789ee1272967ce4902de33360b48ccc903f0f3440f91caa59b1a8c3508c3ea57700bc0a0528f8d924c92504c45914112b4e9dc8b9c956f2adc55fcabf15a60e8455c528d894a135c560528b969222d459b528787361d34467919323621bbcbab436b872e0daa55fc39b072e2afa942c6bb103141760f997429cd339a4bd98ea8a0ab1c146cb4b0ba0aa40a436b905c859b1a4c38442c9859a0b247ec432986520ef2582cb05161549d60ba937ca4a304b4c51454d8a3a168c2a6524d87421d9a923c3a1114949166238c6a9a9f071c6a752418d4a5a8a31ac6670c6948f616093e29973071c65c4029808a00a28dac1e52369004e0818012a45f1c6cb0152278922616274ac6a11d2948760439496a43713cc9f7520f8722567a8fcc6b326c947ae12a941899ff137c67f51df8942626a8ebc76f0bd1473626c92bca383044496b51bb811648f274cc6031d3146ce079945ea33b13ac9d0518f82ca5f3a8c3c5432f99455e0d092e4806700cc8ab4c7b8e5a31ea8c1c6ad25b545f60419810833b076c0ce516f8216609a8b6c06f2f353e9627a8fa4a2cb0e34b8644b78b2a12da8b1c7252b31448638d912094ff56bc53f4d1982ca34628abc01f2f0531ee3888c7aa293164c9ae513f862e58ba891c6950d3613ecab0511f8e162e2a882c05f227d353e07a8d4ea1ff050403093a491db073c47650fd89c212842e6952d2dc6237a482c28b1209433603481d50f454316038808d03b6431285cc37b01ae0364ba69585024a300a1eec1dd27e10f5e1eb83dd0ebd42760b491eaa0e71bfca9f4fd78aca1dac2f24fc1827e04f4a674fad85c2092a7cec5d522ae15c27cdcc0506dd281e2c98a069f330ba428086e29f1b167cbcc4f73872e39727b6c2fb2c813d661b5817526a13c2e35d944e9dff1adc1be95e12cd925162cf89449d2305247484ed9a39a539236ec6bb0db9357e39295ad2956357c17195589d931204948847e924b19fc4924ec58ace451a757c0d70b793a461d0830f2f71206635188189d1b1aecad594c49cbb0c3c8974e5b8e360e6c8f894bf226139563b7839127761932726c59102ee5aba70dd4030e61379e2fb979c9bbf1aec1df4db38e224e0c6d988c89bb71a946dcc70b2b1136ce41296e69b631adc9a54daf8be25b0a6d6c6a50ee936ae292961525150a4e35282929b53084c30b932c9b4f3dcc77181671add369604c8597219a0a6a41ec2f5107918d62f894c52fc618d26d1c69b0d2a368616f86ca8dbb51ec36e463b8d7618ea602c08723750a2660282891b6d367e17d881d23e136762cf91229b370a0c10f4d998aca4e926cbc34d069e0b841a34d959e9e3af40b38d3a9b273f641b38fe89b230bec81b4d8f8e2e35de38591d6846f1ab411b4799809610443cc809c9ae317bc37694770d2d358e1678d4b8e065fca2e3c39b2af24d9cace88c90b8e2094ba14d498472196a6a0c55529c934161cd876699e70b940f28d0509fa352c6a48cf305ca07946828d41072213f41d69487067e1dbc95b8729262a1c2419483ed0222604a3b4c8ad0ed1353609f85352cc935260f284fd0b7a4adc6a0876f05ca0794682839101aa5edc3588ec905ca07946828d4909fa16fc0f282e50afa062c67583290789352e2df818b0789352695b807500e6079417284fd0b7e062c1e287291aed350617281e51a0a13f41e0818b0b7d34a626c931e9a4707240fc4d05837e3944a0e4cf383ca0b9427e92c527e2023472892ce998f05bc9f94cb982da5de2622c525092a54cc29e428f8bf20b3c359823713ce016c151828e9853190cbf84c0581260a2475782911d8911063b79342853b0a7422040c38aba218443187770fb210f406680c303f12f7627285cb0a8610f4c19855c977313ac24e4029805249da5d7c16f254a45b49f9497f823225fa574c4e127ed293e0759422949306fc02c81bc948f017c02d81c0931f02244c746f18eea1bc43074a3d871609f4c28802d2bcd280635895ce93df04940cb497780b257ca4b0c05901692546b908bae927b28e45a38b95170658f45c6490b8d360ae427b948a91b7311c63a48d78b665cf246ac6af29ad230e01c828505be549a44fc607059d21ee43d889f1a2609447a6489f84b6093c688487b9e76343c12a8f36907b19d435286bb2a72554a41bc6b104fa0e2c15c48198a0a1b7240ac81520323f5c1288d90902b34a46a5825f1f3520465c38af92aa62e223f2c6f121a11f8e1c981bc8f93165c9c547c7ad8a1b7a3cfc037004a0502379c59b2859191e28884d2828f1e7c323839107ce0f8c3ac81b3024a051c09f86f28f7731142cf8c5e8c8f049432383488f730e241f3464783360c541a687290c8d1bce1a482d507221b14bbd87b9060e035c37947b9812201cc6a48729048652bc80d84010c421964118869105711e7ebbd83490de60d2403986c501d61ee41f3879f0f76)))) (q (q (ReplayFast.packedGroup 6 0x395600e8e549dff007477f4d4d803a3532a67c01d299d02fe00e80bea32300748c8414b803a052a9eec01d27b9548e00e97dc80f3007403c551f803a6152a57c01d295d064e00e8192a6af00749ab4d01803a3402a8ec01d3031546e00e97e8aa330074b45550d803a5e5a8b2c01d22c9542600e973aa037007480d52c9803a4b22a80c01d2e51143600e850ca9f70074b8d54f5803a56faa79c01d2cd953ae00e9670a4b3007492c54e9803a576a8c5c01d23154fc600e93f0a663007499852c5803a4b12963c01d258d496e00e925a81df0074077403b803a00ea85bc01d216d3b662cd8ed8a9cb07d4503530da61a161aa6ec2e92b6152de35b95cea93b17fcbc6548f87224eca97dc6b701620ae2967c6a11aed49ae1c5948ea47709f4b108322a3c71a4c1c250d5803a0e340c596bf093659c2820c437258214f2803c0590a793d767ae837b2fe53d763578495059e1a642ff92b69a8f4dd46a387031ae712541678d730b0d3b5600e94352ae200ea75dce6d0e1139ce18e81409cdb007493547c785f61f1a6f6c6b12695361e8f996bd2481122613584889abb1a243af4d218aaa444a66bc74f21a91e5e00e808b007642dcb76428d86f60662137c049051a081404d879704dd265e394844c92d30074358940504fa0c8c34c8705198a01e24a9c111247523f6b9b815891bb10ac11b40e7a0ca3fcc319907881cb1a9c4c340e38ede0e441f640d58b32475a039cfd31b0e0944808401d803a2372038c35d07c501be11e866f2a3d00ae3588696803b23f4039806f0056007411580e501aa0c1c4d680710ede039c071856323ae17b42df84652749243e1c7939a91ff158c30048fd8d623c3403841659cd6334c12a8e6c80eb39cc66b82511cd901c647f88fd23c60594038806f00ea34bc76a94b71ab901d603a8255296e243a03ac071200e01d20b2c02b003a08c447e895311fd01c647e807511fe01c4037802b132e25a49678164932f52dc03a807300e201bc4c5c87b141e05cc0b488f7049e33a24b4d32d12a71a041b049439a263a840b58f5c921f01d4039890f02d63ec41288fe4921f01cc0388eb11213094475d4289928637b40b58288920f446c2b294f4920334847a58d1d04a23d5a47ec07300de039406a830900ea23fc4a9807105f60d8469a8997141d01d6820896911fa446c47f90411202254c3a0867f296e242417d8075121d23f647f90412dc224244c589070e4e1ce447e498ba5f623724b4c98b12d14bee487895325f60bec07280d506124104a4e890900ea240297dd2fb11fd535e1ca9586a11b046c84654c989b210f2a5fc56b093942362b5817aa10f1ad486c504186c223fa752c1491d4923f607280e3078618a407386cb12a6243c47e86670d760e74846416580e201bc7248ce502ca33427ffc40d2a8d3ba68468fff0c5e421a76ac07300de096c1278d44934b1a0c4d649878e9e5e52409c8131dd124362aa8ed892070e4c05886b7057501d607380e500ea01c435d86cb1da923fe4c3807500de410448688dd0ac6240438a89a508f211f49d285110cca240c47f86a30e9e163c6bb49a5930e4104486840d0856109448388ff2bde242482088dd1202158c0398071121e269447e96012e2d52e63538d76a09b07340fc49a592a603940718321073a0f0c4d2504180e201bc300856311b9269603889a51dae151c82b498780e601c44c390732f62584cb8b4ee5a9723ee24d2c07500e601c4772499d8e4a1d1a4cbc56511b9261e07280d50612254c071807300e20f0c4ce94bf0cfe039407386cb01aa0c244d289970d76261c81c49a592a6039407183c301aa0c241ce94c8933b267417d89a49dab3b5482085472099532617d90289dcb602c77254bfa1d22372a5cc6331f8552d62c89444a95b23543819374a957152c77d54a584b63512773c8131dcd525e3839435292b0a0c1c2549380c25aaaa47c27d26fe0e0c382831503ca470c9a354878a4a42ea66dc70906fa336aa40c6950d360b7c66d547f861e2cfaa3dcfa70e823ec2a3cc6b3086253caa3bc6810856159cb3f8742a2b31bfc2b39158a80752b429991049b8b17ec8ae84230c4926fe2fe820d0c45251e4df8947035206846e25093acfa500c5c2508f9f12174c8504e319c62424c253908e9ba3020c0448dd0a32b02148ca457b8af613d4203546d9ede38840d18f249b2319e46c8545f82ee5b42a2ec38b06fd514626b84a50a12478404f519b810e020c0448e0aa113158c29f5083a16e14f2840c3f1075540fe2a38545207d204e409854b0a8a4202409d0830a8e42221d5c06d09ce466a0e8c1d107560d9c40987c102f910560268414a883150c76d54358a5a14ac01d54318d6e191aa16d02d0a8e3b2aa15c05504614bde34092f6a84717e4a0fd28f1b45507619184f7268d506e02d8230a83342ec3844f65840e0b1c1384eaf81b63aba747ce8f038e073c74f4e8f9eca3a3aa03c6b10c0e09ec34b4f8782d63e1a7a9c16b1ea550161c5827d24654cae8e6932b261d481e0479562958f02149034abf83ba0de460a4ab7956e2afc5635403972a168c5bd53ffac1631c29fbd1192d364dd29f5c38906fd3dfe9f58f7f0b925a329f7c06f00a65dd29f5c5cb2d194f9e1128b02a7c741fcbec8ff686675c6c19953e181c212642c38589258a1c0c34e53d3810e) (q (ReplayFast.packedGroup 6 0x3ec27f2cfe5294a3e52c13c041007e0042c0cc0fb03f934d627785e8898734d40d584c2a77f05245e951af81da46ba1e2c1e5067e03b41e2530b87da0f9c9df82d72615604621b813f271d225e44b8730b01f495c2f3580d8b26163c2cb8adeac6b28ac2c78a2ea4eb49d42cb9634958b2fc42cb8ac4b0172ad42c88b8c95af16442c78ad6a99f4f64a6794aea6831c542aa9340afff1a9c6dc54f7affa13324ecc40d13b11bc639888bf1036223c378544b811e022ca255177826e53da371c5050d462064503955f0dc65fdc16281cd22ed5fa6a788431308e08a484157e3811e022c15c57dd8b2635dabecc397118126a6a2d89a895cf31742c88ae6ab03040c8bc5275954e163c5554e7d9cfa49d4ac057d58ee24362be7c7712905363e2cb8d8eaf9b5ff423c57c587160c6c13c8385198a27ba419c57f03be20cabdcc2fb23e15ede1358368962b07bc58a57b580720922bd8c2f516215ea63419076af4753c4bce9797827e04f49ab572d847a2d92b8bc2551eb55c5612a9028adb352f480d823aabf308945794f999f32240aaeed717172955fe0819292a53357e4abf4cbda16e09e4a4f4ad582b632f40ae4a5baf2e2b52509ca132bba296c60e418d81e64a62017c02f0319352616a8d48acdf0e3cb8a454d8e361532746c7191d19241607989048ea71bac3a951158aaa445295fc103257d528e08194a29a5303ec69455ab8ede17b2146c1dd051948ee1c5923a9ba302146e85251867a49427cec5272db13bfe2c68f9c9a9b14c46a6490b92161a5a322c3550c891bc638686f0879f16541e7437386e63bfa4c7c06d131d4a8627e92a0a5b719d4ad5529980964a6243bc1d310ed357e33d8d5e9d1b19d474647e58d664b6a3a9c7530fc925fe0b8897e940b0404c32417f839a05fa0c9ca050325547e358984ca57f136495f54a3839a528aa8cc6ad2e590c7e358831e896f1aac25b4817902e547a566d66f2a31284e5668a1303ea2b9aabfd57f155958d62c88b6c986f58d461b4a5194a24a0abcdc58d0b2a2b82b6ec56306ba3952a97d52f2db95ae606b96b8af331d643ad82b2a74f062c9d3430b854e0c2abc1c15b239e14a429c4e4d8a3a168c7264c33af06165c6194fc98d663f22bcbc58d15ad55f65e08597157553ae38a8717178d470e0ee91c2a63f10942694f038cba55f432d844f2de5354e216805f0a7d31360a0803b0836420a586cc4327fd06361c5803700425464a758275031a03ba530ca611619309e22b840a8cd319a4538496f9aa6309c4b78f028f771eec2ce8c4c97eb4c7c9454a4d97ea156452655af871256bab62d53d2d89599621896648c4f189c1595795a4ae17aabc6c35d0c99581eb038c66af0b5ed4470578395c2163c56c4c338b2230cabc0d435031e1622bbdcb610b262d6abbcc4232a015cdea1c9736aeef016c02f81c2aeeb03a447e46d98b2a1b62b32c6650d6651e4768813d2cc91e0e2c98783245d5d2e3b790d68a0f141c8bc573b8bda145c8dc5739b0b6365ca3c56f581da11326cbc6fd0e0a1c0c6cb812302b203a40f096f4ae6f091c16a82b2ae5303640768518ae4b199494ec42b23050f561ea929cae3716cc2f546238c4659963329781004e188438186fd2cc95c5e5a8839b16c11986a1c8660ae1b036c76456f58bfa5bb61238238950b28540f681f315095b6e0ee927c8c4f4cdc15b4623804e19943138623275710dc9ab4fc988624eac7e456d38b3631cab48d6910b795b4616a89f6ad8b24d49118480ad7f106ca8056bd8d4e5f121a3c6c5068d4ffe9ff8c5cad730e440c296af949202dc72856ab80720a1210ec21d0d315a6e2928708ad332ddc2c98b94ad1f42dca57568b885a1204029853e876f0edc1dc80eea5df0d2c1a783b725dd496676f9258ad0316f4b3fc1df0b1159c63818fc10a7159b6159941b056d3b7e76f8538accb441429e565facca597c62856658aaa5b6ab2cc125033559062d194baac5f13f416c80ee9db3163476c56218ea258329acc42d26b136963558da4ac1f16443ba47b9875a1ee2b05c59128bd352639482d705b23522b02c3f50755580ea4c8352abe7090cbb755e788364dbe2ff94ae8db3167c385936f0db2222aaf0c74d22b5576e091834e8db31b643669658ab7f0ed40774beb8b3e15545f555b187165ea206ac76f0e2203542f683950a0256741748920ab5f4b24a8c529382c24a4aad6c49b0d293d6605881be914b0e8485e91b1114a16647ac49db8b3a276a45ac1770b2222d2acfc2fb2dcd56763b781d6ab331a846dc48b5919e46c445a4e55a8c239548eb40d581aa538aac4d445117d561617b96e6aae31b1c36480eeaadb0adc87a941aaad356cc1a955638e1a5132ab0c6a92d711fb63f69552aab716546bb4ed98aaa3b62434c8690aed537635c94dca1ff07b47b64ec79d8e43faaa2c5ef2a8d54fe47e83489e8f1404b4c46398c8618e4b9142ab8a7e070c02e82aa9d3b060ca8648f791ee54fc7a3816b1d3954fe47b8d0eaa73166c8994f999f3252f2711ce23007e03cc91655378cea3ed288ac58d22294bee1c992faa4bf497c1595531aed606f2a95c1dd0379525e0f7891c803b0074a4b5403803a500a841c01d2105481e00e9206a86b0074a1a5105803a44129f0c01d27c10cce00e8332a24700748914fc1803a3f021eec01d07b9) (ReplayFast.packedGroup 6 0x24d45848679239622fc447874d31752c2633c91cb10361d343858af50d4e2c24a2c8afa96132bd4353867901aa2bd4353867931652b663a6960c8f731dbc1d695f503061ee4ace92392a3924d646e8ad9173502e649a953d2ce602e49c798a695b319e446e8ad916422c2446e8b2101ab158c06a4b0996e2628c5c74ad991ba19e4388874d1642585c6bb4a9f8cf22a7a533ca6715b245346164a9f91ba2a7c5848b3316062e54c5c88c516ee1dfc5624b0991ba2a7c5848711239622f442c98af165a089486886f5164a35665b78b3916d636745154b258e222c248e588bf315e22f442c874d2fba1d3459f8d592cf22dec518840522422d445928b849ab35864b064b2d95ea237454f8b09315e1c443a697dd15f52c9629296b903163162584cb9b16e21c443a68b090d565f745c74b09965a164cc5b4ac585ea4c4254fcac50ede1cb4c5e835d2dba4f9c46e8b33153e158c6ac98b51bd12a7e3a98a9f1612363c59258bd958a23745cd58b9aaee1cc2562c72d2dba62e48e588bf111e1d3446e8ac5317725342068563274a49d4b0658b98e5a5b7446e8afd315e62cac5bcb211b7162d655a809916ed62ce6dc98b1952a165c57a4ac5958a62c434f8440b163585c6dc58af8d521a9c57a553b8612495ca9d545ba8b61494a5758a9a42e17a2b01c3152c060e02c49d8932e6d514607c94509a6b34d42f651d5b1525d848ea58a99f7a55e2af8c5992be15c4e2de833f2e25201e0768806aa6354c429e57978e065e5c29e551daa3a62a428b979ea0ab1c0c82a4445888a11a47f358ad8a723b7cae558ab827e070ac54d5f5030660c42df56af87225abac53c76f2f2947be8f792170691272638589c8b14b0904a52587988d261e2985c76f07224c2ac51c5931b7110be217841d22c962861419508aef3563cbbc589fa8d612241b4589d96b22d54a738b48896b23143bf88bf109212d2c4dc6a3262162663bf93109f7b1a8c3528af49ad33ef46b4825b20654c3624a88d50646368c27e80eb2619242e1c5827d1215625ea8f805d106d62560ef80eea773125446a8da32ea613c49dc44b5896a0d0c40c5893a872090492f5569aad2526abb2c7512ac95a9ea1c96a6958b472c45e87110e9a2b145908d76958b30cc56288a52af945362ab914c9f6f5d947db58919a72443c6bd588f9a5a34c42e68d0e8607034c06f8302afc3190cbf0588db11a1c22c2fc08f0116034c06f985eb11b087c85b588b88da134ac44d17124aa0adac43d72925e946a68d48f649ab354f42f64d3f9f2234fc1278d5896370bec58d5885891e03ba62bd7fd18ad620e352987eb10333140cb4c579ada1a625ecd55103ad0fde1fb83aa8617016c1854b1b85ea2c6a526c26b09064aca391c7231499292e38186948e47156c2aa8a4a8e431c845e4871f17b11c86390872318ad61163568249308a26fa699cf4b1d72059c699587f85ea386ac2ac66523055e6e35286a316452b9ebcd8ae6ae43143426742738eb209ccbc59720ad9b5b343ba56fdadfa3b22750c2e530fd102e205803a9cc310b49c74d138d2e1a64302849c92ef547c02c883692bb25844bb80db23fd058e4ae8e611a26058c750535b8bde4d6a5dbd8550701102ea1a840a96672edc59948c39cda230c01d587fab865dc42c255ada3b2023c73695ad00752a6e0fa8a9ab04b19e48ea55e38dda578abe6c5ef27d1358e27e8da298431aec9204bf9af9a1332575c36b15d642ca54dc1ed15352f9635286a1162d2e965fc8ba517c92bae13581751ac5297e6108a5f03ea2baa599cc3f0d562cca635c74d0e9e31aa568c70d3049297e52f8c2115a11086210803ab0fb1ae4a56587b8bfe4fb4869865ab0cf0dfc1e197b386fe07741c24b318d4a1a845984ce180b2093250bd867142d335666a97b319c161e623285ec8d0b181c3425721a8e200ea6abcd570a791a167368685011e4762549c9ff286a1612547ca8f0d762a4aae9c18b0a56126c2c4524581da574a7fdc62d0c563fea5ffc6051187230c8544bf997fe308c1cb8bd48d0b39b4347868501be49124a8cbf912a20e84b908be0ad3b1d34b4e440b8936102ac3bc401088e368ac25d84b056561d620584470892368ac39d0d30cb94fa635792e127d21a52c38c51130df1abc2694c2183de07b4610586b8d461a8461e4d578e06355c85b58698aae5feac33ca8703e6297ac32c76b0e8d30c62ca8c30abc71c34af153ff806e4ffa52eca8514b961863218696a3ff113423c4c67a3fe319ab52c0eb1b45581e14294a4a7ff126cc2b4c438b6a310a36ec7190db9491630291d921f21b2a854c49325c131a627a869898b35a942c24c4391b641d2600c75118012c8635286a30d422c823ddd0a90f76199c62196068f771eec634859b18b142a6854866727fd42a63dd8c72988f42a446dcc4711b649142cd8c5aa12b411c807824f1f9d3b0673694a49cd31abca524cbb89264aca4a3c9471975394e84a82511d813356734816d02ce394a669ccd3049e33526cbc5f71b2d5ecebd98cfa928f251c128896e9b4b08946d258598b2e5832c2ad4990691613635784d0b08b600c6148948933b1db44ce54d5a9aa18b4317906aa9ab3fb43158ff8a94b033c34b53e985be0a128ecc6970d3202447364d899f0a36240b38ef89fcb47649f483e89a5f3f94a6a8d2f04aa))) (q (ReplayFast.packedGroup 6 0x88439888bf111e36bc2f9861524ea10349d2855316ee3dfcae347e18cee1edc3f08b6f2c322ce438b82f904421c2c3a98731117e22f4435960d217a2bd435889190bfe1a84868887d0dea09f419197c109062ddc35c899b1ae259345b6839505d2126ca02805b102d24663db82f904422ce438b8731117e223ca048b728fc319dc35087b716721c5c17c8221219e103417c82212e0617cc93a96150fc24e3a3dbc6790d4e0be411085f30b2e1edc55a47e1a4f205023e6c48313351ede17c82210d4e472c45f888f0c2a1034a1e8f8d2c310be646e87b705f22dc23dbc8dd05f2585c46e82f90cf21a8c6dc8b9a8de30c6c6c746eb91d256ea1ebc74d18010be617c8b7705f2035455383d703d62d6c33c8af5239623244128a2b03da47ca1ebc0d50cf20be45538b5b169628ac0f692e485f31bc417c831507ae165c3538679156a586493a91cb0a4a22fc44797911e26183c74e85ef0e525a6a1ebc67901aa1a9c6dc8ab516d21bb420683d70e9e1bac5c687310a4a4e949c788bf118e51cc2a981370f9a222473e8b9485f3366c14387b70cf21a9c3f0905b0b2e49d448d8919156a14948e5839b25ca22fc46494e3077e202c412859909d207348f8858505f20bb40ba879d2eae4e348d3831104e1416e3a88db907ad366e3db86790d4e1f846cd8ab527ce165c2f94d9b8d4e1c446dc839b0efa62c23f0caa32fbe2d623dbc0d50d4e19e45528b490b2e1d446bb871516b91e8e35d8d9a8de31bc482d87a30cee49d459c87170e6222f4464882516ee22941ce8b4b2d2607ac57a46f1a0b61e8c33b80d516721c5c39888bf1192209485c87e1106e548408482e90f6e1bc41e547e18cee2bd4c5787e0a17323743858daf10f942a62b590e2a0b71e8c06a8b5a8f471e8c2cb905b0cee49d45508ab523960e7445e88c9114a2094551969303d62a523d1c6a70cee17cc6dc86a70cee1e8c0f593e6a0b7035482d85971549416e82d87170d4e19dc06a85f31aee08943a88af303d62d2282dc0d5166d3ede1358a788de30e54ad846ed8e161bc437686eb28993e362b193a524e93dfe0f68a2a8f471c2c5ac9577156a1e8c3984f5d862a5a6a6d7c6a11b5d369617a8da49dab4c7499784789d8f592ca6285010b32557274ecb730b2e2ac26d7c6a316e136762b1876f03ca17b4c3c850f29c1366e3358dae9b1f181c6cd4d4d8a4a4ffa52dd80d14b52c260108b0894071ab45014ad78b1a2b5a6a3c76f2e35346e30290a8985b4564a3b4b3388625ce236cc71b0db12cb635196628c731ca431c49458e362512592c13d1a990aae3ae82aa90d31644434479780b21e5a584c0dd2f012a161e38a8493ff27fc76a4a9f9eba351a503c1cf2329280e0769422934b1c6c7c6497d81b64f824bbc5991efd256e85c828c86e702341b949359d8e450a43ed44516951f8611285f28f47165cac445f58aaa557a17ec6b12a4220dc907808b015624d4964941d0e0a39b40c3937e83d709f4a8f989712ee0084012938f028e1c14c40937e828f0c8ca0e849c81ab051c06a838f11ba1cb45cd898116ee25f433b86a70bea2e542c98a390ab61cd446288c70efe22249888a072abe206417482ef05fa07acbfb87a310fa1ac4bfa82b3057618a44d247b9918e222450343eba6822e0a1ebd59b1aed0ea670c85bc847f1a0c23d414791ba1cb49e085f501aa08fc1f587110d620ea44ad8b6f0d421f8417483d71c3624d435c8b4b028e1ee23f0c0d5047e0fac2fa83a916de256c358920f239622f485e838f11ba1cb4a9082b305762d2c13b827b015642dc3dc89a50fc21ae4348957125da5c2c5b647e1a16e17fcb4793d9006e1ca499295ad21c6125c33180ef06565f923dcd1cb117a42f459c924d16d50ea606a86b10bea08fc1f591cb118a1dfc46e86a721b2280c3f082e905fe4ba41eb8935075258fc0a3c6b107ae24d497482ff071e501c0a3829f0d2e6024b764147837e070c092813f1cda56b434a819d028d0ea635391cb118a1dfc3dc93110d721aec5a88b3f280e2e441d082450bfe0ea4861905b08c23eda49ac27d2476341cad884f71d391f8635890d914061a9c1c7952105660aec13d80ab216e24d43f086b90d2256342cc858321251f86c5190b70e5a269431485ff0e521f84384832b06760f8a4d2d1712872269249ac6a730061ee435c86bb31461f865c883a90bfe198c32d932508ba53a23dcd1cb118a1dfc40c83bf16a20e8459f45f5ae0603521f5d7032c320e3c2fa91cb118a1dfc45f871126521a845a5952104fa0ba41f545f5ac325ffa1f5c3eb1c361aec5b9423f8cf2035446e91cb117e2314424877f16e25c0c5c7838f0d621a8c988850510320ba4b2586b905762e5c99280930906452206ac8dd126a0354599867916ee4f9c11f8b950b2617ce3a995e31aed08fe06a8a9f1606237449a8b330cf208fc2f9888f1152158cad585012d6d17ce51c93e70cf21cb430a840d28e61ee45c185250ab25bdc8ea423f91ba24d406a867927ce1d4c5bb8b330e162ad42cb90f70b2e1d4c30886ed28c5035654f8679239623143f588bf111e1c4449a832116121aa406a8b25044a2534aa990d10be617d417a97a70d8247dc134823f008a346c3f04b258d5219e48e588bf111e2534b3c8ad909525aca56cc67923962b6445f40d5926a2c24354867901aa) (q (ReplayFast.packedGroup 6 0x1bd40f381bd02ea5b3c45288bf10d61abc6ab95310a7a4e3c30380eb0a36368c241893d212656dc2bc8b8883cf1bd421286f517fe064ca30813f027a00ec3578af11d3239b48e788a5118a1dfc1d78b430dfe14942da827f03ce06cc26985012a222d26357949d08b261ea13fc3910d5e5184bb581bf224a4cc413f984096871bd45ff819328c204fc09e803b0d5e2bc474c8e6d239e2294462877f075e14dc48c85b51686079c0d984d30a0211bc22b951130e64fb25a1c6af22aa53d4c20933095e31bd45ff819328c204fc09e803b1cda0ebcabb872d0c122bc429285310b6a333cb3c8533168603a407586cb0d06422a5a1c6f503260e4409e813f28c239b45ff803b15e21abc1d7872d2ed606fc892827f099a123c077975100e12bc6396872b0d5e55dca40942f092a4764667895b8d720f16849958c875f064ca3086f5072a0ebc1e283cd076217fc5a480db224a256c0ba8d1b27f61ae41df893c878b0ebc1ca95770326518437a8391235e459c1e28b431f822bc4667909329c5333e5fd8b95259e16345c64b43aa561094a9843af8326518437a83910e5a1cac5a186af075e333cb6781bd238e061c7604ccf827a04fc7368e6905060ddc600d0b71d752d0e396872b072a064ca3086f5072218248d783c50d5e2ffc1ea9295114a52b45a18c01238e333c0de85312f52377cb2f4c01a7f61c0c38295d11d7604f47aa4b43917a200c51a8b4316fe39745aa48a5a3961cd4398871711492fd64c28903041e4cb25ead52727da2f2e141803a969355c459a40bf87221c14bad86070c0a02fc8b290c70c0e181438286af27d602fc34984d0966b1abc9f6869505026212578c6af092a235457895711b452bc624a81850b0d09fe357919d25c24fa434a827f09e255c436546f58dea182454a97032cf1224e01c95a08deb035459a8609152a064c1c882210e6a1a8444986f70dea22f442c86092a9e2bc46ac8b7695e3064c39a88c7111222f442c8803118a1dfc578955f1692424a578cb95167e28c45bd8405224244bc5a88b85072a2bc25a4c6b110321ae4bbb94072b592cd6304970315291b8e4638889118a1dfc45f884926761b8a57ad0d122c92bc60c590d5027e524c9c74aeb88ca11bc29b4a95845a0352452cbd50aaa2f2a3dbce010c6638d2375d0850c663ff21e6d1470ac624620d2caeb034a23520c9c6730325069640786b90dd5064e0c987b7034a229438b87311192209445e90bd10361c3454a8af116d21a841e68b03153e2e34c0594ca879b1cc4462877f117e223c357924120b642d435c84950a0223541e684cc95e31c5c39888c9104a22f485e86af15ea09f43508db90b222bc4b73839d05d235c4afd952095eb1c5c39888c9104a22f485e86a11b721644578956f2dce56ec2cc82f70d7252b457c4af196be125429293551b1e16642ff94c516c92a565528ab52dce56eca7382f70d722ac4be08a94914b1edc3869577168e2a84398874d0d4222f440d8775217a164476385ff15e90f362069544834b229414381930f6e55dc39888bf117a232440d880b217a200c4128af1166a2d245fd8bf521660dac1cb97ab061e44e41e683cb00d6081c1638101180a30040d2932898032ad435f95ba97eb1c345a78aa30d42583a5a4c49515d62d64b7d8f7f31392cd65b48b4925162fd460081751a952bc60c995770e6222f485e88bf0f6e2cdc5a38b35073652ec1df93290b321ae4a5690c2914b064cabb87311192209445f880b117a1edc87b88a517ea4564578836b072e1a841e681a51ffd45660c98ab70efa2a52452c80b114a2bac578caf12b0a2d62452cb69114a2d2287bcb37168e2cd4ae08aee97eb2fd45b450d185062b3282dc731117e602c82d50c39542164459e505bac1a33863a78b8c832719cc0c94b098bfe1abc54f8f8d092a489c947807b059e09ec01d8b092ae253d49bd419383263384b8187b70e1a2ad4abb8b950b2a1cc435088bf288a2d6454f943f1719338682d819319c142e6b138ffe99c31edc3868b95156a2c0cc5c86a50b2a22fcc2186ed0e9e10345c689e7223233849c7505b8f6e064c35784410f6e55dc5ac87510e624b3c45f980b111e149424a8c4530ae103401a97cd2a8d3ffe3868bfb11153e36057842913cd3dfe35c807a9b371ae4be04a9f892a0c8c91d8703153d2a9e13e933f283a4f549644919892a1abc292842526aa5fcc0ef96908327064c48c91cb117e1d3438686a12c4e222a0c9c7b7239622f485e88bf111e1c4424a81930a4a4d546c785990bde44c4ac683950d7256c47ff8c4483271edc0c985ff1cf9064e3db84950d5e472c45e90bd117e223c38893b90e0617bc302860726ea166489883952b321d54307840d188a613429e838900b2064a48cc74d239622fc38686a111161edc48c85ff154e366c2c88f7f180239f45a74f7f8f6e3b1e59e8e7d8a4a363a6cdc7b7154230045514d8f91aa4dd435c97269803472c45f880b28d60da435c826b27d924663a691cb117e1c34350888b0f6e1dbc55389190b2230048e588bd1b1e2e244528b549b1f472c45e90bd118a1dfc7634c01a39622f485e87b715eb2cf45a194c50a4a60e2553c6af088124665508ab12af62a8a3dbc6090f6d21f613e97c10d92619a2edc55b0bb51f8613e83ce8f6f19dc3db87e116b62ce438b8aa705f2) (ReplayFast.packedGroup 6 0x21f485d936e92171ad42fc802d04fa08dc48582cf312d576ebe48d04ab830e24ad0c3152d4e580aacdc67931054b2eb7592ca9df3150c2a58ef8ab33149438191510cfe1d64ad390e32649562617d9588ab2b14a4381853f08662f52ac4c2f5162d56168ae93332c461272abdc229044e00eaaaec3570e4e0d82aa3d82700f9396e2cf8e5a870f53cc1c34ebfa00a151475f55238e1243d40989522aa8b01b404484df233d54ee3ac84d2aa730eec3338412aa0760dc0fa94e1abf22d8a9e6c76d03ad2a16a9281ef306d285650a8a8503de307a9d3c75b0eb20c148f3918b0571484629293591aae00ec2289682a1cf3f0429e4c67aba24dba586cc67161a315268ec16902d634724e4c74d139141262aa95dea07f1a84b6650118d5e4c349dc4e199c3216fa7c8d37f0e0a0c8a6b8c6f71f6e35c2769c8e91a0925369598a0328150a6e38686ab111e1fec445894d09660a6a766c563275d235e46b93a69d5b34f4b71952c9ccf016ca139211055e4382724c4ad21ce0eea69fd439314a198269ec4d70942237a695c7b30eee152c2728d3d2a053466022807d304603ec7a84c67961a319a673c15b02ba008406b90ea99a333448244ce585ea0bec50e4cd1a07e3b4c2a18ecc921324246688ce5049e34fc2a38ce899cb34ac2a38ce699a33e4412d82551d5933367338e49199a34640b78ce4999b39246668cd0948b2a24522839d14b133b67e99049049e4042484d4e10a8e3ac44848cec90274f34409553188f2179427c92f8aa575fec537498b931634baa8fc2a90609547617d97b0a46303b49185511b00655441584d878d76361aa74d4710939538669f8faaa9bb1c9cc3254cb80ce01b46b254ad89d2139c83354938f3e0504a7d95daa8ef13c4365546ba16e420c2358538a2431bfc89054638a6214cc23c5459af5a14e23d0c4fd0f4151367f684e51fe94eee33c83be98f301ac1634c77a932503a637d3bb18f1314e6378c7718f2314c59890b4a87f17f49ea9472a84719f4bfe83c51ada4de2163c207058e3012a04c42b2f2e18829ffc56722814fa6a1c974506fd4f861148435046d17f635a85fd044e18929eac7032b1e42da9a0c74d2682591c2aa86cf2c21422e87a908a94f707bc53d53bd8e9e54e29ddcc6f2bd230f4629986b18ee14142cf9654a76b1444c0953abaffa4d529cad7850ec94e26356974a8b8b592c2e294c4a6f71a9458053318bf25292650c5252661327e6508c9ea6635854b22530b8b3e17549da94c4a24713cc89152e5a7565e5a967c20d0cc118f618a863d07014a2e2ff90d330c13dfe3948f7ea4f324543418fb4a41f1c34b5e51f7a402568c9ca50c9a1925daa8eac59f0e364ef48c95161844a2be2630cc6122c250a41a691c781d205628d7c707062e0c6476f85391aae05021a3c727068e0d228d3c225143539ae12a8e6aa32b5fcc9ba931b03be30541a64d73892a4dd42c386ff0e061c1ca4c8d730699191618a83ad0c8a57d2597c79f1f392a762ab8b2c94472cbc51181ef15390fb63ac875d07d945ce09e8ebaa2b304fca49853ca27310a405689e68af31abc2bc4e61827e3982892c72722431c0c38397229d435804aff834920e63a849dd440ba71e04fc09e8e6d081543de24997a0a1ab1c3435090b4a1a35bbca808433027e14fa863c74d2ec5430e18a933e9e171d3478550b58e3e1aec85a424d80b6093285ac59f2d39422ea17984a988f16d46234a5bb01a296a842c74d17412f9e5f38fcca0b71abc9ba84951a953ffe4b5858d12c930c624a911913ce4fa4011824c94b7296c56b8c309ffb123c10e4f7fabfe048c6304f558d724c92763c27b127909e613c94009d83077c19c4e69815662aa72ec0af085250c271ad78930a603ba6acc3ad2aad355eb5f951a97f745149c493ae97eb60b45fd4b0b871a1abcac98af506b71abc20f849309990c0e05f86af032618241ad8d590aa62c2c1c980b1060629446ab93c3037e5ddc0928e6d262a2fd26abca5107260c0c357823b1ad21254aa782311cda09ec4c297512a752c2e1ad85110e5a02fc0c9835b1ab20d7c3579593060a154c2f685e70eb6515c6ab8425228a5e0c92b84cd0e0e43ac247860108f212042df97fd0c82079470c8203161535a605695949ab30d6c35781931ab202c46b1c4250c8d35661ad85630e5a02fc1af830506b61abc304867320ee14446ac9171311535661168d689aaf1abc24a85b10b66133c05380ef283e1c0c73681892fe5352e6b1869486b719cc1ad4ccf892600ea1adc0bf03261cb41ad8b438d5e5f52578c0f30f31294605883930d5e4bec48193c3037e09dc13d92f5024a0c24267946f09a50d6e48c80bf0d5e064c39697cf017e1cb4304822d06b616d45289093044a3efa528ca1b15e6294457d493dae2227fa452c51322951bd6331845d0cb502fe33980be87cf1abc24784f10999079e8b983e6817f02fcb8181e6875f088486741e78dea10940c986f5017e4f0c09e839104fe518445288c50efe5e84249803b04f6501ca6e8984817f1cb405f876f03261bd4beb835d261502fe0c983910dea09fca3083af03ce1abc05f8af50a4e107c2bcc49330e90f16224987684ff04fcb6741e78dea109413f819307221bd40f381bd02ea1abc29e853f271e1bfc49e83c50d72527422e987a84ff1bd421281930722)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36540b692191ce9027e0878d3b02223f7c04f8ff304c211bc7fb4cd59a763d3c286d1b309c736540c6c16d19a9027e0888fdf058a043c69d8067021637d401f80831e9e03c4a1b8785013e3fd427481cd107d027e0788111021e042c6fa8f4f1b4a3fac69d803f286e429c3c387910f1205cc0338fdf013e3c440d181c7031a241404d897f01ee3fbc7ec82871cea139c02f8fed0d261a2c5049534813f1e1c3c887851b4a3fac0888fdf058a043c69d8067021637d401f80831e9e03c42718a05107e3fa40e48ebd0256027c2538fef0afe392c0ce819f120a0dec7ec409f813e0274145819f28263f62271c0d701b2034c27384e31fda3fbca34857f0a1a440a6d2c1111fbe0b140878d3b00ce042c6fa803f01063d3c078844f1fda139c2318ff3286e1e1441f8d5d838e07246accf1119e7526475e4cd99b2a33568bf8e7498df53e473a4c6b9e9e34ec6ca816d02ae39d24dfc9bf2d2d314e38693ac988f1f5407e85d316170bec0fe47ed85ea08943f641538162279c5d584950d6e2354a0386990e061c1437e82772fe62c2c9ee8152976f0e4c8e5839b117e232440588251eb20f2c1748175264626125d5c1890a5a5fca15ac6b107260aec15a80ab1d8d2cd60f19302886b0a3c2fc82cf04f64e0421a943494bb08b41828fb4942b285452e4b0b8476496c2c14ae5b09e5fa2210c5f929be17e4ac8984f07264f0c7ac812515ca4bec11b827b08412b96c27861d21ee55ea553c02d154d2b6e12a8cd88c4f5d443134ad386c24482547c18b24d64d4a1b9c38f267e09f4ad8923b1a360e0c27b90e506e52a161c786b104fa56c491d84f72ea643943134a238d6e53d4ac996d8943f1ac499f827d0e0a5292484c74d0e1a3692448c58d11a221c4b6548158aae47da409c0fb22f11a265d583031609195e4848d2e8c8b204c77346358b3e575491745b180a2132c8708511284d15d62bf97ea88530fcc2538ae929da02721d6c02325d509ce04392d2835b43c46794163a6ae616a051c56b0b6900f6051917b050600f4c1681630bf206b437f827320b60354b0a822a84ff352c2c1427382c61ab42fc827323a645ec141803d02c617e435681ad0dfe60b413f4273a2f60a0c01e80a302c617e4356982d2bea03549998273032e5614b52427387120ffa0d6c389062a4fa41d695c11ab1058e051982d045a03543578645007a1a0c1c4917b05060c549f4828113a257d41d6816306920d4ca8292e90dfa06b4010812528d626b20d6d05b045a1a0c0d6819701d61b2c5ea89ad23a246f20d6d5d117aa51dc5854163a93257d2051c38922f60a0c18a803d27d22744c1683ad0c8a028cae086ff0dfa06b422092e902c660c42da88db04e60ffc217862487ff5ddc1154273922a1a0c1169175202a093c7ea416387fe2454341822d04e64ee42da88db1f12058c7ea43ff91ba09fe820822a84e72b6cbcd89152b92314c84287751122286456941ad875a00f41c4917b05060c549f480a32b821bfcafa949905022744c1686450eb21ab4344868b0d5e578c0d6827f04e6160cb3385bc84ff08b434189152bc609fc2c185b107d261b440a8a191a6509fe4f79392835b0eb43229831035a09ce1168683122a31bc2da88db188e40547ea8b9d27ce18cc31a4163950a28da051c3ad07120c545db403db05a1ca42ff80a30cf200f4547917b05060c544e895f5075a0e24384813302c608b406a86af00f649ec22085b52c06526431e864307c209fc0cb80d704e610a426891a12c7633545368fd5209e096c6c6427380760ffc139427f8d5e42dcb6780ad0a6613420b1d82d0e520eb41c493792a32190cb0140a3951e00f42ff872922f60a0c18a89d12bea0eb40b18759264a1c24051827f089704fc85b427f8a6604cc39495b3032e0d4c8e885312fc1028eafa83150bfe1ca40b18709007a1d64992876f0c8a2a3c635917b04d660b41d680a32b664c5c57283530c86546411695c916621d5c40088db14323d241498a22814757d418a85ff0e521c2401e8759264a45ec14189d10712060cab881c3014642da0b1c389075a57d4c1695e3151e17fc394831528320eb4c168a8f22f60a040b181adab3a0c1c088979482c70e241d6982d2bc645ec6ae803d151e17fc394917b05020a0c18a89d107121c242da90b7085a04fc29f816301de028c0e141638896524423784fe807b45ec1c4868b0ebe45ec348868b09062a3c2ff87292bea05d4141831513a260b4322876f0e1251c428d8133007600f40cb80eb080e058c33c81ad117e21acb13857704fe2e346ed8b2884ff15dc5c68a7f26121a9454c8b2724c6287c0f7890c835b472cb2f873482c7236c5728b931716058c02d8de72b922cc466b41638aea058c09b95950866154c269850126e5058e43987d3146e06b4559403dabea0c542ff87290e1204cc8bd828313a251c401d803d0ede54a4140982d04fe0c1c3488a8f071219141e3819f03062cd48c8813f11fa5d64bbb922301aa236c0b18f7d1b06337c77a4163b076058c36b865694332864580427f951e17fc394831513a257d41d6838901ae036c3849471080e42ec13f8af4951f17fc3948f5c902b2a3c40a55e3a4520fa2acad5950a71577e0f293f0998b1c94b2e4cbb8d4a5ad2553c5f92b220e2c54f827d268e0c8c65d8acd29e660f49bf8aa7198a) (q (ReplayFast.packedGroup 6 0x27c7f884ad00964afc429882d29a5001606581551fda2b1c6fa84b11fd6027c7f884ad000912c623584b0800b3d3c04f8ff109b203c406b8eaf24ae17042b5850910a21f04420879119aa33fca7c80051fde39d42bf90f724323c44747817a89632b1c0aa8fed01963d3c089cdf51a7600fc04f8ff109b203c428681130c961e4c3e187d91086214c17491b30f0a31bc7f584b10a12353c24f84a51af33c442e8cd791fdd12c6041809f1fe2136403680f1192e17042e891030ad6335425284b11fde15fc78881a3038e07dc0be883f0732437266ac0f101ae53e404e8cff1dcd31be8d98787105600fc25694d2958f032c0aa81070c9621e47f581091fbe027c7f886db08d23fda43ccf4f02123f7c0838d3b013e3fc47f684d900da03c40228fe100fa18a43c28789104e1b5c7fc92b71fd2072cc3191df10f23f62325cf4f1b4a34ea0aac09f1fe211747fb81551bea04242c0c6db1fbd055606d845d1fee11447f5809f1fe212b40aa8fdf021a34ec56386d31ff243947f5809f1fe212b404980cb01e2192c2c08fef09ae1424574c5c11d5d2b1e7a7885310a21e243c8925b18dd1606c37857a8197027c7f88ff5019617347a7415588ba027c7f886db1fed032e7fa80cb1fda16046fa8f4f010601b404f8ff109b603c40e6815502fe467c427850d0a1234ec256810d1fd63f7c36d84af88da3fda0aac155013e3fc426d84af1a7604347ef82c3057e3fa47ec8ac710a621448cc88410d223fbc1fa84a52f7e2ba4242854b1e2215ac75e837b03392b1e04f8ff101e2142425288798d223fba257c1cd02aa1ae404f8ff109b603c406d8c971932143442988790a12127c25284af096212b47f78feb29121a442b582c90b5a5b7c2d5450d80ee035c28646bd8a6a3faa0aac09f1fe2136c07881551fde0fd4252977282ab3fe45638fdf021a01b40aa8cd48a1b1e242864155958e3f7c7a781cd021a34ec04f8ff109b603c406d86bd0d8239247f5815510a621e428485ad093e06362b5948882ab035c8cc878902aa46cc0c68ebc99ab3d3c041809f1fe2035c0bf878519a92b1e04f86d71fe116060658fed1fea027c7f881091fbe16045638cd98dae3fe2563cfef020e34ec04f8ff11fea33645638fea99b334f4428884123bd2b1e7f78f4f039a04247ef81071a76027c7f88cd91fb20afc563910699b301740848107214e0a8ca9a861d2a3116067a781cd02123f7c036809f1fe2136c0788cd90f124f4c36b8580a0831a447fc4cd99e9e07340848fdf00da027c7f884db01e21b6c36b8ff71ff21a447ec93d32082466466c50419e9e041c69d800907e250dc7f584691fe5336604f8ff102123f7c36b8ff9020e34ec45c8ac78c525d4a065cff5158e33647f780cb1bea04248de8fde81973fd45638cd91fde032c69d810d1fbe0b1415f8581a0823fe2065c0cb01e23d3c2c08e7502da06a4931d2ad2365160666c8fef0196027c7f884db01e23d3c92d87850f161e3443a87db10ae142424f84ad21c63fac2b585ad0d825ff42288ff90c963fcc2c0927703463c4292dc07701ae498c8d94cd9813e3fc426d80d723ee214c428878910821e4492d8fdf021204346fa8f4f1a761294a7c8cd92365498e8bf8d94a4b7027c7f882c3057e3fa47ec925b1bea498c7f5845323d649ae22a8d3aa4c754b4955856b0ade067c1468f10a4b70ba40838d37013e3fc422991df1fd547de04f8ff101e2142425284a11bea3fac85dc10921763f7a563c09f1fe23fd40068df5020e042469d8fdf158e1b6c8de8ff71fde114c69e8fea958f34ec0338f4f013e3fc426d80f1109e474c56391751b29474e0338853109e1e240bf800300f946f604f8ff10dae1b6c7fc98c31fed46862288ff2801b00347a7517b958e45d6a4c8f10a1771b6c7eac4531fed27ee2298fea801b020c04f8ff11fea136c7ea882702fe00344fd8fef094a121a4fdc0671a76027cbfe845f08c2179c7fb90ef0cf227ea7eac09f1fe203c43c2884f0a1212b47f584511fe6115469d803f27ad3d760348ebc9dcf39d46f3d0f71fdd357636b8fde813f03c4085810f1bea34ec01f8de700fa3d3c6ae878b0fb61e1c3c887850f7e379c0878d3b1e9e042c6fa81111fbe03c406c809f1cea06a49b5932703ee24147c7828707923f64a05820f1fd20d8c9e5926d1e21027e7738ff30f0e1e443c28777013e3fe40878d3b021637d47a781111fbe03c406b8f5d1faa3fb485d84651fd6461c7fa90f7120a410287bc19f03463c44092950aa1771e1c3c887891a76019c23e85b90d223f649e98905289a068c2bf8f10a10b55cc788505b851641063488fd89fab043c0888fd49ebb043c0888fef1eba3fb47eac4591a6d3d767738ff30f0a1ddc04f8ff9021e34ec033810b1bea020c7a781111fbe137cbdf981d140a150c3148fe9256e3fd2773c0f10a0204447ef810b1bea3d3c0878d3b013e3fe46f385531eb23d7473a84571dcd3d763c587db0f0e1e443c28067192e32640d4932729f24a9c0fc81f7120a164c1758fd90d2246b40a88fee9eb307340e58ff5236a3fa2773cfed0f161f6c6f3809f1ff2043c69d80671e9e042c6fa81111fbe03c406b8ee709be51347f785dd236a54a47f48f1107924bca773c785010628147f491b51fea34ac763d17f1d79379e0878ddb9a763d3c06b84e29b4b) (ReplayFast.packedGroup 6 0xba4145801d1a763d3c0d481fb1ce9007604f8ff1000e3fd426d80050e0a1c0438380f100ee019c01f928d1582429c7f784ad2a463faa006cf4f003237d404f8ff1000e3fd426d800501e217340e6800d1fd2494475e81351fd605542d5887f0fbe07e46ca8169003905560038ff50a9615148d08fec826b12b4a8392aa801b001c7fa81cd013e3fc42e680191bea001407880d7001a07e4a5183c91fbe0434065cd95025a0562006c0071fea073404f8ff10b9a020c26d80f10faa1f7c43a88570b5a14243b084a51ff23fbc34882c9001a20fc0368fec8033027c7f880071fea136c00280f1020e042469d8fdf1e9e019c00c92511fd20f2416194a322f61f5200cc09f1fe2001c7fa8f4f0b9a041c69d80f11d7a365469187d90faa1e246958d19019627ec7f64007800a027c7f880f11e9e210c0038feb035a34ec6ed8d19008a1e143c3878b0f7e1e443ed81351e22006495597bd03f237d42e0810922063f7c2b583c902f63fa408d857c803305546fa8f4f026a3c440d08e7500b200140938019028104d60038feb013e06b46ed8d3b1a321e144138019000a3fc406b8131032e55cc09a4155800e3fac04f81ad1bb634ec68c8785104e00647a780051fe2035c0d181551e223fbc09881970ad654b20d6c0191e9e001406b81071bea06b40d181a91e2239d460a81fb80a639ca0d6c0071fd6027c7f881071bea00640028f4f10864aac3c787bf035a494455f92571d7a423478841ad813e3fc40838df5000e3fac95587950fb604347ef8019000a3d3c42187050e0203c406b8fe907c60f2456481f711fa47bc75e8149157100660038feb000a3d3c421809f1fe203c40cf80191e220bc408681071fbe37d4a07804b095a4aac8a587950fb61b5c7fc81ad1fd20f8c1e482c3136207ec89e85d309b23fcc1fcc45f1fd90bc600c8f11033e001c7f580051e9e210c04f8ff101e234ec6ed8d19008a4b9c3c2878b2f7a37d43df87db021207e47ef85c10792440c7f4856b24a20a460bd80d182363af200cc19f000e3fac0028f4f10861c143808707013e3fc407880d9003234ec6ed80671a324b9c3c48df5021221e405280a71fbe336ca348fd91fde135c9e94019833e001c7f580051e9e210c3828701013e3fc407880d7021a041c7ef8df5009612b495580d10f2a1f6c36b8ff9035a3fa41e482c303f6140c47e8f5d1581001e00c8d3b000e00762358ff2800f006469d81071bea04347ef80051e9e210c04f8ff101e2035c2e9801d033e068c0aa8f111fde034460a84d728a20d8c1be8001000e42ac7ec401d803a006469d81071bea00147a78843013e3fc495287df10ae0a4417883f907f63fb47f784a5257d0a4604f8ff1003a3d3c0028843254a1f5c3c885d3003234ec0838df5021a3f7c0789313013a0a4425283fb1fdd210e0e581c91fd215f69288ebc85e3041c6fa80050e021c1c0698049008e3e3c73a812722d900767a780050e0a1c0406b816911fa3af200ccf4f013e3fc406b80771bb60bc475e81c900323fcc2e9814b1fda114c065878b0f1a1f6c42b926f0afa3fbc00e8155835205522bec09f1fe2135c8fb414b8a8e34a2089ccb91e2100667a782f11d7a072403b8ddb00ce001404f8ff101e211447f684d90226042402e8fdf10861e249e98fd90436006404480851fde3c44098814a8033001403b8f4f08a23fb408981091fbe019c1788ebd0392027c7f884d901e2376c02e88430f124f4c7ec821b0e0e035c2be8fe9045e3fe41bb92a102624f1400c484380ee001485380cb04224f7a2bec0771e9e11447f6811302123f7c04f8ff109b20bc475e81c91bb6019c1e48a050faa2ba4c0c42f1800a04b490b4291800a0364069828705220a2c7c78fd90422018ca798284826b15ac09a40d1800a1c14380870701b20a1c14580d0826b54b47f740d199b63f62065cd3b236600766fa81091a6d00161788df5013e3fc40848fdf19b2027c7f889ef1fda13641788df510863fac02e80051fe6034469d8f4f02123f7c0658135286e000c8f5857d003a3fa22bec17300ce072c5028c46826b027c7f882f11bea210c7f5805d000a3fcc0688d3b1e9e05cc2e981091fbe032c078878b0fb61b6c7fb801d026a3fa200ec0db01ae034c92b833f252a17b4675875b0ede49f42be801c93df210c7f582f11bea027c85d8ff0908700147f980d11a760bc46fa8f4f02e6027c7f885d302123f7c065840d10f234643c688570dae34f47fc8fef08024ad432084808ba3135c7f742f19e9e034469d803f000a3fcc065809f1fe2174ca1b81730f0e1e2c3c687910fb6215c6a78f1105e23fac421849f094a1742421c09f1fe203c406b94f9013a142473a84d71bcd0bc60688d3b000a3fcc01f94370f1a215c3c38791013e3fc42e980cb01ae12b49558d3d29f23b9a0aad0f71ce9034604f8ff101a23fb40868fdf0db611847fb40d1820e37d40418f4f021a3f7c0028ff30196027c7f880f102aa3fac421849f094a3fbc1fd8e470aea15ac78881a3038e03440bd81150236485c75e40d189b201b42e991850f7e03443ea82f103f5210e04f8ff109b23d3c0838df5000a3fcc06580d7257e214c428919910821e44a7c8e751086002421e85471d8d210e0838df51e9e53e473a80f101ae027466a819f034615ac258c9ef1e2105567a781071bea))) (q (ReplayFast.packedGroup 6 0x137446f41e1838a0a447f5809f1fe602847f8800503c23fb42308d3b0436608a0f0c2911fd607147f980a11fe200148e681e110710a4604f81c51fe602847f8800508a63fb47a785d3051629ba142c00523661e2c3c687db10ae0a142a18ff51e9e174c6a792bf1e2212942ba8fee850b00148d9821b8f160786432826f0ab9027e7fb81c51fe602847f8800504360a1421581e108aa027c1378a830ce62a1a04fd0ef013e5bf49d541e1838a3fcc0508ff1000a3fb40f0828b8a86151c7fa92191d790a167f98ff1000a3fac9d2847721c63fbc2508a6504df174c7a7421b9fee07147f980a11fe200148a284251f921bfc7f584810e92086c7c792550b01086e306952f146d07160508ff1000214d42988feb038a127c10d91b91a75086e002804530461e1c41594d30822105c7f683ef07e611747f78ff701225ff4369860d1ff23e3c9808651220907160e280a11fe200140f0ca630a0a29ba0e2c5351fd602847f88005038a3fb41f881e103f634ec0228ea7304507ee00091b883c314d47f581c51fda000425484ad094212ac6fa805912c23d3c0cf81b31e2207848758d3a83c3071c0818005192e608c3c2878b0f7e1f6c0fc85cd1fea486475e854919ae3a6a0e2c5670a6a3fac29880050002117c22e8d3b1fee0114c1180270f0a1e1c3df882b038a12b42508df51fde01644b090e308025ff47a7819f036604f42b5936f1e224d4497181c7052107160028a6b0ce6105a050c1c501424e9404f41d188b634ea050c0a10a62027c0e893548143028400081e0813f00142da809e838b028400081c503c313ac28c41c5814200042278fed0a6a3fcc7f781c51fea13bc28c41d1acfe4c0a0e2c3f5000a05565ee8f4e819760cc2af40a1819602840e28fed089e13b4b7780011fd614dc9d286ff0e061d1c22d844d08b234ecada8ff71e06009c0aa910124e63fd45f481d082ab3af40aa8f4e83a3236c1818b0c838b02847f9849f000a3d3c0e88feb274a0fc45ee8ff50a1616dc0e281e503be078c1a48f111d7a046c2a3814f0f6a1ef44158867081e0c0c2af41d19e9e02847f98005097a3fbc1fa81d117ba2cd47fa41d1897a3fbc7a780a11fe6127c75e854707ea00145ee97bf247e3fd441c856b09de16ec87d81df11da3c420d6d24b2365028624f85351fd611c469d80a11e9d032e3ac849f1e9e032c2128ff3000a3facbc58537274a1bfc38181292242056c75e81551a76014c239845b02c63fdc3a48fed0cbe151c539817d8cd229d20aacff3093e0114a1b87850f0e1ecc4158411002e22ec2a285b51fe9032e23885351a763fac050c0fb008a001422b807d29a23fb204fca6d1fe900160028f4e8093113c7f6401d828204a429b40078da63fe2002c001000a34ec0038ebd02c246e473a400d800243aa003d499000a34ec00080071cea05bc0068ff280330004006d2dd08d63fac7888e750342485c7fa847108be3fc4a2681030b9a04d48b88df4800f001469d80011145001603b816d02e6365473a8ff30246192c7fa8005000e056c0ac94991efe03ac78892912ffa3fac7f784570ade43f47f8400780ee05cc7f9864b1fea05b473a8d95024603ec7f680071e22003400c853526a23fac02283f102821e7c02c8df5034610a43cc84ad1fde127c5dc8ff080330784091815b17d25cf47fa85632125003603b84e2800f01dca4c8d94800b01dc0b98ff30c963fd40b68e751b2a03ec38387010e0a00146fa803f00320c8419e8315062e3fa429a8feb003a3fb4a26977522ea00fc7fa81cd01f6068c2148fef1fd200fc7fa8067001a01247ec82c9000d012604182850d220a1c7fc809b05a2468a00ec12302b2526406e8f11034610a47f784012ffa441437a8f8f0d2209bc7ec401980ee05b473a91cf1b29003635e8fe9007e020c0338001257a20d48cc8791233e026c1618287060e3f7a002c0770c9605b473a8d9501f6019c06591cf03b63c4404281e11fd203a402c808b1fea07340918321062a0c5ca7d814107de067c54980051fb20b241b3800717e615bc7f784011fda5134a1d400786ce02142d08367010a05f40e891852fcd0016142829f0091000606980d7000a1c047a780011bea041c69d800d033e001c0b68c6b1cea0164a494007800237d40838d3b02123f7c0038ff51e9e027c7f880f1003a3f6400c80498546429a00ec1cd0b9a136c90e87db161500660008df5020e34ec03381091fbe001c7fa8f4f039a027c7f885cd09b6001438287010e0e03c406c821b050a336c1bb8f111fd202141e483a6801b000400c8df48003001c7fa8f4f013e3fc42e684db01e2020c00e850910a2213c42a87910fb60034a51809d0002012401f817f1f1e34ec92a8fdf05d60282006c1551cea3d3c00680d7033e068c258401d813e3fc4256801d1fd5055604f8ff1000e3fd47a785cd09b603c402381a9026a3fac00e950701390076006809f1fe2036c24f84a529123fba006c0070ad64d44006819f013e3fc40038ff509b6001406b8131157e06547f4837d062a07647ec801d1bea041c0848d3b1fbe3d3c90e85cd07921f6c6359818803b0014006819f157e3fa409880d7032a0df47ec80071fea076404f8ff109b603c400e8fdf021a3d3c69d80670a1a618a00ec005001a067c09880d7032a0df47ec8abf1fd20b240038ff503b2) (q (ReplayFast.packedGroup 6 0x247f680071fd600a426e93011ff104a600681291e2204d469d8053028104d67a780071fd603447f9800d013e1704002804b0f161f6c6a791e91be904a60948ff501a23fcc2a280091fda001c7f5809f0b8200147a785e708b634ec025878b10ca1572094c00701a2003498b853680970114a1b4009800e03447f9800d013e170400285370252002475e8547302a21843bb87b31a565efc4768ff5210a3fba004c00701a214dc0948feb07e23fcc0028f4f17ba485c7fa400781a23fcc0068005000e3fb40048ff122de37d40258fef026a34ec14581ac826b0024066404b80123fc42338d3b001a45bc6fa80071fda00148d9878b0fb621940688ff3001a027c2e08005302a157475e85430246012c7fa4009800e03440068001026a00dc1fd96ef1fde4cbc6fa84a50286002469d41359fda00340028001001234ec09a88530f1246cc6fa842512c104d607f80d11fe6136404f85c1026a14246fa849f050900267f680d11fe6136404f85c1000a0a2c2ae846d21d210ac4308ff70eee05f42214007a4d6001c2278ff0800f00246fa8007013e050c24f84a51fde024427990e3038a3fe43698fd4838b140400084531fee1b6c7ef82d901de351c8f34143800a46cc3c688570f161f6c079800d013e170428484db09ae3fd47f7804baae6012c7884009801a0014000896122de131424f8ff11fde135c22a8d3b01fe04d442988510f12210403e8009090d001e006809f0b82000409181251d7a3c440348085039e001c6fa896122de02847f84135801a45bc7f8800112c2027c2e080ff013902862628fef09ae11542298d3b1fee03fc04e884f107e0af4050873a800f048c75e81251e221154229844f1a763fdc7f8800703463d3a068c563013d00a6006809f0b8200140e29823244a237a006c09f0b8200140cf80291bea01640d98f4f1e22071c09a8feb01a23fc408181f90fb21e24c11800d1a75034609a8feb005237d47a781b31e22071c04f819f0b8200140688d3b008a03ecbdd81f881a3116c04f8fed0a2204d47f583f108e23fcc03680291bea3d3c0d98f11038e02140dc8059033e027c00080b70286132c153941521c23e3c7ec8ff5009e08148c388350036228c06841438b8200147ef810103f21f648cc91871fea399c2398d7a826b00a46fa8f4f03663c440e3819f013e04d4227814303a3119c69d41438b82001407d81f90fb21f6c3c4814303fe3e3a0a1d243099239641518e671fbe3f64a26921c826b00a46fa8f4f03663c440e38085033e027c2e080051fe2040c0fc87d90fbe1e2442b81351fda01b426c9179028634ec0ff809d05de3e3c1858fde82873fc409a8fed09b23d3c04f85c1000a067c081800108d607447f94135a4d600a46fa8f4f03663c440e3809f0b8200140cf8ff1020607e43ef88570fb21e2403b81ff1f1e027418584531a6d027624f84c50ba21422014c09f033e17040148feb026a34ec7a7809d1fe203cc00291b304de1e2c7fa87db2099027604e8f111e9e04d469d80291fd6027c0a185351fe5050e04680f3033e1704002800123661e1c3c587910fb607e493b81cb1fea3fa427783dd258e3f644828fde813b3d3c09a8d3b013e1704002809d1a9d001e0e7803f000a0bb48d9849f094a1e147f787bf1d3615ac9d08006826b3d3c0a18ff1013e00a47f58135000211ac7f9819f0b82001422a8fed09b2074600b88a31d79005e0e48d230a8e005c3ea41438052119c7f5413581f203362338ff0805300a407a8f4e8053067c04f85c100523fcc0668ebd028611c422f8ff11fda136409a4143833e17040028d3b1e9e027469140cd813e067c2e080050002048c90b8ff5114634ec7a781cd24c502763ec8789236500a6000809d1d7a00a40668f11013e170400291b30f161f6c025cd4f1e9d00a604e8ebd0246067c00081db036a3d3c02584ad094e3fc47f79191114634ec0148ff50afe4554140961f02ad012e025800500020bb4066c8a31a7502762a9804b033e027c2e08005019a151c2a28fed1fea050c7a78d230fae1e4404e849f094e51a47f741438096067c04f85c1000a050c24f81d08287027c025819f0b8200140a181d1813a0bc43ca4143828639540258093033e001464b8c99095a129c2598ff11fde116c2f090e32ffa34ec7a7940f2906116475088cd19be080c04a40cd813e154c72a804b033e001418388390f2a0334955809d1fda3fc424f84a71fde438c2b581d11e22073c21d41d1833e51a47fa8f4f00520742183c19f013e170400282f18fb6348c7a740cd87e2012c2e080052f9610f4bdf8ff1019a139c7f78ff91e9e4c4c14391c120b63f7a176d1b301e64812175c2bd01dd05e627780451fda009c0348005000203ec0e48cdf243e3f843c294d50f7e20fc8da82bd1fd203bc1cc81df02f23c42148cd3b000a46cc69b8d39235637d200bc7770f6610f400b814e84df040c002803f23661e1c3c587910fb602749fc8d4f093e35e210dc1cd02060014429885523a61e243ed91b303fe60646fa82ed1f1e46ac7ef41e19fee10e469d800523321e248d9807d1bea002469b8d391172535416c91e4838b000424f84ad12c237d2050d1e51a71027e0e28ff301423fc404f82911fd64e9410d8fed0516078210dc00508c234ecc11878d10ae09bc69e8fef2ffa438c320849f1ff2) (ReplayFast.packedGroup 6 0x53fc7f885c910ee11b42b58ff72742535432e8a72819705547fa80c31e2203cc6fa8ff30906000469d8117036e03f47f88fdf09d61304117830b1fda032c0cf982b0251032e2a1800522de0be47f580cb230d055600380f31bea58c42bd80070a71030e0798df5012200040618ff509ea15fc0ef80ef02aa067cab98199006a008409880b501664cfc263827507164b1416b89df2cd905560aa8ff11fe603cc6fa80c31fea13d42bf948b1fd6001c73a804d038a3af47a785d32afd07160618ff503be15fc27a8091000204ac0ce92e3076e5a1a0bec82d10a64afa061c1551fe203cc6fa8ff30906001c73a80050b9206dc0e28f4f039a030c08181f90fb24634431918f1d7a076c09581ff1fd613141488091000205f407741ff8206172400281cd03f21f6443187ad0faa024424180071cea0004663800b001e0a44175817e83f7001cb18931c838b03cc6fa848302aa3fc40db80511fe6172426d8091000e39d40028001033e4c7424f84c51fd601340e2850910a646648c6882d10c6461c8c78411082e15847f68ebd07de064c279931b132e53ec97741c582aa3fc40818f4e836f34ec07f811682ab0554003914282fb0af4028922300760a1c13b8201280e3f64138964903f5030e2e5800507de10047f685430185055600080f31bea05f47fa84c109d63fcc00290e3093a3fb41f7815482fb13042bf81df0aea25c401b80250c0a06dc8aa80b70d624d1c87091be81e7001c73a8093008e3d3c07a81a901e63fd40be8f11038a3af494985c12a5107162bf82851c9505f67a780f31fea001c73a81a901f23fcc0e281e303fe1eb40be41ff8fb207fa079c48301e6001c73a8ff3000a03d40e681a90b9603e40fc94ff0fb23fac8cc9187035903ce69d80f3022d08be00384c105c9050e27c90e3093e001c73a85bf0052077c0f287d70faa1f7c7888f4f1fd21e4442b81a1045e4b447f88fd90d22142426e8ff8822f3fcc7f780071cea34ec0208005022e3fc42e484db00fa1e143c5878d0eee219442b8509093e0a440a18feb230e0b947f642918b923fbc00284f31fda150c2ae41439fe6045c7f885c91a76136c00280071cea010403e878d10ae142424f91432911044e0038e7503b6044c7a741179a76000427581170a32001c73a8041000a127c2608df505da04d60d48f4e822f001c08b84bd0a7d045e69d811708ca34dc69c844f06163fb46fa8143026a3c4208bc5c11fe6001c73a8041000a3fac03e87850f161ddc43291870ac23fb422c86791fed03e60038e75022e001c73a8047000a03e469d87ab236503e6148845501f10b968a190e281f33fc414882e51fe60bbc0038e75008e00147f680f9093e04ec3d487b10f7e219c1788ff50a8617242ae42f187f6001c73a85751c8e3c442b591571e9d03e67f880f9000e39d4023800524550bbe7f880f9000e39d402380051fde129491542e585ca34ec7f880f9000e39d40238093000a1eacaa342e588d60a467f880071cea011c0028feb25561e4c3d6828b8276001c73a8117822e04646ac42859f520672136c26d08e234ea136c26d1fda001c73a8005000203ec14287850f161f6c145819f035237d44b8953d0afe3fd46958ebd03b64c6c9e7919104fa0e2cb0f428b89d6000428c80050b8217740fc81cd1fe90a1607d80071cea0104137c00500f909b60038e75000a11c469d804101f65eec7f684711a7603ec0038e7500823c440e381a10aa61404241800503f2118c03e8cb91fd61e143c496610eee1ecc0ff88ed257a3af40f1944c82fb001c73a81a1023200149f9817c845f001c73a849f098253e46fa41ff8002464427580071cea1f0c93681ff1fbe462c16b8d9283ff001c73a8119038e1f0c0bd856b000246440fd8ff9000a04040fc81ff1fe608bc22b8fec845f071c042806d09ce08ba0ffc5c109d6172c2db8ff483f7001416c82e51fbe069c7f441c5800e39d40e28d3b01f625fa0e7c56b0b7107160038ebd1cea046400284671fd64fcc3d487b31cae06b622d8fec834f040492741438b82050c7a7417da9fe3faa0a1c08309ca01b40038e75000a00040e680f5035245e40fc82bd0fb246448c681db1d7a152cba44135800e39d4023808309ca01b42e080050232074c0d38f4f01ea353c98991790fae0a1c15e87c102f649b42b5836304da2ee4b558fd88253001c73a811909ca00142a188770ad616e47f580d1a30e5ac49f9409f8a9633ca014c0071cea00140f181df1d7a3d3c78881a11a450036c1192251a79002627c8338800f027c068800700123fb40148ebd001a4e942f381e3218100360048fed001a04a422d8459052104a63c3882b00123fb40038feb01a2003404f800108b6144422c8d3b12c23fdc88480451bea04a41f7840108923fbc2538c41082504a60048fed08b23fdc013845b00523af409181290e0e1c048828d38825300247f68001001a027c28889611bea11647fb80270f161f6c3c484ed00523af42e080051e9e353c788931b02524f3c95a872925dd04a60148ebd013e431415e800d2636000406880091fda3d3c22d8d3b0a2225846fa80f30106019c7fa85e9039a1d6c3b7919f050213a4b0f837f23863fe2014c0091fda003404f85c1000a000409481251e2207ec0148ff108b20a443c587db0a2225847a78d4f1be900a60fd8d3b0252)))) (q (q (ReplayFast.packedGroup 6 0x4a46fa919f105a00140d392a51fbe3fc423984671fee03447f541298396001c73a80050352032c99381a703ee0a1c7ef83c72381033604d8fe90396030c7f980091fde02240038e7505a203cc7f580cd1bea011c07a80cb03a2045e0338116819b026c7f482d10396030c7f980091fde02240038e75019a34ec033804101f6045e8b49436819b03cc7f5809b1fd20b440618ff308aa3fb403680cd039600247f78089000a000408185d31afe45e442b809d833e027499740f980123fbc1f980071cea01340028411105220bc41387af090a04ec2b5819f034256cc78840f38186001cb2b40d180123fbc1f980071cea013420a84110c1a127c1858f8e8097019c07d91690095026e0618ff31fea00247f780071cea00040f280d109de4fc47ec809b1fd601341f980f31a76019c07d804b0f0a1e1c3c48827105610442538df501164b147fc82732aea071c0e4856b1e223af40ce812b076e4b8a079c0071cea026c7f58ff500123fbc002800101e63fe487892c51bea023425394db02323c42079c0071cea026c7f5804d1fea079400080d109de4fc47ec80091fde0b2c07992c7011a022c78881bb175237d447584a7227903ce2398fdf0daa3fda04dc0d103a203ec0038e7500823fd40f2800101a213bc9f88fd901863fcca1b87870f2203cc6fa81a9013624141438fdf05ae4c1a079c7870fce1e143f780071cea01040f2800109de4fc47ec80050116490c8b792c5050e067c7fc92af002a04e2068c0c31fe63fd40048fef000e39d400280011fe2032c08185d31bea022c9628ff901a234ec020800d286e3fac3c2878d0dae01743f788571fbe027405b941506160a1c7ec8f8f040a4aba068c0cb1bea030c7f98ff11fea00247f780071cea03447f680f91fd612840be80f281f33fc40008ff5019637d404592c51ff21b4c25740f389422a02068c00101164b147fc81e509f203bc16b8d5c8187030c7fa40cb800e39d40d480f88187034406580071cea03447f5804d00123fbc0618fed07ea137c00285c10bba3fc408184a1001a142469d885308ea466441695391fed03460048fef01863fb41fa84df00da02240038e75000a0004231846b08d23fc469d8ff70206010403e802703c21e143e187770f6610fca6a92c51fd2072c50298631fb2481c0ef81e31e223af408c81a124da337c404814c819700247f780c31fda137c0368089000e39d400280011fd6032c277847108de34ec7fb80fb1fc2487c01394d50f0a3d6441f82bd01de077c0f18f111d7a06840bc40cb9fd600247f780c3000a3fc406584751a76608c3c28827014654b2065cfeb1fe23fb47fb80cb1e22077c01380010db61b4c7ef962f1ff1032e0048fef1fe212840038e75009a137c0d080f91bea032c7c7860d24c1032e00086db0da63f7c7fc82d923b5030e0048fef000a11447f583f308ae3fc426b84a108be34ecc1195130f0900a6b4085b48013001c73a80c31e9e00246fa81a901f2115c0048df51e9e001c73a81a901f2032c7f5804d01860014136849f08e20bb469d40099e9e00247fa81cd005213047f8800901e6067c01484c11fe23d3c0048ff50b9a136c0688fed0206127c061850908be086c69d400981a23fb47a7802909823fc408180c3000e39d4004845f1e2234ec65c856b23ba050a079cf4f020600147fa81170b9a07e2004c1df001103460038e751e9e04d478881a1038e0464042812901e600a42608ff101963fac04880050002055415e80ef03ca03447f4415589b201b4081804d107e1ea409c413581e63b04094c02909823fc40658feb09b23d3c081849f000e39d40028ff5022e07342e681f90a1206844298f112332027c8e640f3805213047f884d91e9e040c24f80071cea001427a848d1fea045c0e685cd03f214240cf81a1109e3c4469595b31d7900a67a780cb1fd6001c73a8005000203cc7f88103005203ac26a84f309ea13dc7f68ff5022e3fe40e685cd03f2067c0d0931d016a3c4469d802130463f840cb87850ad621d435d85ac805304a47a780c3000e39d40148fed21c651a42b5845f1e2232e469d40298252030c0148d3b263a488c1c981350bbe4e6a09ac0291a76488c98e8129000e54a43f1402982523d3c0038e7500521704a9488d31e2100a600280f31fe2032c7f598230f161f6c26c806d02523d3c0818091000e39d4000802901de0af409a83391e2104d604281c70342204a094cf4f01e63fc4081800500023fd40e685cd022e07e40cf80b5004a12740658007271d045e0658feb018600143ec8789304634ec1fc87d5000a032c7f587d90f12608c69d91991fea3d3c0618007239a027c695801980323af2079cf4f0186115c13640d185a2410416440cb800e39d40658df501a204d407c40d188c6030a065c0c3000e39d40028001098a017405a819f019634ec02084631fe203fc03e87870fce0a2a065c46b0187001c0798df501a2030c7f584c505c9030e065819f01a2100427980c31e2205547fa81d3000e39d408c80f31bea3fcc00293f30f521efc0bd856b093a13047f88baf1e9d032e0798df503f6032a068c0f31bea032c02881551fea3fcc0038e7500023fb42a180d1016a127c26084c51fe23fac8e69829150103460aa8ff51fe63fb42a1944d0196001c73a80c31e2204640798df5000a067c0688feb098a) (q (ReplayFast.packedGroup 6 0x494c1f441c58dfe1c1c2948c60836f094c66041ad9bde38041288cca83530c54ab441a78e321c7c62d41978bf618920bed75d1f7d05e62cb86ab0ee905568ae920b2a9105461d894b2829b457424e414bae2a35820a2c7550cf2472c45f880b111e0e6c00d86b929c61664c3e82f904424d440ba9757271a1bdc13586111292585a0a1d4d527c504ee1288ee482734f9c5cd4135a34e28ca099d2c927d504be8e796bb0a7904ae8e78ad48253537c21889e32f2d047e59d8b470b462cf208cc5f90646089c1149851093600ea089c525175639f4ae88e6c82075f0400440fb8a2a452a07cc7150862615488a90490a02120c88e40f380b204940d9814081a308f400040cd872a0e741cd8a252186289a065c5f70c4211446af40c38e2a28b2060ca2d145e1c0c3578695090642bc436881b1a8228dc894858d0e0e1bfc47d83810c7a04cc5ea95a1086653bc050cc531465027e357839501420304512839d1452027c1c4870321be2354516936514610306516871b018228dc29280c2818328b438d8315092a1abc39380cb0e0617fc9ba97f30b32526406040cb8e36125435782cf11aa1ae4917876314621664ade83750b0d02861ca8a2707360e845148a25019628dca47872706aa02846b986c50a5a485a065ca2d0e361254357867901861c0c16788d50d7248bcac68a310b323c34ba5858721a64c6ca8240c38cf2125435793752fe6363c2cc94990e0a1bf42ff80c18ec60d4c35c94390d310286a4783552329027e357803d2bee28dc05f93811465027638988970c6d026e4da883a809f02ac15b404d9ade095481c4043af5e35ba00dc39b277500667a98d10802f0e74b28400ba2fe0564097853a80130c14116800b002e0bd40044017801608b418283611f4e0bec579400ba9c20bec0058049002d002e00b800b060a01340058019002e1a8438a89211c36137439888bf2b920c141b091a7206e3274341847508d211743148d55205640b4a6580430c160fc421f8835044a088c49c801b028a148476588b72932047c78d404d86c2469c2ac90328093089457b4017860a562400b83611eb5005e00b9589060a0d84519816f02e605a473b8d55234a3b2a020cfaf1f56052c7584017ab12006418280170d060d8481b4017ab12006400b83050c520d8481b903308d21174237902b205a40c402783f107764a6c41a4017ab1208b400b40198cf2002a00bc3050011002e182822d16362864004c3611f4d001e7598d2702ce3cf2002c977211e5a32000cf4f0016005c7f885cd020600247f784e1000e39d40008feb009a0fcc2509360800300147f68017019637d40058ff10b9a07340048fef0112001c73a800108a211547f98d3b00ce026c0508040800b005c0658df500163fc42e68103039a00247f7800500020fd400c8feb00923fcc2a194c9107246643ed8853013a4a9200cc0091fde0fd400580171fe2173408184e1000a128400685091a76214c00c91992991012600b80cb1bea002c7f885cd02060734002800108d611a40f087d910a602740fc4041833e4cba00bc00b039a00247f780071cea001400b8feb009a0104024847108ae34ec7f680fb00fa1e24aa240499fe600247f78089002e3fac00584e1039a01040258d3b07e6001422d8bdd1fd9010600580c30082012469d40198016001c2a1809f0a9600647f9404988b611c47f685431fe5010606180c1057a001c73a80171fd601340048fef00161384002804100fa1e140688fed1fc2150c6958ff31d7a11bc02480cd1fee3f7c013807929a903460038e750002115c27684591fe63fdc8c780271d7a03bc066c0091fde076cbed8112818703040618d3b000e39d400b8feb009a00247f7800b09c2001403e87850f161ddc43292bd1fda115c7f985cb0ab9030e0048fef002e3fac1f9800b000a116c2388fed17ba3fca024c00105860afc1628fe91fb23fe40479272808343ec3c580c1000e39d400b8feb009a09ba00bc01701863c44046804903b607440048fef001613840e680071cea00140008067008203ec03e87850f161ddc41381510fb60af40fc80ef09da3fb41fa97bf0b36122a024c00b000e39d40028ebd08ce34ec02080fb00fa1e1469580488187002c0048fef000e39d42b78cb903a1026e0208051a86e46dc9374017800e39d40cf81a922de37d2005c0091fde002c26f84d71fda3fc4079844f1fd5002e0668ff901363fa40e580c31fe63fd40048fef0112001c73a8001001634ec02080fb022e0b2490381df1e2206844bf400b819a3fe404d8fe901863fcc7fa80091fde001c73a800101a2002c02882c305923f7c903829d03be3e3c78881190342005c23984671fee3fac30683f3198e105441887b0802f001c73a8ff5019a3fe4000809b1fd2034400580510592481c0ef8f11034204640f18ebd0396030c7f980051fe2174c5d780171fd611547f6400b80123fbc034800b00da3af47f681291fe211547f584a101f104a603681ac81a33fd427e80c3000e040c07a81011fe237d47ef85b1275e5082028cff5019a3fe427e809b1fd2072c0618ff300123fbc04480071cea0014000919f0f3a20fc41687910faa04a46fa808b00a203440cf81a1016a3c4424f81df01de0b647ef83c903fa174c7f8845b08ce3fb45408fea81a3072c0048fef01121e743c8883f0faa) (ReplayFast.packedGroup 6 0x1d040658b8f306e08b433a8eb91f6a48a40ae40cb8e821ab406542c38e6222fc46287fb0efe0af68568489248109b61368b910e262bec5ca86bb0cda620a155c26d017e00f4117426d95f614bc5c7826d167e02fc38b8b61172a0e743be426d8a5e1cb457d8b8f0d5209b4004429d883a2622145cb51051619e45ca91cb117a42f445f886b0bee25ac3aa86a316de1084ac88435155a2e140bb829d12b6549a14ec5f7295e146c8498572851719e45ca91cb117e17dc5a8870b12d60a2c55697df296a2dbc5c293e1244e611cb47428b8842237411482270cf22e548e588bd217a25ac145893d286a16649b794d90d725d02145cb6f0cf22e548e5881b0e160a2a147cb510e6222f485e88bf10361c2c5c88b95298a166414785f911ba089c1148291155a108449e828b16dd0a4638597df296a2dbc73e8b84851f1a8c5b785f908424044849422f972219e4b1288bf118a1dfc350872d045e10341398b510e160a3c55694b5188a2e12147d1c504421cb4117840d04e619e47cc9834850b1cb4350826d0d4219e48e588bd217a1cb41c8896b0bfe0a145c28e6916f6593c35c9527280e5a3a139cb930cf22dec38a873110362dbc353870b04e60a2e4c38b84850b09cc5c94275892a4e2c7a3823a84e719e45ca8275172217fc73e827284eb19e42f891c501861aec127809c84e71494304913f01aa5854118426d9726182433c826d04e62e4439485ff172a36ac73e80d484e72e3c5c99837238909be292938f13ce31140d997f284db2e4c0f0826d17222e5484995b684db2e1433c896b0e5217fc5ca91cb1b7222f4b159627217a2ffc633870716f6593c35c93ed21a659e42a7422f8d423c4c5c9422381da1272105c74f0eae203c9439757271a169c1058c048437046448542058d4a327a100c4250a2251cc2b193b52a761494c07963a83ff5e741b08d9683f719bc81b41db8eda2e920a2c4532749030e35d866d2c9901e6a309671018616f42df95ab2b3a4e944a9807908ca3c0a061c14528c259c41c881df149239446ab81d10b6a451cb5c80c304f600aa0e8d5ab2e96132cace41458c9a0e442de81df03c606f48e880cd8c02027a061c0c328c256acba5959d055601e409f81df09963942061d4610b7a16d4b5c8525274a398420d936f14020d72060c7b71c8902869df8c4e813f028451b809f1466076c0508a37013e28cc24f81d0814328e40508501185a28cc0608a31300e14147468a2b146a159c33f842522a212048b8953a818330b451980a10a0228e47eb85991d1a5b8451a40a1814230b451940a19472028451a8e8d0c765c7cc03840d1b31028633f80a10eb24542050c6a10cea28e4516871b0e4a446cc0391170d7217fc32d95a714621d3447d93250d2e100410a98030ace030c8a893ff2d1e0284515875b14525a2c1ca80cd19163b140608b4882070bec67140c3813e28dc51886090a0a0284c038e95146a45443b68a290736040c51340a18142164c2c68a2b1d8a28ba050ca2d0ece42f43a68c2d0141027e51c809f0ce61a848e588bf0e221d3438688fb241e222caad8a2b0b1a28340898a2e813f28e451880c3145e19cc39686a10e1a23e447a874d013e472c45f88c9104a080451481ff03f6033451386bf0d82538c40f83cb111607340808145033e45e2100c72d2e06027a061c6730ad6081410088bf0185081633986a12c6a36e451c42018d421c34357820103c21dbc51394b521ae2832100c6730e5a1a843868a291472027c0ff8a27176e52d450640c381861cc204fca37013e28a433c91cb117e223c50d82012aa628d2100ca1b0c1202fc33c91cb117e00f451396210bfe1ca410096351b560352100c6af1cfa28bc2c8858d141a5d2c518409f946e19cc50d8a370e221aa43a688f911ea472c45f88c511921dfc412809f1456616490782f724821afc360877d124247cc1cf8506813f286c51b8711078e080451a85ff239622f485e88c50efe22fc40586a90e9a35dc357830324821ae404f86972716289c1358a2f297615b49c64201946e472c462877f1436308451441ff946e28a406686792776472c35c88bd2f8242f4a088a34813f19e48e588c9104a22f485e88bf0e221d3447c88f514361aa4b0681ff1456027c51785910b1a5c7ca7182f7124247cc35f86c1073e560204fc711013e1df20ffca1b2c1a0c5447d849f30b258d4506838d0316574c990852522b20e1409e8bca83f728dc51480cd077d040e519867503f628a417d86a703fe4c4436f8a310d725b8408141ff8e9a22a4455881b239628dcb70920f146107f6ba8925c83f728ccb2d8a3703c300f405f41db94561a8c47d8a2d0e2a07ec0cf842b30aa076ca1f8a1b03c261fa0edca2d0e2a28ac35188f5146259e439781db118a0becc4c41fb945a1c5451586a311ba1c2c5068597085661540fc8a312cf2141488a872f145e22fc4639615271e51144448141144e57c42ea41f9885627342b181f780be00720f0ca390d7628d433e86ad13d5076e2c986e283a328ac0e895b5146a1c4c0ed872f118a1dfc46e81e10842286c3528cbb2d661ae4280974f1291078651581d1084e076cada8a350e261cbc40d870b11f628341478a2f0e9e16446d68a1b287e28b407c8a3083b7154c21395b50d6659e428884d322e22fe20e8c66d0ce628d4ada8a328397))) (q (ReplayFast.packedGroup 6 0x1db482792f52141101e33f8725080e154c2ab87430eda295a203c67f0b2a167c38d874d080e103c5e683a114f64eda207c5950b3e1d3438686a1123a25140f78a42880f16543e28c19292e295a200c40111064534545870d0d420a4453e440187de0fcc2ca874d10d60e647618c6287f30f2416383f3079a0fe4441914d151a1c34350829117150fe616385950e9a21ac1cc8ec318c90fce61683c92b6a0b1c5ce83efad5a239c444914d013d0f261f983ef0b2a067c2cf874d07920fe4200924711c2239c1cc888914cd10062ca859f0e9a10042ab81ef123a30ec5e0867f0f891006534867f0f8a28fa1fcc5950e9a0fe46828c0d0732220c8a68a5287f316543a688e111d20e64412905d18190fce61683ef858e0fbc1e4852f17390fbe16385950e9a30f41cc8883229a29aa163c5950b3e1d34163934087931d34b5688e311ce206c44483c9229a29ac2ca90d5033e5ab44738889185a299a1e4c71b0aaa0b1c39743c58bf200ac99897530c4d0efe2ab94a68777061c68d8e6d0d5e2b348e18696874f459c87543998e1a49fa1bac5690ed61a041b9c7432aba1d2a1b6c1b924e10dae210843486cf0becc4d401d803a14fa1a4c3a12d290cf63a386ff19150ce637e94de864f07d4aed421bb09e086a0edc76b03b504ce4e88132809f0e4c0274325985226fa185d54b2a210c1e215943e85e30e4c73442ef8dfa4152176c6032be5069e38981a685d75a24390407f8d8e01fa172c08f31410b5e358930c859701dc72942c9aace2cca163c5550db10a463a78e4c851f1d343c1428b8d462b12142c32b2d4d09ce352934c84db164ca21422f8c0a0f120f5c5ff0d0906968eb95ab22825df41c88473199a04f409f81a50e0e14940f58779037e36740e841eba3ae56ac27783911c3106963b798790a6d0666ba191371ee505ee1cd8d708237202c7db411983e6576a080cbd118e60e7460f40cb8202032c08d8b911402046208dc1010196046c5c78a0102022e4c0a780be8237046c6168b928237046c46292f08237046c5c9814f167e04645c8817b16a21e045ca417b82362e4c08c8b910cda04040a780bf171e2cfc38b889d01964f4401686b9047a4bc4b6188bd0dee200c192839506e62a1208cc1011726053c05f8b8f0bf22cfc06586b112d619e467888bf101605ecbe0890b06462a9c08c93a1131105ee5ca8b51020202fc5c7989f167d053e5c98101019660b433c8b51029e2e442ff8b950516472c5c788bf0d4209cc14882851559053e33c8101019618a4389822f051e2e3a08dc1011402032a080cb9503322cfc38e814f16a251fcaee8b6102362e44065828712ce05ec859826b30121ae408094c28333053caee817b172a2d443a88017034a58645b080cb0d622dbc351811b172207ac53c86e9061a1bbc0cc8f5522b507ae0a795dd172a2d4400b81a52c322d845b786a302362e44065826b30120bec08186b90dca59420ccc48302362e44394814f172a2d4400b81a52c322ab42ff8b6101961c2428d81990d7200ac13581eb0a4a2e120f5c1770e8a4e320ccc14f2bba2d440d28aad02362e440f580ed01d6126436383c103322e140bb8f2883d7005c2928406829f005c0d2961902362e442ff8b6f0d46032c1c59347064609f4a0e8b950d7209b44e48b930e4a053c18a96131cbe101a0a7c11b172217fc06593470d722d8400b8b6f0d460694b0c8b9504da27245c9874d06460e2c358896b167e21f40a7831d217a314c5c781eb0cf656e4abd426d972a2d841ce826d167d069608d8b91034a14bc5c741d3876e430a0d2c1a50196070635897d4834b005c4b5811b172217fc5b786a316c21c9433f8567172a1d241ab867505f609b48d787092d36566484986b90ed1053e6cd95ba802f005c08d8b910cea56d45c7401782362e445b080cb12d62e540a78b3f0e3a06945c785f705f6567c00b881d0d72202c553802b2f6e2d420d2c6a10e1a2d845ca814f167e0e7438e874d02362e4406581c1155a06945a897c1153e1ae4b13915a834b046c5c885ff0d421c343a68b61116a06945c241c182362e442ff86a1029e2cfc5ca8b6101960704135827d16a20da40d2880f11d2424c92341c1b012261435c82e9115a56ea0a7cb9502362e445b0826d029e1ae4ada8b8f0d421f1a0bdc17b16c1053e08d8b910bfe2d8406597c1280e00ac46a8b5104d62e140a7817b90162074460414f82362e443948b61019625ac1b68a7902ea05dc1868aad0e120e4c058844b0381046e33782c8820356ec470880b06d6074c85988e3100a0e7400b97ab2dca0c9c0808f6502360b1c3f987f50b52169c8c6918502f607b40a742c98c522d84065828712ce2e5438c82c91726589445f88bd1192202c85e8803104a0b2c59f95bb2ade1ae4361859905ae2d44ba191f121665eac0e68101058d0b5e06586b104fa4f44ad89347171e4914381819306064dc468942cb8c520b245c99625117a42f416542c9972a2d841648b3f29ce238c44d8c2d0f462e3a165cb9504da5042164cb9516c25304136c0cb072a430caee40cb81962e445ca826d17262bec41e8c2d171d032e1368b9301960b2433f96a1171e0c14c1b822d2a6d0b2613697ed1725032e1368b9305920d5406542c984da24945c940cb84da2e4c3b68725229e2cfc04f8b7b02922bec1368b9305ea) (q (ReplayFast.packedGroup 6 0x32c2ab81cb009208b48a08391025623dc48b814921263bda0e5c019013e032ca5b9141275e473c1d688af26fa072c2ab88f72a4a245c0f78ea484cb5df42f440bbb006554415940b389f24ad433f90f280eb45c48e8976b037d01be0a482cb19ed01a667d81731d5101261c8876d24e1006600c876d13c10066616809716fe45040348075075a09240598c2d013e099459d8b7d047a19ac02482870176099c0378ce902d20062037c0b3228230b40348265013e01d41d68249167608f4024838f0eda44341f4839500de2e0a133d0131a8a11b42398461062102ee165816b02e63a7a024cb7d009202ec4c88f9480eb2dfc0348aa90166450459d823d185a01d404f8265199a01dc05d830b12de0e3c5be866b16d61db48a1828904ce0ba4158828d07d10a262f8866b0fd2223cb2b951484cb4f3c8e7815b19ce00d41248947155101d63b680750d020ce43a1407580ea01a446593ae80eb01a403a93af0397014c5fd40bb96762dfc57b826516f901d608f807507be4eca03ad141016602ec04f81cb239e01d20e5d14101660f2405dd0b10492552c12595510616008c01a80d9013e056c875828915ed02ce034876d228245c40e580bb21620924aa5824b2aa2008c06c80b524d202ca0e5c6810e86607c37e94df2d8a1ad47f38a092e1a4cda05dd17100d2450405d88cb2a9e056c1d540bb80d202ec9d7805917f502ee034876d22820e8c0ad81cb00420e3c05d43a3a2e201a41d1805d30920f264c5809e874745c403483a30757333404f41cb82b6072c010984887471e7c4ae436fae022d5203ac87b1a5e05bc03a4365a4520542034c0690eda27845bf433d9f5a2f62189c9ad1f5a4f32188d003201637f49959004852345c494482ba80d301a45c1876d0e861c048a08b3b047a18a433786bb00de0e541d08b4d27d63dd4ac390b10306406491a91d721264052034c68116fa19948a08b3b0fda01a457b4257883215e208fc76d0e96450412b811f0d022d0208fc2570622032c72a9141168e0a447468599126a047a188d141168e0a4435d876d16761d1c38792db2d59095e148876d0e8e1bf44ce874b228208f40008c292162095c3ae869685230a4472a876d0e8e1bfc4ce8b9f156230b45cb8c8b16e62424b818afe85b74504bc14291933a0a446168b968523267416d8b7301960a445cf859f0eda1d2c33287470e1e1bf4353831115622424282801515fe445cc178b5486231a9c38680cb0b261db41c891d485b71db419e4291933a2dfa138c51d077d095e7d6955107c907c62ab89a483d3557488d41a388ce14da0d0c5530e5a156c2c9858d0aaa298c8a38a7e812746b42a981c30a7e024c4ec412188ce333208ec673173901d603a8cd304b639aa08ccfaf1fc6094c84a40f785ea03da00cc0191d3d045e68f8f871d55042e43d86572a5503de07b810a822b045408b8f4d04ba3d5a08bc253049e3d8208acf3b1e6e095c7a5410b941628740f98a2081ef2a6c58a8a96812f280411640698eda4e7200ac5950b3e1c6c3a685c1058e046424f86a30a0a0b6c35d86bf0d8203dc59682912326511446788d1128a44cc2ab83a30736216c8d887d1109a07c499d8069002a05d41b281a3140e04848a4851b0a3e120c245858b108a1e944dc89ed27fe263200ac59f0b2a046435185050e36127c16d86bf0d821d3407b8b2d2326251489985570746234442681f126761aec3e8944510b6154c00a84bb0362103484081371be6154428d853a802b167c2ca81190d4614142e0871b093e0b6c35f86c10e9a03dc5969193128a44cc2ab83a3119e46c4468884d03e24cec35d87d100d2042ca22885b07361dd40cf8363012e026495c8117002a045408e81210a82068498d8d0d08b63cb20d0ceed08b633e2090c55107ee1bea08ec74d0b3e1b0435d871b0df20c442a89081131e265208ac52106260482085c19f06c6042c04c81a31e624c6c77a8015a19a46243fb8015023a09c41b7410b893e12ec720804b263a360a034c49f033e0d8ca128eaf00d216f427a84f90216068c25d840d00964204718931d1ae9042e085811526363cbcb028f2a822b3bccb028eea8217151c8c48f2b022a0652034c49f03be078c0858e9700d237cc8c481b1002a047404c8f9a8217067c0d081a3140e393c4b08dbe81ef046424f86a30a0a0b6c36086bf0b8203dc2da94250ad6042c0f781f103d20eac19f85bd194e077c0f183a1191a281c64443ab89ea13e46568ca9011201b4958410b8b8203dc08c849f284a141464740f78232127c351850505b61b0435f86bb0b3e32c464985c103de07c40f480f709da13ac6558caf07ea02241d540f78a325084087810b194631f4641806723661e2407b42db8b2a167c38d85c1245e5a7488b88e511ce1dfc44486e10bb20b6c65b8cb109e21464087826118f90b6e0cf94251d5e32cc27e85bd03be32340d081a3190a2584640411987de0fcc1e48119079a100208cc11907f219fc39283c90d5e244c2ff83f30b2a067c1b1874d05b61254584938b059e434c61886b904d6197c228844f245e1d0c26788e10eda024c3fd839917ca2c5cac4829685b70fe433f8725079217fc1f985950b3e1d342e085b5080e05dc76193fd10da21cc89486b910ba203c9f691630cb209ac16d843906de15343748553119e1d0c36786d10d9a) (ReplayFast.packedGroup 6 0x350499a88bd217a58cc61a43ef85ca027cb548af887d70e341c18385072a0c34897809e85cb0e34a2b82e487cb1c5c1cbc5930ce6141439888c71112027c2ad935e867b0cf41cb83e516a22e8c04f872321b607d43dc43e5872e0cf43a883e5178a164c520855b11290f963a8833d0d4e1c5c06585930cee35da1cbc33d0d4e0e5c3a8976d01950f7e39681c0872f0cf45a88d410aaa231c444839729ca28ea1cbcb51067a164c3538193017e0e5c05f83db8c120e8e3968008872f2d44396839306be027c0958149190e545a19ec3030ce60cf46158bbd17de0e5c9418a62867b0c0c5a583030ce61c5439888c9104a5f6459c42ab82ea120c7c8426f87260ad4bbb893c82271ac400440178226005c3548287060619e419e83db007a0aac1ef840d074616341378b8c87bf0c0c33c8983050e1aa4b1c86ed173e16345c685252ba244fc86885530e6a22fc447860f0bde2ffca2d43db8cf2005c065809f16d259e40fa87352bfa232219ec017067a2ad2172ce612ba6062c0d0c2e529e60e12089c1130cee5c1a089c673118a1dfc45f80cb002e5a645bb962131362d6417b81e116d1005e00b811301aa0a1c304822c8227005c9c288bf111e19e435481130a4a0784137935b1b1d044e00b80bf02264e1445f86a9007a42e2089c6790e221d343548d770226005c05f8287055600f49c288bd217a23143bf86790d5216347ff8bff0d5e17145c4872918ce146cb3d81a116f2563442f86b908725272089c67928ca044a00bc3db07be19e41f28ad9002e255c2c6811316bd0f9633c83df0e221d34354977b1aed0f7e33987110e62232441288c50efe1aa43a683de87b70f6c388874d067a1aa433c93851aee22f485e8aa501962a8c2e385c329750f6e388874d067a1aa41ed8679270a2314464877f104a2a941efc0cb2daa35da1edc6730d52032c1ed8033068a1cb4abc962b0d5e5f3a1edc1a11b710d161c685252ba6062c1a2915929e50f260768ffc87671abc26684d3015a047a1d3d4f31d750cf6112833c874736e41d18b8d0e9e0faa1d1c525274a154c39a88c711124fda19ec6790d5217cc2ca80ca867308b4738431387660f8a00fc01f25750c461d995be85b71a9457e408f811e024406f80e128cd0b2e10f823085435434133428da42a240a037c13f027a03cc133806e851355b41594267a4260aea10fc0390d62181c10f4265811e025a10fc27b012d018e33c806283af4ddc11841b7ae6e0f6c1a941a596a62d547468b58823f024466740978d2e4b5c34d406f8076515c0a040698196027c94c81ef1549018e52f8a1680af362468e80688093018c02a847880330834a0d40058eda278400280490a7e04fc1c894572a36047c3b68537012e450400c812b034a0cf450086f100ea01bc02b411f8092025c11b4049a282012408f81b718521db4c01873913c2106caa6824904960864076969b27f506de024846d012e00148a08019072204ac0d2876d21ae186402b890f00df245cc1b81350aae01ba02bc8f7013d012604b800507221db48a087432ca61c0437e87250ebe14e476f804922e2015c886841b01a6075ca07833d2a020e9c1bd821e8093450400280970eda1d0c39296530a7204f476f841b036e0c4c002876d2ca63b7c1c887430ebe1bf43808097034a01248a082670222515c28c92392a020a8410f41b7800a1db41c887430ebe1c9437e8701012e047c8a08ec908fe03b406d90f904ca087ca4689ac812f00141c8876d012e06dc29b861f0ebd06de04b80050eda1bfc3a1861b21ad06b66c1900d04aa4112039cdc10a8e38ca002c0050eda01cc0d6861d051106b600280730eda594c29c83ad119622bc30f95ce80e7001461688cb0a7d001604f80050a7e45048e781ad126a069400c91410196424c2ab8ef702922a840f78f82800b06940d6893500321db48a08005036e099c04f80cb2126155c039426793c255420dbc005023e1db416d81b704ce1ce44f091412fa614cc1d542678eda45043a196530e4a09241d6853884cb072c39286490e8506de16d8005003226b42298656800b06b449a81a500321db48a08ce708aa119c236805713c230b406c810d049606dc13280050f7609746684265834a032a0dbc115035a069400c81b70196172c5f341e5b06e04d40f7952483a314fc029801c836f33b475b854b1f8d06b60d281ad0a4a16d20d6c1ad00324504bbe81a50eda3b7c29c879f02820eb40db8a012666074429c89e10166092432b8eaf23710746500922918b106de0d285b4835b4c5cc5641aba5920e020d2c76d0bd217b461681a5045a0e3cae782a907d2079491b96e12282552c0248e67051a4e946ce84c2834b0a34133876d0bd217b400c914104ca5b840d298790356195c4879229274a48da0d5c76d228206b429f41a5851a0694133876d0bda145c00c9141023e0994b7080490e86326c37f8539085a06b432b81ab07b207444b041ad867a0eb412441ab920206ac0d681b7197e09646f141b784be06da146c76d0bda5cec2398906834b106c012876d0bda145c875826708fa14fc3cf81a5013d099e3b685ed04ce113c20194728513243c1164267adc21db4059844d0a1e4e1a0e5c24b01da5f42024d47d0092451c2da40498092523c49a40498eda072c1c897d7009245c40e1807522890126a5b8019013e))))) (q (q (q (ReplayFast.packedGroup 6 0x20c04480871c1603240148e27253e0f72014c08900a2020c062806f1c7e00a40648189036638ea037c0c50106022402880c91ba25b6c7138073005206746de81891c7601bc2a585451c5e38e42288e2b0302031c58686b529dd06060418089010e368470540c7810602240438e0b0c8238f43068deb281a385c130845f199101ce01480c9018a01440c48083011203b46e8819d1b7a38ecae18e2700e613ec0ef8e2e80e702240418e3b036638fa028c189019200a4062808300e603b407584f709e60f040638181033a4f94a7e86930e121c9c392820b12e642c413c805080e706240648029018a01cc063917d0106021cb6d8e07053e26148f381b4853f021c041917d033a36dc70790e31c12077e2a5806e836b455401b812527861272063c0c522fa03241c980c723fa48ca063c083018a021c70981891c1e032401481b31c0d01ce0c480c900520314041869100e61c9c39283bd12e65ff4858818100a206740634073819200a4348807326c606049f294fd059906060c480c90052031404280831ba6375c0d98dcc80e706240648691018a0e4c042808300e65da40c08dd31bae37343b0898083030e4ca939407018a02040c081c30076017c52840c784f2082a039c189019200a4062808321c6522424e94e9006e06d40ce974d041601bc13c8c831b8238cc71680730a92077c06389bc83bf0224ab581df1102175415289d513e212ac66b427980de020c0d98e370a96370a105c0831c5238946dd854b13ba27942ce89d6836b06240648029018a02140418dd31bae06cc6e683291b9506ce3b0806f13fa166c4f84189805216d2064c029018a03240c481b52d8206ca0dac0850106021c0c193a8836703140428083010e4ea406497d7018a067c05e800f0106021c0d9837b1c1e38148b5873f1bba36dc84e8e0c836709e406481b30502261416c95b083670324040818714450626357808112d2133a064c0c9018a0e4c0e140c98052031441b821f005a4cb2063c9fd07362d42037c9b713ca0e6c4d04029818a0e4c0408525037e06140c480290b06126c24c806f00520e4c0df818901b2300c292858309361ac41c9813f13fe07ac13d82b9294a1c94882406f8d620e4c07781c3027e01bc0f5975080531ac41c981bf03121494a94802909fa501c0e1813f2b5903160588287017a031406380c9010a0224043829f036a06cc15289bd139627a45a886a30b1e4e34105880d0dce4d12152c0850112020c043956b03be211c8a483f7136506d64fe81b513a906ce1c981b3014a02ac15280ca856b168c4ee42a581020214043937f0d623e4413e831d233a476478b8383258a3c142e68f18853f06cc05883f9080202c40428087151e255415284031e2e3c9c151829f05ba5dc415a4403810a021c28289d5133e4e3440788e91a0a2712152c0b1054a14144ea839b133d0a961c980850112021c7978f17054a0a7c348875f1e3e3cd436a8f230e7a3cca200d19d149e5d521fcc1b301562a3c4fe92fd137a0204042808716a24e341cd880f11d256944b9849b0bfe0fe454994350b3252bc923899287f31ac4042808704f63a6478a977126a10fde4cf89c722564e320efc085010e46c40ef89bb13e24e344d141dfa36244a40428089010e4db42bb9369135d06d60428089010627c44f2914910de48020d9c1b30162020417285670a71000e567800280a337fc72186331c65000e2b49805036a51f428b85692dc21dac2e0819f0bd227e40ef81b3000611cc23387f88007000c2bf8575081200e42bd81250106021c3bc86ad0d1644b4b098cc31bca09241288df08007000c0638089010638e46f080511991077e2b4851713f21d740e19223272e00843b585e903be05641d541b5a8fa5b842b4876b2b7a601428785e907ee06d40ef972b075611cc3a185bf0dfa15fc6d143f78ed615a42f4838d2dc20fdc0dc9223272e008490b83aa87ef25cc0428083010e37246e890d30d22371c6eb86330c5a373c22c8dd487e74e344c043ef8aca00121f5c97907cb159c00240c192e6020c04380c107d637c46fb86910c56380a060c97307ca020c0438e110d2203021f5c0830c5a18bc71b86911c110f960448083255237e21cbc5950b2624a219ec643217d071e0e381cd1e490c0e13e86b124763e448e1869885cb14a42928527043e0bc401d42ab872e0cf405f82ab0aaa156452c42ab872e02fc19e830303260aac60482e507ca164c5d98b5114b2101461143e5855602fc19e830303263024172966b117a42f41cb8c0b175a2f7c9268c0e855702fc19e830316b602fc19e966b019622f442c8193072e0cf405f801707ca0b941558b0716265aa450e42ab832602fc17288bf10d622f41cb833d05562ec41f58a5685574cd415590ae87d7064c05f82e510b20e5c19e96a916bd0f963538397067a02fcbb695790ea22fb21cbc0bf067a59a41818193002e2c446098c070d4e164c1f28c11151e2f843a8839687cb1d3c19e80bf18260c0c60385930d4e59a41cbca550ab64cf219ec3e516760f940c9833d05ca032c1818397177e28fc0fa8ed8872f1c541cb43e58196064c19e8303002e0f941f983f71a8222f4401885907d609f41f743f7871a2c7c13e8a630706156c0fa8395269d0fce1f2830307e6298c2ad81f52b8e30ba1f9c33d032605d41f282e50606) (q (ReplayFast.packedGroup 6 0x2aaa0fbd3ff07ca2e2c5c681f71556032c201c2c716f107de20189cd0856158c0fb88dc8807064c5c3420184023b32200c74d2ac90fce19083f307f3064c5b143f78c0e00d4141831b06d60b3caf243f38642064c5cd86790e2e1cc446488252b3d0fae3368dde87cf600cbf743dd89f64a8a08ec66702390f1635d8bd687631adc058849108321342037c08f071600b40374397811e0e2c03743718d765a8a0bec17d1f85029605280ab21860c541db937f283a061c73642dd871a235a149ccbb09120a4a161c3051f4d0ad633c968905ba0ad4161823d15dd0dae18d949480e72a9c039434d8d5a11021a4c8850bad0d163858daf11150cc62a194aa818719145bf80c31dd10ca6b8b8d1485e708f45a242dd81960b742c9858d16e624645c442dd95fe1a9416e874d173d0b763858775103609d20bbc1ef02ee20520f4c1e921d10b6ea1c91ec85b346a4a2a42d78e9e4b62061cffb0dd5027635d86670be21a8404e80c3049e4712166c38d15e90ad6b968b36832f108c0cb42a58d420b6a14fc6a505290a5eb3e955e852b09d445f86790e16222c6dc8ce084f309d4464882505f647c48618b4e84eb19e4b83422984522372025d38903f1000e001804a84e7000c502417f800605fa11ac003107d082e001919e83ff0bd417d8b1c83bf1a8438690fe836b565c12341b3941e250a05dd54b017506c6bf78b9c835f167c065419da48a0cfa0c4c681084e616c37e8748830307fca7841618cde32ea0a8d16114b9034663196e118b9032617a82fb1625031e280980481071a940f98082818b5e7434140c181a22f2205ed07b0c5e419a04cc4ef312902261c883b1030605440de81bf2fae505c68340878ede5e4a042c5050d4608dcaa1840d0cca26541a1944e8107610cb63405d8bfe0b3a028cb75156602645804029822e05a40b98cfc8007000c01488bf00a100a60148051000500a60418085117a42f413e80290006257c4c0871500ba0e541ce90c3129502164058029010a021c1f9894e81071fec0148083010e09cc49c40818d5e123c1f3869480e7086c51e4029800600a4028d3832aaa000a014c95500a2000c05f802912d901763b294110d7260244b94029800602fc014828712820e3c45e90bd0102017435c894b13020d244a7802d00de2a9c4859851053a55ea037c27d154e0f1202ec029117e202c0428087129626049e88371129d00a649c86a5117e1fec04180870051014645f87fb12aa020c04380510d4200a44aa893900ba22fc02886a1000619e445e90bd118a1dfc4358849010a022404197031302257c065939122925ab44b1895904ea25ca02ec955117e014449c803d1236253c99485952e06032a028c8bf12da1fec041808700ba014449c405d930222fc45e90bd10d621240018081010a02240419703019645249b6895906d6258a001c3eb00062552028c6a500530bd414b4003805224e40018083010e0bdc13987ff104201cc1e940038006246a014c029000624dc1f589c300de27c404280890106279428e886903da2442014c06f12c600a40288591010a020c02e88730fa606bc039c1ed013d017604280892722257a014c003005224c40378003125e01cc438805c80e702140449391125501764bc86b10ed620349a5805c805301bc00183eb010a02240398927126e24bc9b6802910e6247c412880f00ba0c5499f8395227623c2039c3eb00de0214044808300e627c44e181f310d214744f2407380de0214044805126721f2c894936d12c501be4c08051010a021c037807326721f2c8d8938d0f9e212c3e985950e9a000c0448083229202b405e8a9f134e17e4ada82d6817b267c10d89ce815b1c34ac1407380de1d340018089010601cc54f821b072e24a4499870d0d4e465c8a44073800601bc491805d1256203c769406f87d62554358874d12f2000c037838b153e086cade89cb13ea1a9c49885970e1a021404480830f4e1d5c42587d3097245dc0d8406f929e0214043938d1016367a02ec00307d602140438923271a249a028c3eb12a9003e2b18d56800725e41f5800301962554062800f12c6252c4c08029873a0214044936d23925e3a007c073001e0a0c18a8727010200a4a848037180100a602880730052003c18a8727071a017429f967529320dec1a6873f052a1d7a028c0731f5200a6039800f05060c543938081089604fc8b9400f80e60c5439380c500520e340cf80bd001e020c04383852bd60dfc028832f066201bc11a919b1b6e37747d28e0f213a383439f87412fae53a48719491018101be01480c500de457411686ad0bf24bdc04b406f80e60e3418a837f00520314028832f070a061c393808100de39b4c46406f80e60e3418a837f005203140288331065e1c9c041808700de36dc6f2919b0106004404396cf1bba53a40b084f7129204d2037c089010e45c4056806f1fb635441288fa080df00948718bb9052a1d7c39f873d2bd9014618a838d0e4e0224041808720423814a388fa5204a031c7cf8051015a01745dc823700de27d4112893e80a3021c044902101063814028806f0195031e04380892042020c702805b00a201bc4fe82b513d103160398081068901ce4aa8029010a021c4a78981271a0e6c405881d07965d0c179893f03ea23ca037cbdb204501462609396805301cc06280511ba2) (ReplayFast.packedGroup 6 0x109488c4079884a446403c40c5845a0c14536813519ca3eca03cc4250d5e4c7c266917100f207e410d853d0e064fb4062947908f608b4bfe86552242543c4d640c580f2109410d853d0e064fb4294853f0aa61abc98f917103f2085404f8ecd007a5e2c266849303ee01cc24f866508ba0314297928b0c7208b42da949f2a1e0ecc0cd962701fe032c0f2988f02da0592062c425043601e429e870327da1abc98f917103f20854266848f0a521c0c35780c5038a4b3c1ea9505238e1b2a10dc6af263e45c403c81f9084a133410d89492fde486c11f421b8d5e4c7c8b884252f1613342498059043611e42b194630b6a11ec332936f0aa61ae403c81f9090601cc11188a525aa424c13c8b9d01962c045c0937b1742163485a82f5194509e613a915f117e21acb0480ca84471abc98f9171084a5e2c266849300b2086ca31936f2ea658ea07fc0ff143204e4c1b859d0691086e1ee97fd090214c49b741f9884a1abc266849330ba322c2b3870328c607e49f6421580f2109435784cd09264c7c8b8978b042a451429e805926de074c23d821b23b21a5c091836105dd086e24984250d5e5e2c29e805926de51cc34680c5045a22bc1d6877106d9085603c84250d5e1334249931f22e21c0c9f682150a62086a10ac6af263e1094bc5821500b6420c1068ad2842b1c0cbce800881ff3ce47a08f451e92343c79f8f011e760afc1f880ff0ee501e603c8215084a14f437f985d0a7e1abc26686930d224c7c8b8803d241a434cbce86f503a608fa10ac4250a7a6174357978b263e0854841800900b653c210ac21515a501e621286af099a1a4cbc5931f092645c402c8079228a322c9b781d308f6483406240798d5e4c7c02c8425099a1a4c348978b091e120c8b8851b0a6242dc5fc820f042a14bc8b1912104460d84ad583d500f2032c039967d0b1a15c4436881b04ea28645f38fd28447016400e421ba8c607e61ee8480802f2bdc00b8b7c83ef1c1c80394fa83a7109422b94f6836345fc0ac85290a7906a63588975218609f40e992c518d1063e107809683074d9c74141518b66063c549414fb07a09fa095ca9f04350276356832507cd01ce04e8c2d0256054404e8569000a053cb708c1b171a01cc41e8acf162504ae04e83e503062e342da814f013a01cc6088c171762167c52b85571d2205245f1838d0ace04ac77b418382a2053c04e818327fe295a0c1cb8d029e06a40d881830b3e305a0d8c14f013a4ffc60841a9971a053c04e81a918220d544928e8d16fd06a65c685b5029e02740c18c170aae159c33a8e8d214a19fc60d4183a7fe02720a8c14f013a0f9460c414f82a2053c5c34151971a1a840a896c9114e42f40c180cb245e2de20c1c2fb013a2e3435081512d9222cc41291f1169e01cc3b597d716da2b3c35081512d9222a433a82fb171a1d3457c91610535054604e8b8d0d762e2433f809d171a1aec5c486b90cea0bec1e3807302a22b3cbe080cb169e396c5bc41518c1205420aac0a5106d024e59680930aa604fc6ab414f985a02760a78b8d013a2cf417d8db31715027604e814f05f62e2c13a88c9104a0f2c1ca82791719027657c809d00122e2c13a88c50efe22fc3fd8679029e237411082bc829f02745af400fa6b2003a04ecb8b171a055404e8b89029e2e2c0aa860900e62a54357974b0809053e4b28b8b02aa02fc13a88c7111219e45c680730d625c0c2ff814f05e259ec5bc958d0aaa1ae414b94070d2a2db4249968e82ab2e1c35681552f4a2e220aacb8717162e3435d81550e22566c57c41798bf21ab404b940b044625320aacb8b00e62e349c49725239623143bf86b500e610845c680cb16da141425a86a32c9610344c48b8881a30294172883726ee0b2a064c5f90d5a4acc04b83fb092e00940aa8236818f0e3418a83b706fe3dd4140818301dd02b6285984081071ae435d81b080e7027c0398083018e02b417c81f9170d031e03980ad010619e45c68c490e9a49d4a5c8b6c815b07dc100408382f22d7c0418609155607b4063807317165b840bc80c907a620744478810810702b45c68aab03da031c5c580730b82034488d8727010502b655581ed00e62e2cb708b8d073a02b2068c6650d0203446c38b2a818f01cc5c596e10ad22e340bc837503522b845658ae30d42199c14a8ac30736031c36e4295852a2e2a0d4c17900e65b842b48b8d16be2e240f687190d764824b728395073a2d3c59e838b0e4e537414281a8852b01cc3b58dec83ef39742b18bfa815b48245c44073819601cc5558b4f16f200545c64073971a01cc0bc8b5f2126530a039c0731679020e6168bcc80e72aac0fb8083171a1d340bc831512ca032c57c8b5f2c4e01cc13e86b1170e0f3c0564083971a1d340bc8b8b01962d7c041870d185a2e1a0fbc1f7080a05e43968275117e1dc45c6874d03ee2aac4648315053e0a5434f8179073230643f08c5c853f36c452d41f782f21cb43b881f707164e7a0fbcb8d03ee2ca454c82c7164d07de5c6827511922094462877f02f219e40fb8acb15be5b5414f41f783ee1d3413a88bf0e161a94c2141f78c1209d4462877f0cf2305c3528371080d05e6204840303ee2e2c13a8b8d0e9a206c88f8aab01962be40bc820116d91026b8184030195101e2d78c5e880b2be400b8b86880707dc5c58b8d0806))) (q (ReplayFast.packedGroup 6 0x51fc0508bd3224e31d2060c74f11222e02045c063079a005c2da808b015a03e4057408b879a16d40458031002e109409780732b6a1accb3297972f3a0bac39588a506ba083494482110e1214c45fc8501141204cc46d8b9d18863b848338547018104ce39888c71112027c0658a110b1a176a07cc017079a02b42da86af002e1094097835d1dc241841e3813f033e22948758d6b008a337c7b740af877a02ba045c42501161abc07c40ad815a236a045c13f027a018c04580b1118502be1af868920b102b61558b0c80c7018c05784250d5e2294bc5838d002e14f47ce87030a5204cc84180ad059a0dac5ea92c9238504ce1c696ce823f0a0409940af884a018c357978b027a04fc05790d1089600ec249835b1cda309a07cc13f027a047c26840af827e109435788a52f160e3400b8039015a0b34141836b25920eea031c3cd084a018c2b18ecd040251cca1897c50a521e5a031c6af002e018c05783cd11b6027c5cc8425025e16d41ae8ee10cea41ec07c8475213503e604f88db0b6a0744621816b1ad5018e057860900c502be21283cd002e0aac057934b268603e4ada8237308a0d6411082b5000103e61f98ae7161a2aec5e78bc7176a07cc48640af8eb6005c1558425079a0fdc05795b5046e0e5c8c1822b1aa6016c237931e815f55dc0398ae7161a54bc0c188bf00f321aca978b8f2226140426684832c6e2df2031c017173256d4c22835d173a0bcc000401780c6005c05780791d8a002203cc0af00c601e400b83050a2210940398165001208b42b381d1030a03e433f85b5018a060447b8335135903e6212816500f202bc00b80630012159c645985d075a14440e88703045a01cc18286af0cc216d4062818101f10616057801700c60024645870302ca61741d687270ace10943fe8749224a19fc33040af802e02ba0b2c01702ca02be6168361015d059603180790a22005c289800930ba159c2da80c5027e43ac116807302ca060447b9499030a424c69881731fa506167a48f010ade3d0a0c0c305027260dca81859d1f063d7c2ab951c82cb018c03c8511002e144c004985d191616d4062813f21d61c0c28d822d00e60c142808483097e46740b28139306e540c4cd95a321d905962da856711ee52640df875b22a234fc07cd0931a623ecc12a8f96802f018c03c85110a26140421293ff01f2059429b93af228e060401e839100ea01cc11685b5002e027c50c88db1a623f4c0b98f48802f19e40659115002d0606b1d9627030209d445f886b00e614dc28d90930ae2120cc2641818b6a08b404f8a1911b63f4c0658557170105961e680790aa603e49ff80630a22140415280730e9e5724065858d304a01cc2c6874f11b646b20b1c32b127503e603c842502c603e46a9846f0fc9058e212937d08de3b4207cc0790a26142c4f183110d6656d4031842504564ccc905820d02c611bc29b9505001603a499840afab6a01e421282c908de14dc0e2937c80c7109403c851101f206042a9856708ae11bc5a186b72f160d84a6682c902ca0bb40c2819b015e130485b90832a66018a0cdc72906c20b2498c94a10562232c9c78063ac4e018a0c2cd4925e905961b0891500d23dc2031c0730e9e16d40b28f6f00c641ea0c0c42500f2451c9d780f901fe2fec29b8059309a120c28880730a36140484996270ae221ac441809f01961754c3485d881ff14dc38186b72f1602c41c990d1262a099a07cc4250d6e5e2c1c7803d01fe14dc86580f90162434413383e12192394207cc38f084a00f407f90cb0d6e451c5fa80790a2216d49d780f927fe07445fd88cb2c4e016415d83e1013e032c0b688db0ab605920b6d0751ad605cc7b740ff813e01e4238855301f20e3c35b93ff0a22140407f80b103020bc40b688db161a19e4350954105d20a320c0c0b1071e1adc212978b0a164e3c1d88e61037e04f40c282a1007505b6058838f0d6e16d417890cb051a0f847289499213503fe03c855301f24ffc288816d079a589c5fa81652cb203fa0b2c18111b503fe21280790a224ffc07c8471013e11bc1c786b7219603fc24f80732c4e16d40cd93190576120c1f081651c4251b46b590610a462bc20cdc16d0a620eb4212807927fe03e4238809f08de1adcbc58b2f015e3134091819b26de24520cdcd8d1dfa059c7c4416d884a01e428893ff01f2154c22b846f0d6e5e2c2858501271e14f4039962717ea146c381852902da236c0b2848309a202bc62682ed1b4505b613a88c7111205b40c0c895161905b62ea80ca81ff232c9c7853d0b6a146c38180ff0cf2424c6c68e8b02da3e2207fd62700e61adc46d81650906134415192e081f301e435b84252f1617f49ea914508de460a03cc42500f21adca5e978b263e45c405780ff17f2074c2b3809f0ac611ec59781f70d0617f45728c4d024606041c7926503360f5407c84450dfa06da07cc6830d6e543c57280af2406120ca5e82a31b5223bc19b911900e64cc417386b901f22e4c0398b810de607bc55940f984ea22f485e80cb01f24bb45c1419b8d6e0bbcbce82a3054e0c4c998418180f203fc35b8425263e45c45fc856703a611ec34185632502060207fc0ff00e656d403c86b7263e02bc212920309065e2ca5e8b2f003a159c2b1962726de146c84981658e9e15c44369129103609d46298b9881ff) (q (ReplayFast.packedGroup 6 0x5c17c954b0d621cb41b78b4b16aa000433892f106b223141c7877f21be4a14065405b802e0be4110811f0d6200ac00d8b971682553c02f878105d22d4ca02827d266e016cba991d8823f005c17c822102ca047c33c802b2c4a23143bf88bf0ff63ef414998b2823f19e40159625118a1dfc45f87fb002e0be40b2822105262c0a072c0ed023d035617a82fb1631017e338823d23ea4bc2015c017038a005c01597c10d92017c2ff838b04fa0354aac801b0a5e53ac3bd8893028e02b407283f317ae2f04abe840081cb1dec2ff8893028e02b413e97c1283a0e2c35880e5280a59b498e805b04222b340c983d50c7e34da072c38b0602543496481910705035606a80e48057005c297802b071e1ac486f814500362e6c358838f21be06bc00d8b7c828b006c297805f29d605140bb819b0cf21cc4463888903a60e845e085f5178d074e00d8bf10bea2fda0cdc67929c505de02f852f003619e45fe94e2828b006c61f8c5518e2586c2828d20805714bc00d805f0e162c140a28073002e00ac61983f317ae2f045e386a32bad00ae00b81450a5e006c02f821f00562c140cd83df043e1dec35885ff0d2a438c33186ff001d00ae2ff9803048a1b2401541458ef617fc0a282cf1f1a05dc58441458a5e017c00d8b05028a066e35c93bb0036309433c92cd0f8d051602f85ff0056600c29781450e1e066c32e801b0e16074c1f983f9174e2f5c5e0957d0d46040a0e9c5ff0d621a5424d94070ef648420cdc6650e62232441281c0828b17fc02f802b3006196c33186f50289017e297801702ca14bc0cd805f062a1ac413a88c9104a3c340e0c01b17362d8cbdc8b528337005c02f83150a5e006c13a88bf03360f5c1a2419b80be0c5c383852f00361cb4b0e819b03820716297816480bf14bc02f81b9802e05963968a950011017e00b81650ef617fc39487090a525a6c29380bf043e00ec17c93dd00be42220b2c52f002e05920c9c38b064609f472f41658bfe1ca413a88bf00365a6c0398c370e9e0d12097d4d700e503460c580ab871a291c94b401b8e16006c13a881b0156149406840bf8a4a149c38186b104ca0b92055c12f0c1202ac05f82ab03264d64a398563072605942068d572aee09ec30383af01cb1ac415981fd057103460728072815706e43968361002e034417c81c528b219e413a801b0a7a1034097939d2bde14e40dc881b0d4e1cb438581d3130e01cc1c986b106420a1cbac98930156000416c902704f624f42ef877083a7005c17c867904ea22fc447801b0a7a1034a8a85ef025e0e4c35897e3273a1ca489f87092eb20c64055841b0075071609780d1002e0be41c986b12fc606e433c801b0c121cb409f809f06c2071420685352bde078483b81d30d0507862ac8b7f03a744fc6ab41c5a8e604bc068801705f20e4c35897e302aa09d445f867900361a9c0658593018906e600b80d501a3006c353867904ea22fc44782210c2a1034a398753241e032a00dc01b025e034405f86a1002e1ac404782e5037244fc06a8221238a2dca0dcc0d1025e005c00d86b1011e0b94304819b83ae0352068c017003609d445f812f03c25c0c5a596192651006e00b80d1033606e45a586a1002e006c5bb41b9802e2d6a0cdc01716b60344039801704ea22f485e819b169659045b541b7a7b24dba0cdc01716ed063e9c78072830b439c38440d1802e2dac09786b1002e1c540c2808f01a2064c1818563015a0b9429c85371dbe087c09e901a81a304bc358838b011e09f400b8609062a57ac9bf818f015a03420c7c01705f2521c1109377219e1034ae64185ac5204ba00dc12f0d6209d44648825117a42f445f880b111e19e400b94bb23e2006c0bd859905d21ae43089407044209bc17c4183a2e20aea0c0d13902ef0ec413d8bab00750596a23985e82a309ec44f40a980421adc24a943502a25c840548e3482671b5c81a412f87b61824094c017152903fe2c1807281f34d4403940c58e16222c6dc97608183005c6a98d570072181c0c740af8a3a48bc9fe88e102ea21ac3e68f90815b062c13e8a8f1a0e59bc4be92c881170e2cb0f925e80f3333467240758dae56a2031c70d2ac1005e00b947d00c5005e0318567000a005c1ab80630ace001400b8075084a04bcc2e813f1d8a16d464586ff185a1ff43a488a50cfe43ac5fc80ff0c02031203ac0630ace001400b842500ea0d5c3fe407580c6617464586ff0e0623bc02f85290ace0eb43cb842503a2001400b931f00ea19fc1ab90ee80eb00143308357262a429a031c063084a005c03a812f0d6602bcada872b013e17e48c1823706ba11d4237931f00b623bc7314063802e022c03182ab29d601d41e68ae72a5e01cc3a78425015a1ccc99e88bf0d3e01e2057c6b300ea109429b93af003a1c0c9604063879a01cc03180750116027c0658ab316ae05dc5c0408b8d5e3b346b180590ac62fec03ac063002e1094097808b0ac61444ad5835f077a01d43448f631dae415c050c169013d01d6766842530e206e435794730a22158cada807517f1022e00b8425025e0f34045853f013e0284094835d08ea16d48498e7e81430f340318425011614f400b85b5015a02bc1c881c30162146c29f8553013e01ccae480a10556060c45f88c7103621ac44480cb05ae1a7c77f40a1ab9201cc59880c116a2) (ReplayFast.packedGroup 6 0x5c09440af80e6032403795c90e9a087c2c6859d1116233c4709129298a074c10086b1264a120c857814c8153032435c86bb2716074a04bd70301961414064814d013e155c31a407583a6047438c85f10d763c2c81f80750dbd017e09480c900de572410f81551b3614940a6871b051e032c2b194731dbe106c40b94f3072a57840fe970300be0b72037c0a9015e01bc2fb86b504fa04ac14e80968237168c0a6406f815e1ad403740af815e044405481290192046c06585930a0a0664c08814d03da0e8407d809f0aae4c2c31a81d30d7217dcba0945a83db07c404f41998236032c08882150191046e05781550236604484386b51e1a14942fc831f04f624f42ef82108237032435a80af1e1a05340888525018a17e46a6958f02260e6c0aa809f03da066490480fb26de074a057c111019201cc05780cb1356032405481290b1e087c089839b029a1c6c2d1945f2e3244c406286e911c2046c18f4227890657640a642238206044a054c421018a03240aa8aa7022202a400ac015019502a62108155154e04442fc9591018a07f406489ab0152044c1118072843f0554114819f03821a8c3508129003617e455395910192087c11380a9019508a606281c10d461a8409484210035089e03981110eaa1a8c35081c10252006c10f8421019603144d5811304470e6ca2f814c81531abc24a9011244e4a3c054421f83820554350801b154e0444210821484031ae4100421b8a0a04a210ac015018902be10a80c5015e044400ac015029908562fc858d0ad605542108129043e1414172814d0422154c31a83432cc10846bbc8536815f07f413e86b1010602bc0a64201a45e05320fec017018a165c09440a982a202a401d41f983fa08040fc8eee840318ac77c41fd86623bbc2a2909883f33afc2a2862d212d07de81d8f1d0ade40f20f7d0f503ad07962c9894480bf1ca4a7d805e8037006c5cc40838036020a0f0c01b05e5014600d805083a7006c5ce41c5803628620e0c01b26f506e600d979a8337006cc35419380362cc20c8c01b163505e600d89c082ef006cb824165803658b20b0c01b13a5055600d897a829f006c2af414d80362e020a3c01b1785051600d8b228253006c5ba411f803630e2089c01b16cd044600d8b5681f7006c5a240ef8036316a068c01b18e9032600d8ba0818f006c58040c580362aca060c01b15b902ae00d8abc814b0decae2405fad36158cb38405bae2201ca015c6af011e434429a93c2804b1494039401b8036009402d842111ba089c2fc8229309e1ac401582e518f64e0c45f88c710d6222402f80cb281210ac6ab945908ba59dc592840b090601ccb3e90af2abe2daa02fc0250036613c183404f85f62eea016c505002e30ea00dc02d005619e4b1288c9104a07040129703005619e4b1288c50efe006c00b8b9b009e032c9428b96809f006c5b840258372005c015872d11ba0094016915d0e5632840bc4025805a016c027802503722374c08801702f1013e396804f02520022027c05b04ea22fc33c802d00561ab42fc88dd002e45740bc920b1f7a14944a49331029e1ae4074804f2712032c02f8beb2d32031202fc27500b64e24065802b002e23143bf867916fe058440c8b1e809f1ab439685f911ba00ac9998d3f2e1d00b602d804f11ba017c1c6802d01a2029401680ab271217e4356984f071a109c04080fb0a22191c063958b241a0eea02fc0c100be01ca060c04f11ba016c01680d080bf00ac396805b009e00b4c2780ef0ad6017c46e86ad0bf24b3c08880ab002e0304a0480c928461cac237847506ba0df4384946300022b6c73b41118e5a016c02786ad007a5f3a077c1370e5a016c027802d309e23742fc86ad071a457407797d7084e070cb678081114a1dc490695ae81df016c2b5804f11ba00b41c680a581920a0c1ff405f809e237402d802d309e48a491c85f90d5a5d44077811123ca47e4068802b029a368a027c04f00be04a4182405f8056016c02f80a50e5a1a0c027822d06ba35ea052d80304923eb4a00404f84fa1ac402d819f00561cb448a8683011e02b4b1288c50fd6029417e8113130a013c1654113844209f414382e905fe0a9c1318269143e0f647119026814b1cb4015891500361a0c358805f00b60e3405d8359172e24b41e28bb520fe5fe46c8405f80b60e34015803d062a266408980a500bd044e396803d02250296547827d02aa02949bf961f280a061ca5297f924624bd40f58d691a25017e01e83a280b7006c02f8b9b0e9a2abc0158b9700b609d446488251036047c38583eb072a430c0e087c916e2499c06582c716f9017e08f805f071e016c01e86b1005631ec00b90df2c3205145ac976516ed051600b805f023e1ac41c790df2c32032c0158c7b04ea231c44488bd217a1d340a2956516d505162cf96ad0aaa557c5b9405f84ea22f485e88bf0cf2047c358802b072e005c02f86a3018a3a742cb8ab5154a5694551405f96e62ddc5a595a516b5016e00d805b1736016c01580172d12017c5ac875116ee051455a405f823e1ac4015839680b700ac00b82f92a96047c396805b00be051c1b7835d0001051e358839680bf005c02f92750e9a00acb44814702c9017e3a6801700565a2402f81471d3a0596ab28b72828f1d343c08aa1167205162cb956480bf047c02d812b0056)))) (q (q (ReplayFast.packedGroup 6 0x32c0a6816501f5008601980170042163c0944021819201940478033071a020402e80208113061c05b405d8226019400a808f0dce04fc02e8dc529e501760198071071a01740ba808910e6046c2b9408985ee209440080d2810300cc3a78071071a1d5c4008113012a42b41ca93c701110086baf8021037a061c2fc80b68043008421b92e52eee1892032c1810102032c0a6801700ca166c01e809f012e005c10d406582aa019204bc5570102025c00d80710baa221c3bf80a701560efc138851b00ca02be04881768157051c33a828a814f05d4b4280e4812f047c4d48064810300540408008811303ec1ce8112810303343578081071a1d64044803d015601fc2ff80970e020c6c7f280a72f3e1e8497f40a7802a0e342ee978d06f229240574097802a033435780c9007a02ac2ff875901020224053809701ae5e7c983835d07d9035e97f883309fa48e434e837b2b3901fe03f85e881a74f2485640cdae96060205bc03b0506476434d80b189ee52fa053c081014e006a057ce51272e5e7a053c38d07020e5403886a90e1a04a4b8c814c81030e34040975b00c902061c680e506d602c4383831d02ee02440ee407f9a6a4bfa038c015018d01961c680e5004a45641c680e50162068202ec2f7070a0e0413583952c8500ce072803280b757d400a838d06d6016c06d81bd149227cc02e807f011e1cac09e8e6d00763aec1fe808080bb023c38294f3083e020202dd5f5002a0e34019808f037e292402d919d00ba035c0538107260a52fc01b806507020f54068815f00e102b66d38001008618cca588eda80cb0e3400a808f037e292402d919d00ba041c01980d7260a042403283d501a24944038d09b013d0196afa807080bb0e341b58065016e02b418e83b280b700cc051838d011e06f452481bf06d6016c084810700ba0f5422581cf28ce0ddc1c68a49037a00cc04780af0246027c068909a815f3aec7368da30d2a18fc3298d3680bb0e3404781bd14920dac1c082cd0e0a355c1178b2480b7005404780b7015a1c1c02e94f28067016c04880d301ba037c070803302925d2c680405b871a1d7c02d974b06d602c406680af03bb292401d40cd871a0544058836b002a01cc0bb85df02a606fc0de8a49244602dc8b2803b2dd6048c19980cc82a31c0c38291e302ed016e02d8151029205dc27e8a4a839f0e34140838507061c14c1f405b81620e341b58a4922ca53cc01d838500b63abcaef40b1816204ac0bb4181802a00220b2c17501ca58f404f4157a5ca4f54108414981ca0602025c0ab11ba012c055411d895a4c3c8f088de81c703ac06d80e122450306063883d019102aeb818121038a1a0c11680c1018e0bd493c910d015503063418915038a0ce2055c3ef122a48a4090809f038a39c48bf8d3281330264bbe809f0ede02ac2b1973b02c902ae1ae88ff013d026604c8007013e1dbc2f585e908e20d740f3839101564c6cb5d80728157398c9d880f8813348a408e835d07c6077407c4007807a08040e7809f02421dbc1ae834d045a071473781571d6602acbeb80e501c6001c08680988157027c05581490181073e220838902421dbc01e927b0d5a073a100c76f06c9073e0cf835d045a0714737967300a237a20b3c167197d059629f85ed0bd2119c6858ccc824304dc9c985290ac642243b780870bda485c090809e826303fc0bb8131302d009e0b2842d039e080401395e68403113c0b285ff040210b40e7866502ca1c9432c94850cbd073e0b282010e4a009c33287032ca6009485b8759089e073c17686590cbe600c27882e32585080621593c083e300540e241ed826e045e0128538805300a408b8efb02ce362a0b2c42b0cea19bc5cb40ef89d652fa068c16501a2166c077411f8b1a163c08f41ab804a03fa0ccc1530301062e2b5915480e7161403941818b0e01ca0bbc58900e5054e24a807282a31264039412b893601ca08ec5b300e503960c58072816314ac03940af8a5a01ca056c3890355017e2fc805e81530fbcb6e409d8d5e0f2204cd7032d5d025e06c80e481070274c224075811a0262037c58d2779017e356942280bb181412b402b81da507a00ac07501060314358806f2b92032410f805d0056025c02f81110206044c1c790df002901d610f80c90e9a01bcae4805d111622a444c80750035025e041821f01921d3403795c900ba222c470802b02aa02a454f8151244e3e34088943530364dd407d859926de53140e94083843e03243a6806f2b92017401580830152125411d85012782513a041c1290056055405681110d6201bcae480c90e9a087c02e88cf2362025c35c86bb0106074c13585ff264a0da424d80fb1cc2516a04bc02b02aa02b408880c900de572402e8097043e088a02ec02b019205540fe80af0d7202b4088805d0252164c0659703022605341cd871b02ee594202ec1fd00560554064806f003602c424a89e704761034280863b03a6060402e40af83fa0e4c0158155280e054c094859301961494007402b82aa01cc05780cb023a04ac0fe858f072604a435b9407005643442f194bc8257047403980c900de57243a6821f119e44a4358812b0d76074c113932482571ac405780cb02563c34089412b843e03243a6806f2b92222c45496c90035047635c8073019201bcae4821f029a1c6c2d1969d0b1e) (q (ReplayFast.packedGroup 6 0xec48081270c9d021695a80848153001c0128537083627840598085affa06aa013c05f000e00940498537004e02145764027800e00940498537022e02a43b58e93300a61e401380571f0a3ddc754854714ed02a6012806f012614dc76f811700be001c00b88cb0282049407c8eaf01a6509405a830927ea0ac443d867f2871026602f81ff0585024e2b380068123001c0488567022d024600380810ace0236003805f01220dcc0128021027a02440498087072604fc6ab800700be1d6401c808d0e4a1c9caae80bb2f06624410798891a6e48c4872844d0c02050c548408d8eb200940f7808c81275d9c0ab4091800e009429b8087072604f4010939d0eb21cdc04881570c3a0236a17808c812300940438393027e00840f7808d285e355a046c05f24be0ae406980f300e5021e56780068103001c01280810aca14dc003805f010b07a43b598788103027c031c007002e30b402f8b0316d2032cb4c8063173501ee02f822d027207fc1828c9480f3017c116813903fe0c147d8406f985a001a032c7190e362dfa02fc3e5000d0176a60888d1839016e47091b102f5014600080e7298e1514a20401b80365c74544401b8b46006a001d06500063d9a025ccef1aca010c020c54716fd00f618286452a3a07da019c22f1ad9006e2ce8a6e800b001c59080052a3a56243868007000a03dc003800505ea0becb4f8b0f0a0a01ba00ac007000a0c146668079026a349479d804128f5004600380050215003e3a78daf2ac500268bf9504800f00540078009002200949a4801b00b60024003852f03a5001e00381fd029a032c06280c90b3e07cca2996ac800f002446e915d00120044003842b031d001e00880250012008435680068043023405740078036001c09e8011004a0024882955d03220c1421593492812188c815812915d640c425480b08037004400486b308620082008c1c10022199494e80088023004400486ad01262732008c0170022074c0d380d10192016cb2a40118a5e0022007c0070225002600a8009000f006c008800f08821ac4003400f80660044025814d01920444063871b00ca03ec18783a100f604a400780c512120202007c04b00660044012801b28c2026489f800e8023006cb8180c7002e04a4008803d0152006a01ec0110036053401e84410192031448480cc807b032408880fb018a0e84b0540118036127c090803d076a48a4ace80b900a200440f1808680a3006c3b7803d24520ed41f4875d0159004604f822d038a01446ec80111b6a47440b3403d80361dbc2b1807e80675c0c00dc017002a00f400d81b9009614bcae4805f0251006e00a804b00361a7cbd281928037005c019804b003614bcae4401b8252006c06480c703fa1d34065805d0189006e0fe801b038a19d4a1e88a90252031c14580ca807b00f404886ad01221abc02580d703fa021408f802526b24dbc2ff841b0181035e094801b0cea032c00a8111018e0a2cb1088a8818304ac1a8409181ae012c00b80c101c20244012913f015a075c0f88fba8123009489f8729284a5ca45278aeb074a06ac07c8125012213ac8c893b124b251bca108fc107c6115c0c2833b2edd038600b80ad01c1030600b80ad0096035c0609425149e038401281ab01f20e94575913f01224ec492c8125027e115c0b194ce81c3027c0cd95c9023e053406480cb0aae431a06bc01700b5030605680c10096019408840c181a2028c0f88fcd002a08b2056d7a50095020e0129105031d017e0a680c9019604440f280fa8097005402597250181012e060842b002e074c070804b0d721ab42fc88dd1292017c9bc92cf22ba4ccc905820f258201540c794bf01da581c04f803d06ba056c056404b8096030406b88dd0bf21ab4ba992d5002e020c90594a52e5202c40658593025102c6063805b05ea0812041c0172ea6030446e96ff22ba17e4356842b03a64b040c7874f023e02c44a68033007a020a06bc0c101ae2374906894881af038406080d711b90396293853681af030430b861b22ba10ac00b894926f2482c96089cd031e52fc06880a301de48e485190911c86414425680d681c34a7406040d7802e0bd40a240c183a60054060801a812b025401290f481a703a489a40cd8d5a006a05bd82100fd025e0a986af033205dc3818d4a80f71abc0a985ff00f61a6c35c826b272900860a993790bf21a6c16f8625012e1344a058021049902aeb36820d2f31029e5bf85a32da5025e0a984cc812b00d418d9111041e5ecc6814093802e17e446e92c12416457495980b11291020e0dc805b018e0784028866f05ea4e640418c7e811f35f42b78d8281133df47bc856f1e1102160bc816080e3284c43d406586c60094394807100ca04a2038c5ff0d5e054c00a948080cb127c03280cb00b601c4040c52f003501c600a87510e1a09b44268025227e1ca42ff8155043e031c0388483025612dc9b79359018901c62c980250e121d441b180ff290204c42cc875d0125019601285ff0e521c2489f836302aa0194007813080cb0554012812b26de158c76f405d8f4e02144258221096e293414c405b8436032a019c0210d5a0192010c065004208840cb808f0bf2189421b97a300660e3402d81bd027a02da02dc0650042088404785f90c4a10dcbd18197011200ca010c0710d4a0084ba5805b007a) (ReplayFast.packedGroup 6 0x1aeca1c894900f21ac4a1c808901621bf434b40898eb650e403c8091286602aa034c06320ee1664034812101621d643ad808f089a0224070803911265d14048973f00f101a6031907700d20224047c19909da5bc2044c44d01c21184449973480d3092412580392de9018e33280d10242018c03490790c5618b483280012f6a1132034c66501a2048409887592fe200ccbe340638cca034409081310eb203b40cc824b2066000436a862f20f200cc83240619dc23dbc83385470321017e09385e880a70e543ad81b502020dfc8588142808b034c9d1403d8216030c0b2817503f2405a018c0350062008c73682830d2d006e02280c50036005c0298cf5007a345a029c03b239e048c196917f2932485c0d380eb1a1203e40479471297d00f604980a11b010076226929101c9006e00b80c500de00ec0d3801b119608b405f8f208037006c01d80c5034e03348d28093046646bc1a991b900a6443400e803d02a500760498155003a01a42368114807b024c3788d56803700ec062805f237245c406d80d923a2443403793db0126005c8d28155016a0484195832f00c250e412389f725f20ac401a8039075a0094a009305031652fca078089258600f400d8fcd037e04d200dc74f003606fc03187611fa1018606280930466014c1218d57216e1e7c9b7405f818a0114037803b27b634b402f8d5b04ba3614092812901f602a401d954d287201146ad80931b02005c062833519ea02b406f80d901da090497c8d7508f2151c03081b91aae3b5415840ad80760cbc19a954d2872024c02280c5048e27dc01c83ad2802009429994632a6202cc22697fd1b06036c075808f003602b4bb587dc80bf024c6c0806f00764f6c02f833519ea028468b405f85aa5544c0181470eb21d6c07b819d0571017602f805c809f017c027403d80be00f2038c05f00e1022e02f808a81ab017c06a41bf80be540a0c4c05f1429001e0c48006837b017c40341b980be5472052c05f014902ce059800680d3017c03441b780be07fa0dac1db000d040602f8100835b017cb7441ab80be4e9a0d3c05f2ab9068602f9588833b017c92e419b80be547a0ccc05f2461065e02f8a44832b017c8f34193998a001a0c8c05f2a55063ea6e8006830f0d1c003418580be617a0c0c05f289505ee02f988682f3017c922417580be25420b7c05f23f505ae02f8ab682d33f5c003416780be2c120b2c05f14c1058e02f820282c3017ca70415780be5fe20aad805000d054e02f929e829f017cae1414d80be5baa0a4c05f24f9051e8a88006828b44240034141a1de001a098c74b000d04ae3a1800682531cf400341278ed6001a092c739000d04863938006823f1c94003411b80be303a08cc05f1815044e02f8b5a8223017c1e0410b80be0ef2084c05f0611041e02f83c281ff017c5b240fd80be2d8a07dc67f000d03de02f830481c31a0400340d78e82001a068c749000d02c63a3800680ef017c61140678e7e001a022c0c500ee019c02280b100be001c01d955d00de035c79040b181623e4c12c8fce818f017c9654045800e019c0228077018a00ec06380d12da2035e29980d681a3019c0628045018e02d401d8077000e0cac06880d78ace1202068c05f2892018429981b6818f001c823825f1f5e30b49ed4067800e0114062803b0e8219fc03380b5018e0cd406b80d1013d035e02f807724620b54b6882470a6600e48ff40d1a08605ac76740c7800e00ec3a080d7013d02a60e594632fa5019e02280c504a2019a041c8930899019e00386810106019c04f408380be0c141168fae80cf001c01d86810e7a1d0403b8067055a232c86c82a918ee06ca022c2550089019e7e581731e89011606280c7000e30b401d93db265a083c7ee82bf045a0a1c2b380d72016084caa78893288e005c07e82e900ce01dc130900f0e721cf433f8f212806020c1569463200242a46fd80b3089a011480484a7035a135405485a51581031e00380fd018a098412d8fcf1f2619fca1c8fa3057e034401c841b018d0346003867f00761cf439c85671f96038476f85372fa6454c068845306420cd419e81251d6a3f14787816b140d0386003803b2a9a159c03b80250a66518ca9880b303963f3419a88f70035035e80581731ea103468a981b4819b017c1ab40c9889a03b412340c7800e01dc01d826104b63f3c7c987410e7219fc123954d08f203b497c40c5800e159c6168117018a3a2448380a31d0e031c33a8c550b3a312a063c5a30b3619d463840c5800e159c29f84531d0211b466e867f081a30b40628b7f018e29c431d8a76818f001c2b380af1d09031600385670a7214a474285470a86393c90b8e86816b017c05a40c180be067205cc05f16b902d61ab803a816302c4807825f04ba350c88681188163094c128824f1b0a443482340af82e605c473240ad9a2e46e473240a980fa3bc40a7409180be0b6a01dc03b013d01ce039817709ea0cfa042c00700be0c6401a8727048e0d3cb999708810313ec365403b800e00ec6b38f6b02e6159c838403b9ed6024c838816902de3b748d28e7a804f02440408007004a024c76f8537022e009c8b8846721d6443c8e898051d5e01cc09294050329009e02f8007004a01bc04985370836005c76f81170042009c229844f300a2bb405487590eb60214392908b1196))) (q (ReplayFast.packedGroup 6 0x6409080d101c201a40c7802b005a31b2015c01900d22dfc0c781210162001c032875901a21994006802b00da032a015c1210056555c1ca86a10e1a06bc8c9402b8d421d341cc8c532ac603fc02d8b54803300ac00c80eb02b90066017802b279e0064006806902b6057401b812d01d20654226949b0d9600040a580a102c900be929802b803201a4006802b02f24a5406380012e8e00f422680a100962dfc12a942c80570064006800100d200ac0ab802f00c6011430097310652052c2e58196805f00ac0348157003200340008127028a021c05880e10e024cfc017879b1196429a017c163029500ae034802b005e007201ecd37214e0384449402f805600640068007033213b427c803b2e7e00bc00086012e62052c2e48196805f13e427681688057003403495b100710066034800d003206540cc8157021a06b48c59171005e00ac01c945d0e020c6c05880d103560384a15402b80320664034929108c200aa01cc001000e00e40ba81650286014407085991d1a059a01cced72f86414c0209056805f45c400c810d033206548c581ad001a000414391a5279e057c0dd8ba9005e05ac80e8f631cf2387407a80472459006601c846d0032061400685370a7e1bfc38187070a4e4d749f74039803204c43ac875b0305006600c80d10dfe068c034801902621d6ca3a802b08aa051403180d10e021d6402a800d000e5be467391712ea6053475780c304ce050c01e80531f0208c45bf842f0aae0182015d6f301a1006602a80e10462083c00c87590eb6622200cc46d2de602c2006c00d0056600c01c804d023e064c05880192f31013601582492fe2501a015c00d005600e60ca8199237500ae015812101621d6c3ac80d101c202aa015c12100720342006c00d024202c406887590eb600ac01cc0fb287100ae15c82b701f650ca006d8030616047c0c980b10eb21d6c16980aa800f001c0658017013214145bb4007800e01a40c79551000200e45cf400780d22e7c00680ed005604c406881450eb21bf402680070c424a4400984831405013601580d1024204c43ad875900fa02ec0008039847a2d1a015c0e100fa00e4000823d001a03640158b47024202c43ac875b052100ae02680e10072000411e800d214e00ac0408017013100ae03e86b12a9e08f4280804903d600ac241804f0103063c5a3404f802e004a026c0e10072003407684610106429a01cc00d05c203b4026804f205240cc1248217007250e4070807d28ba1134c00942d02e9013e006804d04920b8ca0381b6809b50e409080b10eb61d6407080ab00f90036006808f049650a409080d1036e3e9c0708138801b000411e800d01a2048402781fa801b000411e800d168e063c03184730076118402682fb205a18cc81c93a30196172481a404d80ee141400b811a801b34dc853800d28ee020402480e1046201f410782130d625292006d747214e34dc000804d014202a46aa80e108b2114c449803b20561374226807d050e13e42799035205e1724756800d023a15bc0b88e151e3603cc73b40a98dae116401d40a1800202a40264099807605ecb94806928ee026403e808f0002028422c8473009a2e7c054c0430c6652a201fc06902f6000c0098633090600fc2a18b7e814305ec0349729013201f404794771a6e35ec02a94070461026603480e1026203443ac86fd0242188412584671a6d01f61168139013101b62e78062807f01a4a129729206a51dc83e80350046000201ad43900e9008e36a907b08e65cba009c00300da01a403180a10152004ca129729149e41b405a9191233a52b416280f1021e38840b68d6b015a00fc03e87850fde08d413981c9038e416477080a5029e041c1a0902506c648f4000401380c601a400180a1015200ec08284d90166008c00082c1006a02d4022906f09ea02b42de801303c63b8a05ad07d20da1a1c3468691019d00d603180690152008c00082c100da03a4069907d20da1a34348983d204a416410387f11e4a00d49e78ee103aa0bd46024035824254fa011c02301a60b8c83e402380d250e4123824b004600d409080b101a21d6403c91d8816700ec03180690006028436b80a8815b018c7b78f6901a613d4a94833f0b7a3c1c7b181e3030e3a8c125854711b20002054d02f206a13d4a128045067e16f401d8f5b207240a40f182d100263b2a050c00300d2018c2a18b7f0122025c01d972928ee40e47ad85cb0d76314204bc5c90195024600180630a860bec05c408fa872092ca1481212f3202c2001c06900c640b4047803b284a5ca4527906728ee41aca5682c50006418c8ce91911c3e03c408794cb1aca3d9c01f81cd02e601f43c4820a8007509483380692e5251dc83582c500061b54834400389c211cc2328d6520be000c0e68f66811f40b403181050db61b5c834906b01f601e4ba980450002419c03582c109b6172404782f50122418c25284a11c3e417c7b3932f08da07340bf819f1aca1f5493740918d2260f480f905303b231e2047c2fb023102262a181b880c7018c034c0fb0281018e03190751d5e034c022810900d25bc203ac6990d3a1d6437e80b080d33abc06980a3284a01d404b406380c62dfc065859f173d018e031907700d201e4ba981572e8e4a2496f4079a87230a419e82e3024208640678759016101a683c806901ce) (q (ReplayFast.packedGroup 6 0x1c005800d004e000c04f813f027a005c0a38daf003e003c0098007001604f409f8003026e009c090809302562bac00d80cb013e005c00e81f5003e01bc6d7800d0b9232447b6400d8e9a1d3c046800c803f005c0498121135200aa001c09f000e005c013814700de00943a7800301961634b6b800f834a032c0078b9b01fa0c9c5be400f81961c34007870d02063a3407f400f97062a745bb4003804e000a005c02700260484049812b002e14fc29c842d08da14a41d5949902b21f8cbbf40078026009c09080930256199400b814700de002c00381170a7e14e43a78ad7081a10b423687030a52027c666803502b2037407480eb032a42dc365818d001e007c568869f0d29007e05180a703123e2c7af86d70045003e03894072491001e0058013004e0484049812b0cca005c0a3806f026e007c465801b235e001c2068533085a11b4ae5910b00660d4c0de8073252a2b5c01d81950e1201c42f7800e807705bc00cc019013d00ce009800b000e10b488595cb004e0484049812b08da01bc46583ad002e051c123943901b20b54069932f056203e400280098366027a003c013075a1e7c0498027028e14dc0e88007089a032407581bd0011002e01380130242024c0958017028e2bac2329729149e1c1c29f800b02220d4c1d68246805b604c013c013002e00cc093802d013e009c06980a31d5e00ec08b91b9021248640d986db00ad00ee093802d284a028c0f6801a804f00ec33a803d004e027c09380cb006600b42ab859f2149009e04f803d007600cc093802d0cea00fc03b811b0aae141484f8cb5284a009c2cd90a4807f19d40198127005a0bec5bb80cb0aae141484f817b209500f65c1809f017200ec350870d024e1d340658b6b03ea19d417d85930a0a0d9c0ef8103116622c45548b4d104a222418a83d121da04ba01dc06f16fa027c093803b0aae032a01dcb9b01fa049c0658b7105f6167c2c9882280731ac413e808a806f50e434e4001850a000201ac335000100ce094800080630494000402f81ae0002016c067000100ae8d78eba8053048400940239ef602bc68b401d8a0a044a00cc1b30dae00a2009c0cd000100363a6807a800f000423c80d708f5000e9ce8b208003024c0038001024e051405884650dfe51ca000c00100d2000c03c800708ca14dc00b80250a4e03bc01a400380060004070822d000e11cc00690a68003018c0348007026203443ad87010242004c00c84390a860074000802309de030498180450752078c01c4023801a01a400180bd01aa40d200ec01300c600642a1854701a20484034824b3002034c7704019801a00b4034800709da0072009c0d102421bf40988759001a01a40018b7f037240dc009902d2ffa00cc34a4013801a01a4317862b00025fc481c400d800603da003c069001a004c0a280e1000e049c2cc85e4802700ec006806f0032004c003c003045a03dc003802303423e9c48b94c302c1008e00180f7000e3a3406a8fa7044a2bfa00cc01d09f613e40bc97fd0006006407095188033018c0018007045a05f448b8161306e0e742e49058801b048405880d10eb20034229801d0a6e1c0c071400d8006048406880e1045a063c07b803b001a004c00c90351f7e0bec0b04019831e034c2de833f03c6061a009c003045a018c07b85c9306e3ee40448fa6801b000c09080d101ee003418a8013003201e4b9183150242034403c834f01621d6c34794990709006618a80ed024202c43ad8759031e00c4123834b09fe1a5403a80a3014a0542009c18f00550036076812101621d640c7800301ee003410e809d0906004a006c1bd024202c43ac80d1000601e427b8be904725202001c0070e9a003400c83210242063c00080d100c6199403480e100ca008c07584d5033200bc35c84f109f613f401d80170026000c1fa80970ec6329481a88e111c60b04447803d0a8200dc0a4834b061a22843188209013610fa01bd41d2a42181c01b403d820a0b041fa806500d602e45bf843d0c6220d48cc88410416477c243848b049e0e7c30984a313b6312a017c017005e166400c80230332063c031800d000200f40098091090640e401f84fe807b008c00c844700d204840588759001a315c071827d037a08e2017c023033200bc27684f9007604cc83e402f8046036c00c802f037a00f40d4907c807b00bc01181bd002e0064011819901b6063c031800d000200fc01d81a9026500be00c81210162008c0cc8759031e003411c86950057120c2478012804700640c7803d0056008c00b94208047006409080d1007a00ac22c818f004600b600b8002804700640068001031e018c034812101a200f40158459005e00b4011854301422dfa011d07d004640d2017c06902ae00ba01ec01902420344006803d20e6460201ec0190242034423691a50a7d00b600c818f001a5c4a015c02b005a00be00c812101a2038403480b10eb61d6400692951b422fa4144402d805600b423c801902420344070806901621d643ad8181280e59b413e8277010a00ba01bc049046100be090842d083653ec600402d80d20072015c019024201a40588759005608bc226402b8032063c09080b1032a16f403481570076034407087590eb60604031800d0002001c23c840d0056531c02185c902760944449804929f60d2c1ca805c8057) (ReplayFast.packedGroup 4 0x40498027005204aa000c003005e00c403780050a7e14e4229846508da1c0c009800101ba25d4a2388fd0029000601780050a7e004c2368465085a114c29c806f000642dc0038001002a00d43784001805e001429f842d0a7242dc0038013004e051c001838b000232f2003c007005e001429f8031000602541c59248800f004c0178027000a14fc2168539028e000ca41838d2f0e070c000800b055e4922002c0070a66000c018842d001a39cc384802730f2106c00280212b9601cc0bb8693070d0016006802f004e001cc3c8017000600c403785331e4211b42168013221600e400280f7001100360018031000e14cc20d842d071a04f4a2b83a6800f009c0a3806f005e000c29b800729060e3409f801328ae000485b800b0336444411680f32809002e85b86f10005001e01785370a52488400387070e0600c400b8027028e000c00988ef075a074402c8479001603a41dc8a4f048e62a41a9400b805e074423c8537004a005c013814700de000c0d8807f02f65ca41238011036620dc0024007805e14dc2938137004e051c2308459089a0f7400d80eb033206c400c40038006009c0098121012604ac00b8147005a34d402f987915d615ec29f87030e0e009474992ff016e03a41a99477006d000e009806f0126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41964 : (runProg 6 (evenMask 217) (s41964,get4 s41964 0) p41964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h56 h64 h76 h80 h84 h90 h100 h106 h107 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3534,Z7607,(R u1 Z3 1)⟩,⟨Z811,Z4676,Z811,Z811⟩,⟨(R u65 Z1698 65),(R Z5576 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z6969,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z194,Z3758,Z7778,Z194⟩,⟨(R u117 Z1064 117),(R (R Z4882 u76 76) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u100 Z1870 100),Z6081,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u100 Z2706 100),Z7153,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4014 u76 76) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,(R (R Z5206 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2030,Z6766,Z2030,Z2030⟩,⟨(R u121 Z2957 121),(R Z7293 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z626,(R (R (R Z4311 u26 26) u90 90) u127 127),Z626,Z626⟩,⟨(R Z1496 u125 125),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2339,Z6874,Z2339,Z2339⟩,⟨Z3339,(R Z7482 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3617,(R Z7646 u28 28),(R u65 Z21 65)⟩,⟨Z864,(R Z4777 u76 76),Z864,Z864⟩,⟨Z1744,Z5636,Z1744,Z1744⟩,⟨(R Z2607 u122 122),(R Z6998 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z271,Z3823,Z7846,Z271⟩,⟨Z1106,(R (R Z4937 u26 26) u90 90),Z1106,Z1106⟩,⟨Z1925,Z6515,Z1925,Z1925⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7191 u80 80),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z410,Z4064,Z410,Z410⟩,⟨Z1341,Z5262,Z1341,Z1341⟩,⟨(R u57 Z2099 57),Z6793,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3033 57),(R Z7353 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z653,(R Z4387 u107 107),Z653,Z653⟩,⟨Z1566,(R (R (R Z5417 u26 26) u90 90) u127 127),Z1566,Z1566⟩,⟨Z2412,(R Z6891 u28 28),Z2412,Z2412⟩,⟨Z3386,Z7506,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,Z7717,(R u1 Z37 1)⟩,⟨Z954,(R (R Z4804 u76 76) u107 107),Z954,Z954⟩,⟨(R Z1789 u36 36),Z5745,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2645,Z7028,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z305 7),Z3860,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z4966,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1954,Z6718,Z1954,Z1954⟩,⟨(R u56 Z2834 56),Z7223,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4231,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1384,(R (R Z5321 u26 26) u90 90),Z1384,Z1384⟩,⟨Z2191,Z6812,Z2191,Z2191⟩,⟨Z3117,(R Z7404 u80 80),Z3117,Z3117⟩⟩,⟨⟨(R Z703 u110 110),Z4452,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1603 u127 127),Z5458,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2454,Z6914,Z2454,Z2454⟩,⟨Z3443,(R Z7529 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R Z7745 u28 28),(R u65 Z70 65)⟩,⟨(R u20 Z989 20),(R (R Z4837 u76 76) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u100 Z1854 100),Z5821,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2664,(R Z7071 u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z326 71),Z3882,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),Z5030,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z6746,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7254 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z547,(R (R (R Z4280 u26 26) u90 90) u107 107),Z547,Z547⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5345 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6839 u28 28),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3231,(R Z7442 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z748 71),(R Z4602 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1650,(R Z5512 u107 107),Z1650,Z1650⟩,⟨Z2488,(R Z6940 u80 80),Z2488,Z2488⟩,⟨Z3500,Z7581,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3589,Z7618,(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R Z4708 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),Z5600,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z6975,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3762,Z7791,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R (R Z4888 u76 76) u127 127),Z1077,Z1077⟩,⟨(R Z1895 u53 53),Z6213,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2749 117),Z7165,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4030 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5221 u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2052 u36 36),Z6774,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7302 u80 80),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z632,Z4328,Z632,Z632⟩,⟨(R u126 Z1530 126),(R (R Z5392 u26 26) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6879,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3353,(R Z7486 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3632,(R Z7688 u28 28),(R u65 Z25 65)⟩,⟨Z909,(R (R (R Z4786 u26 26) u76 76) u90 90),Z909,Z909⟩,⟨(R u100 Z1751 100),(R Z5652 u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2613,Z7006,Z2613,Z2613⟩⟩,⟨⟨Z289,Z3827,Z7852,Z289⟩,⟨Z1115,(R (R (R Z4943 u26 26) u90 90) u107 107),Z1115,Z1115⟩,⟨Z1935,Z6633,Z1935,Z1935⟩,⟨(R u62 Z2790 62),(R Z7200 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4079,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,Z5285,Z1368,Z1368⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6797,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3059 121),Z7369,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z663,Z4400,Z663,Z663⟩,⟨Z1578,Z5426,Z1578,Z1578⟩,⟨Z2418,Z6895,Z2418,Z2418⟩,⟨Z3412,Z7513,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,Z7727,(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R Z4813 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1794 100),(R (R Z5795 u107 107) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2649,(R Z7038 u80 80),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z309 7),Z3864,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R Z4982 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1963,Z6725,Z1963,Z1963⟩,⟨(R u117 Z2864 117),Z7235,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z503,(R (R Z4254 u26 26) u90 90),Z503,Z503⟩,⟨Z1388,(R (R Z5327 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2204,Z6816,Z2204,Z2204⟩,⟨(R Z3121 u122 122),(R Z7408 u80 80),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z710 7),Z4524,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R Z5479 u107 107),Z1614,Z1614⟩,⟨Z2459,Z6920,Z2459,Z2459⟩,⟨Z3449,Z7551,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R Z7752 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4854 u76 76),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u100 Z1858 100),(R Z5831 u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2668,(R Z7080 u80 80),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z330 71),Z3886,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z5037,Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z6751,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2937 57),Z7262,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z553,(R (R Z4286 u26 26) u90 90),Z553,Z553⟩,⟨(R Z1469 u30 30),(R (R (R Z5351 u26 26) u90 90) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u100 Z2285 100),(R Z6844 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3235 u64 64),(R (R Z7447 u28 28) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z762,Z4623,Z762,Z762⟩,⟨(R Z1656 u80 80),Z5516,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6949 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3509,(R Z7588 u28 28),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3606,Z7627,(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R Z4742 u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5617 u107 107),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2582,Z6980,Z2582,Z2582⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3778,Z7816,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z4897 u76 76) u127 127),Z1088,Z1088⟩,⟨Z1902,(R Z6333 u80 80),Z1902,Z1902⟩,⟨(R u117 Z2761 117),Z7177,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4047 u76 76) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1253 57),(R Z5238 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u100 Z2067 100),(R Z6780 u80 80),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3019 57),(R Z7322 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z641,Z4342,Z641,Z641⟩,⟨(R u126 Z1542 126),(R (R Z5398 u26 26) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2358 62),Z6883,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3373,Z7494,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R Z7692 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4792 u26 26) u76 76) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u106 Z1755 106),Z5725,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2629,Z7017,Z2629,Z2629⟩⟩,⟨⟨Z293,Z3831,Z293,Z293⟩,⟨Z1123,(R (R Z4947 u26 26) u90 90),Z1123,Z1123⟩,⟨Z1940,Z6677,Z1940,Z1940⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7204,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4095,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,Z5301,Z1373,Z1373⟩,⟨(R u106 Z2166 106),Z6803,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7389,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z677 u30 30),Z4425,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1582,Z5435,Z1582,Z1582⟩,⟨Z2429,Z6899,Z2429,Z2429⟩,⟨Z3420,Z7518,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,Z7731,(R u65 Z62 65)⟩,⟨(R u20 Z973 20),(R (R Z4825 u76 76) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u100 Z1846 100),(R (R Z5801 u107 107) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2656,Z7049,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),Z3874,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),Z4989,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1975 u110 110),(R Z6733 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u56 Z2882 56),Z7244,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z518,(R (R Z4260 u26 26) u90 90),Z518,Z518⟩,⟨Z1392,(R (R Z5333 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2215,Z6823,Z2215,Z2215⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7418 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4536,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5489,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2469,Z6926,Z2469,Z2469⟩,⟨Z3456,Z7560,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3739,(R Z7759 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z4870 u76 76) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u100 Z1862 100),(R Z5842 u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u20 Z2675 20),Z7093,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z334,(R Z3975 u76 76),Z334,Z334⟩,⟨(R u56 Z1191 56),(R (R Z5194 u26 26) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2013 71),Z6755,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2942 57),Z7277,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z561,(R (R Z4294 u26 26) u90 90),Z561,Z561⟩,⟨Z1473,(R (R Z5367 u26 26) u90 90),Z1473,Z1473⟩,⟨Z2316,Z6849,Z2316,Z2316⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7451 u28 28) u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z773,(R Z4647 u127 127),Z773,Z773⟩,⟨(R u1 Z1663 1),Z5536,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6959,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,(R Z7592 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,Z7632,(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R (R Z4750 u76 76) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1739 100),Z5626,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2598,Z6988,Z2598,Z2598⟩⟩,⟨⟨Z267,Z3786,Z7829,Z267⟩,⟨(R Z1101 u30 30),Z4929,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1911 117),(R Z6411 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7184,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4057 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5242,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2080 u120 120),(R Z6789 u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3029 57),Z7340,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z649,Z4352,Z649,Z649⟩,⟨Z1555,(R (R Z5406 u26 26) u90 90),Z1555,Z1555⟩,⟨Z2401,Z6887,Z2401,Z2401⟩,⟨Z3380,Z7499,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R Z7696 u28 28),(R u65 Z33 65)⟩,⟨(R u20 Z921 20),(R (R (R (R Z4798 u26 26) u76 76) u90 90) u127 127),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨Z2640,Z7023,Z2640,Z2640⟩⟩,⟨⟨Z297,Z3837,Z297,Z297⟩,⟨Z1127,Z4953,Z1127,Z1127⟩,⟨Z1949,Z6713,Z1949,Z1949⟩,⟨Z2825,Z7213,Z2825,Z2825⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4191 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1377,(R (R Z5316 u26 26) u90 90),Z1377,Z1377⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6807,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3106,(R Z7399 u80 80),Z3106,Z3106⟩⟩,⟨⟨Z695,Z4437,Z695,Z695⟩,⟨Z1591,Z5441,Z1591,Z1591⟩,⟨(R (R Z2450 u107 107) u127 127),Z6906,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3427,(R Z7524 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R Z7738 u28 28),(R u65 Z66 65)⟩,⟨(R u20 Z980 20),(R Z4831 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u100 Z1850 100),(R (R Z5810 u107 107) u127 127),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2660,(R Z7058 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z321 71),Z3878,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z5006,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),(R Z6738 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2890 56),(R Z7249 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4271 u26 26) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5339 u26 26) u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2252,Z6832,Z2252,Z2252⟩,⟨(R u126 Z3201 126),(R (R Z7424 u28 28) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4592 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,Z5501,Z1637,Z1637⟩,⟨(R Z2478 u64 64),(R Z6932 u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3471,(R Z7568 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3753,(R Z7765 u28 28),(R u20 Z155 20)⟩,⟨Z1054,(R Z4876 u76 76),Z1054,Z1054⟩,⟨(R u100 Z1866 100),(R Z5862 u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7128 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z3987 u26 26) u76 76) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z1199 20),(R (R Z5200 u26 26) u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2021 71),Z6761,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),Z7288,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z620,(R (R Z4307 u26 26) u90 90),Z620,Z620⟩,⟨Z1485,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1485,Z1485⟩,⟨Z2321,Z6866,Z2321,Z2321⟩,⟨Z3326,(R Z7474 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z780,Z4656,Z780,Z780⟩,⟨(R u65 Z1689 65),(R (R Z5558 u107 107) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6965,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3527,(R Z7596 u28 28),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,Z7608,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z4688,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5580 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6970,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3759,Z7779,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),(R Z4883 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z6089,Z1871,Z1871⟩,⟨(R (R Z2714 u84 84) u120 120),Z7158,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4018 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5207 u26 26) u90 90) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2038 56),(R Z6769 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2961 121),(R Z7294 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z628,(R (R (R Z4312 u26 26) u90 90) u127 127),Z628,Z628⟩,⟨(R Z1497 u125 125),(R (R (R (R Z5389 u26 26) u90 90) u107 107) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6875,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3341,(R Z7483 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3618,(R Z7647 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z868 20),(R Z4782 u76 76),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u106 Z1746 106),(R Z5637 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2608 u122 122),(R Z6999 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z284,Z3824,Z7847,Z284⟩,⟨Z1108,(R (R Z4938 u26 26) u90 90),Z1108,Z1108⟩,⟨Z1927,Z6521,Z1927,Z1927⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z7192 u28 28) u80 80),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4067,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z5266,Z1358,Z1358⟩,⟨(R u57 Z2100 57),Z6794,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3034 57),(R Z7357 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z654,Z4391,Z654,Z654⟩,⟨Z1569,(R Z5422 u107 107),Z1569,Z1569⟩,⟨Z2413,Z6892,Z2413,Z2413⟩,⟨Z3388,Z7507,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,Z7723,(R u1 Z38 1)⟩,⟨Z958,(R Z4805 u76 76),Z958,Z958⟩,⟨(R Z1790 u36 36),(R Z5790 u107 107),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2646,Z7035,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z306 7),Z3861,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z4971,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1956,Z6719,Z1956,Z1956⟩,⟨Z2842,Z7224,Z2842,Z2842⟩⟩,⟨⟨Z493,Z4232,Z493,Z493⟩,⟨Z1385,(R (R Z5322 u26 26) u90 90),Z1385,Z1385⟩,⟨Z2194,Z6813,Z2194,Z2194⟩,⟨(R Z3118 u122 122),(R Z7405 u80 80),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4467 u127 127),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1604 u127 127),Z5462,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2455,Z6916,Z2455,Z2455⟩,⟨Z3445,(R Z7530 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3727,(R Z7748 u28 28),(R u65 Z71 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4850 u76 76) u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u100 Z1855 100),Z5823,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2665,(R (R Z7072 u28 28) u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),Z3883,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),Z5031,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),Z6748,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7256 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4283 u26 26) u90 90),Z548,Z548⟩,⟨Z1447,(R (R Z5346 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u106 (R u100 Z2279 100) 106),(R Z6840 u28 28),(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨(R Z3232 u64 64),(R (R Z7444 u28 28) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4604 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1653 u80 80),Z5513,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2497,Z6946,Z2497,Z2497⟩,⟨Z3501,Z7583,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7623,(R u1 Z9 1)⟩,⟨(R u1 Z828 1),(R Z4734 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1706,Z5601,Z1706,Z1706⟩,⟨Z2570,Z6976,Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3763,Z7792,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z4889 u76 76),Z1079,Z1079⟩,⟨(R Z1897 u53 53),(R Z6255 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2755 117),Z7170,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4032 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5222,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u100 Z2057 100),Z6775,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7309,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z635,(R Z4334 u107 107),Z635,Z635⟩,⟨(R u126 Z1535 126),(R (R Z5395 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2347 u125 125),Z6880,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3355,(R Z7487 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,(R Z7689 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4788 u26 26) u76 76) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5718 u107 107),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2619,Z7010,Z2619,Z2619⟩⟩,⟨⟨Z290,Z3828,Z290,Z290⟩,⟨Z1118,(R (R Z4944 u26 26) u90 90),Z1118,Z1118⟩,⟨Z1936,Z6641,Z1936,Z1936⟩,⟨(R u62 Z2792 62),(R Z7201 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4087 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,Z5286,Z1369,Z1369⟩,⟨(R u121 Z2126 121),Z6799,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7378,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z667,Z4404,Z667,Z667⟩,⟨Z1579,Z5429,Z1579,Z1579⟩,⟨Z2423,Z6896,Z2423,Z2423⟩,⟨Z3413,Z7515,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,Z7728,(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R (R Z4817 u76 76) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1797 100),(R Z5796 u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2651,Z7042,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),Z3866,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),Z4983,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1966,Z6729,Z1966,Z1966⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7238 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z506,(R (R Z4255 u26 26) u90 90),Z506,Z506⟩,⟨Z1389,(R (R Z5329 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2207,Z6817,Z2207,Z2207⟩,⟨(R Z3123 u122 122),(R Z7409 u80 80),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z713 7),Z4527,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5480 u107 107) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z6922 u28 28),Z2461,Z2461⟩,⟨Z3451,Z7557,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3735,(R Z7753 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z4857 u76 76),Z1023,Z1023⟩,⟨(R u100 Z1859 100),(R Z5837 u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u20 Z2670 20),Z7082,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z331 71),Z3898,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1184,Z5040,Z1184,Z1184⟩,⟨(R u71 Z2007 71),Z6752,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2938 57),Z7273,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z555,(R (R Z4288 u26 26) u90 90),Z555,Z555⟩,⟨(R Z1470 u30 30),(R (R (R Z5364 u26 26) u90 90) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,(R Z6845 u28 28),Z2295,Z2295⟩,⟨(R u126 Z3302 126),(R (R Z7448 u28 28) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z765,Z4624,Z765,Z765⟩,⟨(R Z1657 u80 80),Z5519,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6953,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3512,(R Z7589 u28 28),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3608,Z7628,(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z4745 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1735 u36 36),(R Z5618 u107 107),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2584,Z6981,Z2584,Z2584⟩⟩,⟨⟨Z247,Z3780,Z7818,Z247⟩,⟨(R Z1098 u30 30),(R (R Z4903 u76 76) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1903 117),(R Z6337 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2764 117),(R Z7178 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4048 u76 76) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1254 57),Z5239,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u100 Z2069 100),(R Z6782 u80 80),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z3020 57),(R Z7333 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z644,Z4343,Z644,Z644⟩,⟨(R u126 Z1546 126),(R (R Z5401 u26 26) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2362 62),Z6884,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3375,Z7496,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R Z7693 u28 28),(R u65 Z30 65)⟩,⟨(R Z915 u90 90),(R (R (R Z4793 u26 26) u76 76) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u106 Z1756 106),Z5726,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2632,Z7019,Z2632,Z2632⟩⟩,⟨⟨Z294,Z3832,Z294,Z294⟩,⟨Z1124,(R (R Z4950 u26 26) u90 90),Z1124,Z1124⟩,⟨Z1942,Z6685,Z1942,Z1942⟩,⟨(R u126 Z2815 126),(R Z7205 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4099,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,(R Z5302 u127 127),Z1374,Z1374⟩,⟨(R u106 Z2171 106),Z6804,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7390,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z683,Z4427,Z683,Z683⟩,⟨Z1584,Z5436,Z1584,Z1584⟩,⟨Z2431,Z6900,Z2431,Z2431⟩,⟨Z3422,Z7519,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R Z7734 u28 28),(R u65 Z63 65)⟩,⟨(R u20 Z974 20),(R Z4827 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u100 Z1847 100),(R Z5805 u107 107),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2657,Z7051,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z318 71),Z3875,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z4990 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1976 u110 110),Z6734,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u56 Z2884 56),Z7245,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z519,(R (R Z4262 u26 26) u90 90),Z519,Z519⟩,⟨Z1393,(R (R Z5334 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2242,Z6825,Z2242,Z2242⟩,⟨(R u62 Z3181 62),(R Z7419 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4548,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5492,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2472,Z6929,Z2472,Z2472⟩,⟨Z3458,Z7561,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3741,(R Z7760 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z4871 u76 76) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u100 Z1863 100),(R Z5846 u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u56 Z2677 56),Z7096,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z3983 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u20 Z1193 20),(R (R Z5195 u26 26) u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2016 71),Z6757,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2944 57),Z7278,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z564,(R (R Z4295 u26 26) u90 90),Z564,Z564⟩,⟨Z1479,(R (R Z5368 u26 26) u90 90),Z1479,Z1479⟩,⟨Z2318,Z6863,Z2318,Z2318⟩,⟨Z3318,(R (R Z7452 u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z774,(R Z4648 u127 127),Z774,Z774⟩,⟨(R u1 Z1666 1),(R Z5551 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),Z6960,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3521,(R Z7593 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,Z7639,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 (R u100 Z1740 100) 106),Z5627,(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨Z2599,Z6990,Z2599,Z2599⟩⟩,⟨⟨Z268,Z3787,Z7830,Z268⟩,⟨(R Z1102 u30 30),Z4930,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 Z1914 117),(R Z6455 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7186,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4059 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5245,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R Z6790 u80 80),Z2083,Z2083⟩,⟨(R u57 Z3030 57),(R Z7343 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z650,Z4364,Z650,Z650⟩,⟨Z1557,(R (R (R Z5407 u26 26) u90 90) u127 127),Z1557,Z1557⟩,⟨Z2402,Z6888,Z2402,Z2402⟩,⟨Z3382,Z7500,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z7699,(R u65 Z34 65)⟩,⟨(R u20 Z924 20),(R Z4799 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1779,Z5738,Z1779,Z1779⟩,⟨Z2642,Z7024,Z2642,Z2642⟩⟩,⟨⟨Z298,Z3854,Z298,Z298⟩,⟨Z1128,Z4960,Z1128,Z1128⟩,⟨Z1950,Z6715,Z1950,Z1950⟩,⟨(R u56 Z2830 56),Z7216,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4192 u26 26) u90 90),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1378,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1378,Z1378⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6808 u28 28),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3114,(R Z7400 u80 80),Z3114,Z3114⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4439,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1600,(R Z5442 u127 127),Z1600,Z1600⟩,⟨(R Z2451 u127 127),Z6908,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3428,(R Z7526 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R Z7739 u28 28),(R u65 Z67 65)⟩,⟨(R u20 Z982 20),(R Z4832 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u100 Z1851 100),(R (R Z5816 u107 107) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2661,Z7064,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z322 71),Z3879,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z5010,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),Z6741,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2897 56),(R Z7250 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4272 u26 26) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5341 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2261,Z6834,Z2261,Z2261⟩,⟨(R u126 Z3203 126),(R (R Z7434 u28 28) u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4594 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1639,(R Z5502 u127 127),Z1639,Z1639⟩,⟨(R Z2480 u64 64),(R Z6933 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3472,Z7572,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3754,(R Z7766 u28 28),(R u20 Z158 20)⟩,⟨(R u117 Z1056 117),(R Z4877 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 Z1867 100),(R Z5868 u127 127),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2694,(R Z7132 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5201 u26 26) u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u71 Z2022 71),Z6762,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2948 57),Z7289,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z621,(R (R Z4308 u26 26) u90 90),Z621,Z621⟩,⟨Z1487,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1487,Z1487⟩,⟨Z2332,Z6867,Z2332,Z2332⟩,⟨Z3328,(R Z7479 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z782,Z4665,Z782,Z782⟩,⟨(R u65 Z1692 65),(R Z5565 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6966,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3528,Z7598,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7614,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z4692 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),(R Z5586 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6972 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3760,Z7780,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R Z4884 u76 76),Z1070,Z1070⟩,⟨Z1893,Z6149,Z1893,Z1893⟩,⟨(R u117 Z2746 117),Z7163,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4025 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5208,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u56 Z2044 56),Z6770,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2962 121),(R Z7295 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z629,Z4316,Z629,Z629⟩,⟨(R Z1498 u125 125),(R (R Z5390 u26 26) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6876,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3351,(R Z7484 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3619,(R Z7649 u28 28),(R u65 Z23 65)⟩,⟨(R u20 Z877 20),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R Z5642 u127 127),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R Z2611 u122 122),Z7002,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z287,Z3825,Z7849,Z287⟩,⟨Z1112,(R (R Z4939 u26 26) u90 90),Z1112,Z1112⟩,⟨Z1928,(R Z6557 u28 28),Z1928,Z1928⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7198 u80 80),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4068,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R Z5267 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6795,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z3046 121),(R Z7359 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z656,Z4392,Z656,Z656⟩,⟨Z1574,Z5424,Z1574,Z1574⟩,⟨Z2414,Z6893,Z2414,Z2414⟩,⟨Z3390,Z7508,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,Z7724,(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R Z4806 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1791,(R Z5791 u107 107),Z1791,Z1791⟩,⟨Z2647,Z7036,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z307 7),Z3862,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1139 7),Z4973,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,Z6720,Z1957,Z1957⟩,⟨(R Z2851 u53 53),Z7227,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z497,Z4236,Z497,Z497⟩,⟨Z1386,(R (R Z5325 u26 26) u90 90),Z1386,Z1386⟩,⟨Z2196,Z6814,Z2196,Z2196⟩,⟨(R Z3119 u122 122),(R Z7406 u80 80),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z705,(R Z4519 u107 107),Z705,Z705⟩,⟨(R Z1605 u127 127),(R Z5474 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2456,Z6918,Z2456,Z2456⟩,⟨Z3446,Z7547,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z87,Z3729,(R Z7750 u28 28),Z87⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4852 u76 76),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u100 Z1856 100),Z5826,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2666,(R Z7077 u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z328 71),Z3884,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),Z5034,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),(R Z6749 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2933 57),Z7258,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z550,(R (R Z4284 u26 26) u90 90),Z550,Z550⟩,⟨Z1459,(R (R Z5347 u26 26) u90 90),Z1459,Z1459⟩,⟨(R u106 Z2280 106),(R Z6841 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3233 u64 64),(R (R Z7445 u28 28) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4619 u107 107) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1654,Z5514,Z1654,Z1654⟩,⟨(R Z2501 u110 110),Z6947,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3503,Z7584,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3595,Z7624,(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5602,Z1712,Z1712⟩,⟨Z2576,Z6978,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3775,Z7796,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z4892 u76 76),Z1082,Z1082⟩,⟨Z1899,Z6273,Z1899,Z1899⟩,⟨(R u117 Z2757 117),Z7171,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4042 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z5234 u127 127),Z1235,Z1235⟩,⟨Z2058,Z6776,Z2058,Z2058⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7310 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z637,Z4337,Z637,Z637⟩,⟨(R u126 Z1536 126),(R (R (R Z5396 u26 26) u90 90) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2351 62),Z6881,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3359,Z7490,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R Z7690 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z5719 u107 107),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2620,Z7013,Z2620,Z2620⟩⟩,⟨⟨Z291,Z3829,Z291,Z291⟩,⟨Z1119,(R (R Z4945 u26 26) u90 90),Z1119,Z1119⟩,⟨Z1937,Z6653,Z1937,Z1937⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7202,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4088 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,Z5292,Z1370,Z1370⟩,⟨(R u121 Z2128 121),Z6801,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7380,Z3071,Z3071⟩⟩,⟨⟨(R Z675 u30 30),Z4416,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1580,Z5432,Z1580,Z1580⟩,⟨Z2425,Z6897,Z2425,Z2425⟩,⟨Z3415,Z7516,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,Z7729,(R u1 Z44 1)⟩,⟨Z969,(R Z4819 u76 76),Z969,Z969⟩,⟨(R Z1817 u107 107),(R Z5797 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2652,(R Z7043 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z315 7),Z3868,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),Z4985,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1971 u110 110),Z6731,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u56 Z2879 56),Z7241,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z514,(R (R Z4256 u26 26) u90 90),Z514,Z514⟩,⟨Z1390,(R (R (R Z5331 u26 26) u90 90) u107 107),Z1390,Z1390⟩,⟨Z2210,Z6818,Z2210,Z2210⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7412 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4528,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5482,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z6923,Z2463,Z2463⟩,⟨Z3452,Z7558,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3737,(R Z7756 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,(R (R Z4868 u76 76) u107 107),Z1025,Z1025⟩,⟨(R u100 Z1860 100),Z5838,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u56 Z2671 56),Z7084,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z3973 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1187 20),(R Z5041 u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u71 Z2010 71),Z6753,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),Z7275,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z557,(R (R Z4291 u26 26) u90 90),Z557,Z557⟩,⟨(R Z1471 u30 30),(R (R Z5365 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2299,(R Z6846 u28 28),Z2299,Z2299⟩,⟨(R u126 Z3303 126),(R (R Z7449 u28 28) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z770,Z4641,Z770,Z770⟩,⟨(R Z1658 u80 80),(R Z5520 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6955,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3515,(R Z7590 u28 28),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,Z7630,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z4746 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5624 u107 107) u127 127),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2586,(R Z6982 u28 28),Z2586,Z2586⟩⟩,⟨⟨Z263,Z3783,Z7824,Z263⟩,⟨Z1099,(R (R Z4921 u26 26) u90 90),Z1099,Z1099⟩,⟨(R u117 Z1905 117),Z6359,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7179,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z387,Z4054,Z387,Z387⟩,⟨(R u121 Z1274 121),Z5240,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2071,(R (R Z6783 u28 28) u80 80),Z2071,Z2071⟩,⟨(R u57 Z3021 57),Z7334,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z646,Z4348,Z646,Z646⟩,⟨Z1553,(R (R (R Z5402 u26 26) u90 90) u127 127),Z1553,Z1553⟩,⟨(R u62 Z2364 62),Z6885,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3376,Z7497,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R Z7694 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4794 u26 26) u76 76) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1757,(R Z5731 u127 127),Z1757,Z1757⟩,⟨Z2634,Z7020,Z2634,Z2634⟩⟩,⟨⟨Z295,Z3833,Z295,Z295⟩,⟨Z1125,(R (R (R Z4951 u26 26) u90 90) u127 127),Z1125,Z1125⟩,⟨Z1945,Z6695,Z1945,Z1945⟩,⟨(R u126 Z2816 126),Z7210,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z436,Z4116,Z436,Z436⟩,⟨Z1375,(R (R Z5313 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u106 Z2177 106),Z6805,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7391,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z684,(R Z4434 u107 107),Z684,Z684⟩,⟨Z1585,Z5437,Z1585,Z1585⟩,⟨(R (R Z2448 u107 107) u127 127),Z6903,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3424,Z7520,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3692,(R Z7736 u28 28),(R u65 Z64 65)⟩,⟨(R u20 Z976 20),(R (R Z4829 u76 76) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u100 Z1848 100),(R (R Z5806 u107 107) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2658,Z7054,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),Z3876,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),Z5004,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,Z6735,Z1977,Z1977⟩,⟨(R u56 Z2885 56),Z7247,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z531,(R (R Z4263 u26 26) u90 90),Z531,Z531⟩,⟨Z1427,(R (R Z5335 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2248,(R Z6829 u28 28),Z2248,Z2248⟩,⟨(R u62 Z3191 62),(R Z7420 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4551 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1633,(R Z5493 u127 127),Z1633,Z1633⟩,⟨(R Z2475 u64 64),Z6930,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3469,Z7564,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3750,(R Z7763 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R (R Z4874 u76 76) u107 107),Z1051,Z1051⟩,⟨(R u100 Z1864 100),(R Z5852 u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7097 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z3985 u26 26) u76 76) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5197 u26 26) u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u71 Z2018 71),Z6759,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z7284,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z599,(R (R Z4296 u26 26) u90 90),Z599,Z599⟩,⟨Z1481,(R (R Z5371 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2319,Z6864,Z2319,Z2319⟩,⟨Z3319,(R Z7471 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z777,Z4651,Z777,Z777⟩,⟨(R u1 Z1672 1),(R Z5552 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2516 57),(R Z6961 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3522,(R Z7594 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z7643 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z4771 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1741 100),Z5632,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2602,(R Z6992 u28 28),Z2602,Z2602⟩⟩,⟨⟨Z269,Z3789,Z7831,Z269⟩,⟨Z1103,Z4935,Z1103,Z1103⟩,⟨Z1919,(R Z6495 u28 28),Z1919,Z1919⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7188 u80 80),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4060 u26 26) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),(R Z5246 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R Z6791 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),Z7344,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z651,(R Z4366 u127 127),Z651,Z651⟩,⟨Z1560,(R (R Z5410 u26 26) u90 90),Z1560,Z1560⟩,⟨Z2404,Z6889,Z2404,Z2404⟩,⟨Z3384,Z7501,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7702,Z35⟩,⟨(R u20 Z926 20),(R Z4800 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1787 u36 36),Z5741,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2643,Z7025,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z302 7),Z3858,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1129,Z4964,Z1129,Z1129⟩,⟨Z1951,(R Z6716 u80 80),Z1951,Z1951⟩,⟨(R u56 Z2832 56),(R Z7217 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u106 Z473 106),Z4200,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1379,(R (R Z5319 u26 26) u90 90),Z1379,Z1379⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6809,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3115,(R (R Z7401 u28 28) u80 80),Z3115,Z3115⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4443,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1601 u127 127),(R Z5455 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6911,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3430,(R Z7527 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R Z7740 u28 28),(R u65 Z68 65)⟩,⟨(R u20 Z983 20),(R Z4833 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u100 Z1852 100),Z5817,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2662,(R Z7068 u80 80),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z324 71),Z3880,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z5027 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z6743,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7252 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4278 u26 26) u90 90) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5343 u26 26) u90 90) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6835,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u126 Z3208 126),(R Z7440 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4595 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1641,(R Z5508 u127 127),Z1641,Z1641⟩,⟨Z2485,(R Z6934 u80 80),Z2485,Z2485⟩,⟨Z3473,Z7573,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3756,(R Z7767 u28 28),(R Z163 u36 36)⟩,⟨(R u117 Z1058 117),(R Z4878 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 Z1868 100),Z6017,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 Z2695 100),(R Z7133 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z340 7),(R Z3990 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z5202 u26 26) u90 90),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u71 Z2023 71),Z6763,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z7290,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z623,(R (R (R Z4309 u26 26) u90 90) u127 127),Z623,Z623⟩,⟨Z1490,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1490,Z1490⟩,⟨Z2334,Z6869,Z2334,Z2334⟩,⟨Z3333,(R Z7480 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z783,(R Z4671 u127 127),Z783,Z783⟩,⟨(R u65 Z1694 65),Z5566,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6967,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,Z7603,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,Z7615,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z4704,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R Z5599 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6973,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3761,Z7781,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z4887 u76 76),Z1076,Z1076⟩,⟨(R Z1894 u53 53),(R Z6195 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2748 117),Z7164,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4026 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5209,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u56 Z2046 56),Z6772,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2963 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z631,Z4318,Z631,Z631⟩,⟨(R Z1499 u125 125),(R (R Z5391 u26 26) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6878,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3352,(R Z7485 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3620,(R Z7650 u28 28),(R u65 Z24 65)⟩,⟨Z897,(R (R (R Z4785 u26 26) u76 76) u90 90),Z897,Z897⟩,⟨(R u100 Z1750 100),(R Z5646 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2612 u122 122),Z7003,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z288,Z3826,Z7851,Z288⟩,⟨Z1114,(R (R Z4941 u26 26) u90 90),Z1114,Z1114⟩,⟨Z1931,Z6581,Z1931,Z1931⟩,⟨(R u62 Z2789 62),(R Z7199 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4071,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R Z5277 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6796 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3048 121),Z7365,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z657,Z4399,Z657,Z657⟩,⟨Z1577,Z5425,Z1577,Z1577⟩,⟨Z2415,Z6894,Z2415,Z2415⟩,⟨Z3405,(R Z7512 u28 28),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,Z7725,(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R Z4812 u76 76) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1792 100),(R Z5794 u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2648,Z7037,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z308 7),Z3863,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R Z4978 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1960,(R Z6721 u28 28),Z1960,Z1960⟩,⟨(R u117 Z2863 117),Z7234,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z500,Z4248,Z500,Z500⟩,⟨Z1387,(R (R (R Z5326 u26 26) u90 90) u127 127),Z1387,Z1387⟩,⟨Z2198,Z6815,Z2198,Z2198⟩,⟨(R Z3120 u122 122),(R Z7407 u80 80),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z707 7),Z4523,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R Z5475 u107 107),Z1606,Z1606⟩,⟨Z2458,Z6919,Z2458,Z2458⟩,⟨Z3447,Z7548,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3732,(R Z7751 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z4853 u76 76),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u100 Z1857 100),(R Z5827 u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u56 Z2667 56),(R Z7078 u80 80),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u71 Z329 71),Z3885,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1177,Z5036,Z1177,Z1177⟩,⟨(R u7 Z1996 7),Z6750,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2936 57),Z7261,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z551,(R (R Z4285 u26 26) u90 90),Z551,Z551⟩,⟨Z1461,(R (R Z5350 u26 26) u90 90),Z1461,Z1461⟩,⟨(R u106 (R u100 Z2282 100) 106),(R Z6843 u28 28),(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨(R Z3234 u64 64),(R (R Z7446 u28 28) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4620 u107 107) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1655 u80 80),Z5515,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6948,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3505,Z7586,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,Z7625,(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z4740 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5607 u127 127),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2581,Z6979,Z2581,Z2581⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3776,Z7798,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1086,(R Z4896 u76 76),Z1086,Z1086⟩,⟨(R u117 Z1900 117),(R Z6329 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2758 117),Z7175,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4046 u76 76) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),Z5236,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2061 100),(R Z6779 u80 80),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3018,Z7315,Z3018,Z3018⟩⟩,⟨⟨Z638,Z4340,Z638,Z638⟩,⟨(R u126 Z1541 126),(R (R Z5397 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2356 62),Z6882,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3372,(R Z7491 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R Z7691 u28 28),(R u65 Z28 65)⟩,⟨(R Z913 u84 84),(R (R (R Z4791 u26 26) u76 76) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1754 100),(R (R Z5724 u107 107) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2623,Z7016,Z2623,Z2623⟩⟩,⟨⟨Z292,Z3830,Z292,Z292⟩,⟨Z1121,(R (R Z4946 u26 26) u90 90),Z1121,Z1121⟩,⟨Z1939,Z6661,Z1939,Z1939⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7203,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4091,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z5296,Z1372,Z1372⟩,⟨(R u106 Z2164 106),Z6802,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3092 u64 64),Z7383,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4419 u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1581,(R Z5434 u107 107),Z1581,Z1581⟩,⟨Z2426,Z6898,Z2426,Z2426⟩,⟨Z3417,Z7517,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,Z7730,(R u1 Z45 1)⟩,⟨(R u20 Z971 20),(R Z4821 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u100 Z1845 100),(R Z5800 u107 107),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2655,Z7048,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),Z3873,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),Z4986,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1974 u110 110),Z6732,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u56 Z2881 56),Z7243,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z515,(R (R Z4259 u26 26) u90 90),Z515,Z515⟩,⟨Z1391,(R (R Z5332 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2212,Z6822,Z2212,Z2212⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7413 u28 28) u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4531,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5488,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2465,Z6925,Z2465,Z2465⟩,⟨Z3455,Z7559,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3738,(R Z7758 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R Z4869 u76 76) u107 107),Z1044,Z1044⟩,⟨(R u100 Z1861 100),Z5841,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7085 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3974 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5193 u26 26) u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u71 Z2012 71),(R Z6754 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),Z7276,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z559,(R (R Z4292 u26 26) u90 90),Z559,Z559⟩,⟨(R Z1472 u30 30),(R (R Z5366 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2310,(R Z6847 u28 28),Z2310,Z2310⟩,⟨(R u126 Z3306 126),(R (R Z7450 u28 28) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z771,Z4644,Z771,Z771⟩,⟨Z1659,(R Z5533 u107 107),Z1659,Z1659⟩,⟨Z2507,Z6957,Z2507,Z2507⟩,⟨Z3517,(R Z7591 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,Z7631,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z4749 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1738 u36 36) u42 42),Z5625,(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨Z2590,Z6986,Z2590,Z2590⟩⟩,⟨⟨Z265,Z3784,Z7828,Z265⟩,⟨(R Z1100 u30 30),Z4924,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1909 117),(R Z6409 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7183,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4056,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z5241,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2074 100),(R Z6788 u80 80),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3022 57),Z7338,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z647,Z4350,Z647,Z647⟩,⟨Z1554,(R (R Z5403 u26 26) u90 90),Z1554,Z1554⟩,⟨(R u62 Z2368 62),(R Z6886 u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3378,Z7498,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R Z7695 u28 28),(R u65 Z32 65)⟩,⟨(R u20 Z919 20),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u106 Z1758 106),Z5732,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2635,Z7021,Z2635,Z2635⟩⟩,⟨⟨Z296,Z3835,Z296,Z296⟩,⟨Z1126,Z4952,Z1126,Z1126⟩,⟨Z1948,Z6705,Z1948,Z1948⟩,⟨(R u126 Z2818 126),Z7211,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z440,(R Z4119 u127 127),Z440,Z440⟩,⟨Z1376,(R (R Z5314 u26 26) u90 90),Z1376,Z1376⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6806,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3102,(R Z7398 u80 80),Z3102,Z3102⟩⟩,⟨⟨Z686,(R Z4435 u107 107),Z686,Z686⟩,⟨Z1590,Z5438,Z1590,Z1590⟩,⟨(R Z2449 u107 107),Z6905,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3425,(R Z7522 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R Z7737 u28 28),(R u65 Z65 65)⟩,⟨(R u20 Z977 20),(R Z4830 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u100 Z1849 100),(R Z5809 u107 107),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2659,Z7055,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),Z3877,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z5005,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),Z6737,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2888 56),(R Z7248 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4264 u26 26) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5338 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2249,Z6830,Z2249,Z2249⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7421 u80 80),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4591 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1634,(R Z5498 u127 127),Z1634,Z1634⟩,⟨(R Z2477 u64 64),Z6931,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3470,Z7566,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z141,Z3752,(R Z7764 u28 28),Z141⟩,⟨(R u117 Z1053 117),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 Z1865 100),Z5855,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u20 Z2681 20),(R Z7118 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1197 56),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2019 71),Z6760,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),Z7287,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z609,(R (R Z4306 u26 26) u90 90),Z609,Z609⟩,⟨Z1484,(R (R (R Z5372 u26 26) u90 90) u127 127),Z1484,Z1484⟩,⟨Z2320,Z6865,Z2320,Z2320⟩,⟨Z3322,(R Z7472 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z779,Z4654,Z779,Z779⟩,⟨(R u1 Z1675 1),(R Z5553 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2535 121),Z6964,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,(R Z7595 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z7645 u28 28),(R u65 Z20 65)⟩,⟨Z859,(R Z4776 u76 76),Z859,Z859⟩,⟨(R u106 Z1743 106),Z5633,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2605,(R Z6994 u28 28),Z2605,Z2605⟩⟩,⟨⟨Z270,Z3822,Z7844,Z270⟩,⟨Z1105,(R Z4936 u127 127),Z1105,Z1105⟩,⟨Z1924,Z6513,Z1924,Z1924⟩,⟨Z2772,(R Z7189 u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z404 1),Z4063,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1282 u90 90),(R Z5259 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2097 57),(R Z6792 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3032 57),Z7348,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z652,Z4379,Z652,Z652⟩,⟨Z1563,(R (R (R Z5411 u26 26) u90 90) u127 127),Z1563,Z1563⟩,⟨Z2407,Z6890,Z2407,Z2407⟩,⟨Z3385,(R Z7502 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,Z7715,(R u1 Z36 1)⟩,⟨Z943,(R Z4802 u76 76),Z943,Z943⟩,⟨(R Z1788 u36 36),(R Z5742 u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2644,Z7026,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z304 7),Z3859,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z4965 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1953,Z6717,Z1953,Z1953⟩,⟨(R u56 Z2833 56),Z7220,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u106 Z484 106),Z4227,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1381,(R (R Z5320 u26 26) u90 90),Z1381,Z1381⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6811,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3116,(R Z7403 u80 80),Z3116,Z3116⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4448,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1602 u127 127),Z5456,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6912,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3441,(R Z7528 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R Z7741 u28 28),(R u65 Z69 65)⟩,⟨(R u20 Z986 20),(R Z4836 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u100 Z1853 100),Z5818,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2663,(R Z7069 u80 80),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z325 71),Z3881,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z5029,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),Z6744,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7253 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4279 u26 26) u90 90) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5344 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6837,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7441 u80 80),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4596 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1643,Z5510,Z1643,Z1643⟩,⟨Z2486,(R (R Z6936 u28 28) u80 80),Z2486,Z2486⟩,⟨Z3475,(R Z7578 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3757,(R Z7768 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1062 117),(R Z4881 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u100 Z1869 100),Z6049,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u100 Z2700 100),(R Z7134 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4006 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,(R (R Z5203 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2024,(R Z6764 u80 80),Z2024,Z2024⟩,⟨(R u121 Z2956 121),Z7291,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z625,(R (R (R Z4310 u26 26) u90 90) u127 127),Z625,Z625⟩,⟨(R Z1495 u125 125),(R (R (R Z5385 u26 26) u90 90) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2336,Z6870,Z2336,Z2336⟩,⟨Z3335,(R Z7481 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z784,(R Z4672 u127 127),Z784,Z784⟩,⟨(R u65 Z1695 65),(R Z5571 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6968,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3531,Z7604,Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41964 ok41964)
