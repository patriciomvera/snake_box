import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s21321 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008911876090232872) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 5682272789415183171592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53332287234073) (lf 7969741125347505913888) (lf 53332287234073) (lf 53332287234073)) (lf 3440987)) (node (node (lf 79174032212100) (lf 14630469704) (lf 79174032212100) (lf 79174032212100)) (node (lf 105015642841255) (lf 7969885227341442498568) (lf 105015642841255) (lf 105015642841255)) (node (lf 61029808136231) (lf 972878685991010346) (lf 61029808136231) (lf 61029808136231)) (lf 1138712)) (node (node (lf 12013756563) (lf 100062672486454) (lf 12013756563) (lf 12013756563)) (node (lf 12953567392) (lf 101164465651724) (lf 12953567392) (lf 12953567392)) (lf 206716307161204) (lf 100064886964278)) (node (node (lf 87971467575436) (lf 1144030862041235540) (lf 87971467575436) (lf 87971467575436)) (node (lf 5436383245) (lf 5903651740395191353366) (lf 5436383245) (lf 5436383245)) (lf 3162407) (lf 5771952152))) (node (node (node (lf 1138823) (lf 15033172012) (lf 1138823) (lf 1138823)) (node (lf 102266058326154) (lf 693629114774667272) (lf 102266058326154) (lf 102266058326154)) (node (lf 14698569931) (lf 7305658340891777351716) (lf 14698569931) (lf 14698569931)) (lf 3457383)) (node (node (lf 86321394720901) (lf 15033172054) (lf 86321394720901) (lf 86321394720901)) (node (lf 16644513974) (lf 7231790286609372577804) (lf 16644513974) (lf 16644513974)) (node (lf 61030076604459) (lf 118754638495792) (lf 61030076604459) (lf 61030076604459)) (lf 85771235459100)) (node (node (lf 30238650343447) (lf 9372062984415078187066) (lf 30238650343447) (lf 30238650343447)) (node (lf 14161633475) (lf 7969669061156398088212) (lf 14161633475) (lf 14161633475)) (lf 1720444884832075838) (lf 981901276328181844)) (node (node (lf 87046200935750735069642768) (lf 1144034160576118874) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5839167571) (lf 7305658333195195957270) (lf 5839167571) (lf 5839167571)) (lf 3211569) (lf 864776894657396764))) (node (node (node (lf 1409392645) (lf 116560447045686) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 738665113061720072) (lf 7449468967) (lf 7449468967)) (node (lf 17114603739) (lf 101166076264484) (lf 17114603739) (lf 17114603739)) (lf 3375481)) (node (node (lf 1433735) (lf 139653010145376) (lf 1433735) (lf 1433735)) (node (lf 102816283967642) (lf 7969669056758351577100) (lf 102816283967642) (lf 102816283967642)) (node (lf 1007699) (lf 118759604551760) (lf 1007699) (lf 1007699)) (lf 123154362794024)) (node (node (lf 48930482233365) (lf 1008922871206674504) (lf 48930482233365) (lf 48930482233365)) (node (lf 98530627489893313900199942) (lf 828752501322055700) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3260681) (lf 1117015861950873696)) (node (node (lf 6644097059) (lf 666609718516678668) (lf 6644097059) (lf 6644097059)) (node (lf 119311307530437) (lf 7969849206241004863510) (lf 119311307530437) (lf 119311307530437)) (lf 3408193) (lf 136349911810076))) (node (node (node (lf 188423) (lf 126456320278586) (lf 188423) (lf 188423)) (node (lf 12550824083) (lf 882806691161735176) (lf 12550824083) (lf 12550824083)) (node (lf 1859683) (lf 891813892429758502) (lf 1859683) (lf 1859683)) (lf 3359103)) (node (node (lf 10805715081) (lf 8486367065097252634678) (lf 10805715081) (lf 10805715081)) (node (lf 140200551866551) (lf 738667312084975628) (lf 140200551866551) (lf 140200551866551)) (lf 8121147479) (lf 14228217940)) (node (node (lf 981870491076804746) (lf 136347495727176) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 44535120437257) (lf 855785094202769428) (lf 44535120437257) (lf 44535120437257)) (lf 3227927) (lf 704536)) (node (node (lf 11074289796) (lf 7969624018563054534664) (lf 11074289796) (lf 11074289796)) (node (lf 48934106603593) (lf 7969714100451206758426) (lf 48934106603593) (lf 48934106603593)) (lf 3490125) (lf 12482723880)))) (node (node (node (node (lf 155659) (lf 136347495497768) (lf 155659) (lf 155659)) (node (lf 26940786647049) (lf 6272568599774962565128) (lf 26940786647049) (lf 26940786647049)) (node (lf 136354476007636) (lf 909828290536620064) (lf 136354476007636) (lf 136354476007636)) (lf 3408225)) (node (node (lf 1138699) (lf 868424) (lf 1138699) (lf 1138699)) (node (lf 135802505322663) (lf 972852292208951304) (lf 135802505322663) (lf 135802505322663)) (node (lf 13208400238163494748198) (lf 108863999754288) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 116557561364504)) (node (node (lf 10182728842672787832836) (lf 1116992771199942710) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 5033730115) (lf 7969885229540465754124) (lf 5033730115) (lf 5033730115)) (lf 16712130745) (lf 102263910334522)) (node (node (lf 2214846487) (lf 1117012562409111638) (lf 2214846487) (lf 2214846487)) (node (lf 5436465227) (lf 7305631311597431685142) (lf 5436465227) (lf 5436465227)) (lf 3408169) (lf 116554004594712))) (node (node (node (lf 1204363) (lf 16643981356) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 828750301493461000) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410617757850) (lf 7305676355290286866468) (lf 120410617757850) (lf 120410617757850)) (lf 3457387)) (node (node (lf 85771571798154) (lf 16643981398) (lf 85771571798154) (lf 85771571798154)) (node (lf 34638576050203) (lf 7969660049559096819724) (lf 34638576050203) (lf 34638576050203)) (node (lf 13355992207350703931434) (lf 104465953325118) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 85771235803164)) (node (node (lf 84023517438318590189256710) (lf 1144019866924679232) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5704851525) (lf 828747003763834900) (lf 5704851525) (lf 5704851525)) (lf 3187075) (lf 119856096297046)) (node (node (lf 123705863938193) (lf 1117019159478976612) (lf 123705863938193) (lf 123705863938193)) (node (lf 5839151171) (lf 828755799991205910) (lf 5839151171) (lf 5839151171)) (lf 3408183) (lf 1144000075715149852))) (node (node (node (lf 9463472261) (lf 12214632502) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 747672310303211528) (lf 12819226791) (lf 12819226791)) (node (lf 17047486682) (lf 7969885242734605287460) (lf 17047486682) (lf 17047486682)) (lf 3473785)) (node (node (lf 1187857) (lf 17046683748) (lf 1187857) (lf 1187857)) (node (lf 69823350956091) (lf 828747003226963980) (lf 69823350956091) (lf 69823350956091)) (node (lf 2023635) (lf 972881979022901310) (lf 2023635) (lf 2023635)) (lf 9328721964)) (node (node (lf 10330573011789929414664) (lf 119852807929928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 113263053914246) (lf 747678905225494548) (lf 113263053914246) (lf 113263053914246)) (lf 3244301) (lf 10469212184)) (node (node (lf 15235063971) (lf 81371712847892) (lf 15235063971) (lf 15235063971)) (node (lf 118761551708356) (lf 7969876227838769135638) (lf 118761551708356) (lf 118761551708356)) (lf 3547567) (lf 954848888547246108))) (node (node (node (lf 1237127) (lf 12885491776) (lf 1237127) (lf 1237127)) (node (lf 34638307581975) (lf 972878683709308936) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913024067) (lf 101166210727974) (lf 6913024067) (lf 6913024067)) (lf 3473791)) (node (node (lf 1812111379) (lf 100062269603894) (lf 1812111379) (lf 1812111379)) (node (lf 1144019871287689398) (lf 828755799320117260) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 8523800631) (lf 14630871130)) (node (node (lf 18143888236557) (lf 981901273039814740) (lf 18143888236557) (lf 18143888236557)) (node (lf 12101460469257547055112) (lf 972878684514615316) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 3490073) (lf 15435874328)) (node (node (lf 56628540153895) (lf 6051198663690790535176) (lf 56628540153895) (lf 56628540153895)) (node (lf 66526963769431) (lf 7969732114849716273178) (lf 66526963769431) (lf 66526963769431)) (lf 3375445) (lf 704552)))) (node (node (node (node (lf 548883) (lf 1117015860944044072) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 7231799291609604079624) (lf 58827831877675) (lf 58827831877675)) (node (lf 136354476007636) (lf 7305793446681575456800) (lf 136354476007636) (lf 136354476007636)) (lf 3375461)) (node (node (lf 614411) (lf 119860995244116) (lf 614411) (lf 614411)) (node (lf 9076653869361651925158) (lf 5682263784414951669772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577781927) (lf 12348932144) (lf 16577781927) (lf 16577781927)) (lf 123154362794008)) (node (node (lf 117108525670533) (lf 102261292859450) (lf 117108525670533) (lf 117108525670533)) (node (lf 97322144410151951708749891) (lf 5682272796012252938260) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1007723) (lf 116557561364552)) (node (node (lf 4228112407) (lf 139646433263702) (lf 4228112407) (lf 4228112407)) (node (lf 7449731147) (lf 738672805482364950) (lf 7449731147) (lf 7449731147)) (lf 3195179) (lf 123151745466392))) (node (node (node (lf 1597587) (lf 136347495497772) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 7969714090555602108424) (lf 1433647) (lf 1433647)) (node (lf 6241869853) (lf 855774093315014692) (lf 6241869853) (lf 6241869853)) (lf 3342703)) (node (node (lf 385055) (lf 126458467762266) (lf 385055) (lf 385055)) (node (lf 11585104749883086422042) (lf 6124994649384040972300) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 110621361574202983892762670) (lf 107764488208452) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 9328492584)) (node (node (lf 12215050374) (lf 981890278594658368) (lf 12215050374) (lf 12215050374)) (node (lf 14228693186) (lf 828750302298767380) (lf 14228693186) (lf 14228693186)) (lf 3350935) (lf 9329000534)) (node (node (lf 123156108116112) (lf 1144040757645885542) (lf 123156108116112) (lf 123156108116112)) (node (lf 14295916691) (lf 891795194289455126) (lf 14295916691) (lf 14295916691)) (lf 3359035) (lf 10469572636))) (node (node (node (lf 10000375941) (lf 139650191573046) (lf 10000375941) (lf 10000375941)) (node (lf 11215841098488869093392) (lf 7231889363602151653384) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1843297) (lf 972867686848200740) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 2214731785) (lf 16643981418) (lf 2214731785) (lf 2214731785)) (node (lf 96111964126363120197550110) (lf 6272613637970259607564) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1728691) (lf 972886377069412422) (lf 1728691) (lf 1728691)) (lf 126453166161964)) (node (node (lf 50031738724379) (lf 7114244168) (lf 50031738724379) (lf 50031738724379)) (node (lf 1035941177349128326) (lf 7969741118750436147220) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3244303) (lf 123151745089560)) (node (node (lf 12013887651) (lf 738678307671015456) (lf 12013887651) (lf 12013887651)) (node (lf 118761551593620) (lf 7969903249436533407766) (lf 118761551593620) (lf 118761551593620)) (lf 3260743) (lf 1008892085149630492))) (node (node (node (lf 40133852209157) (lf 123158187999296) (lf 40133852209157) (lf 40133852209157)) (node (lf 105015777091763) (lf 7969849198544423469064) (lf 105015777091763) (lf 105015777091763)) (node (lf 126459072495778) (lf 7969885243834116915238) (lf 126459072495778) (lf 126459072495778)) (lf 85770966892555)) (node (node (lf 5570224147) (lf 954863183272247350) (lf 5570224147) (lf 5570224147)) (node (lf 1581121) (lf 101164465389580) (lf 1581121) (lf 1581121)) (lf 17114800375) (lf 1138794)) (node (node (lf 10478164980977407000588) (lf 1117009263874195540) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99740291233317385788735498) (lf 882786896194338836) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3277083) (lf 837769590141796376)) (node (node (lf 88859811120685952419553286) (lf 828743704423596040) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 66526426882073) (lf 6125057710773940551712) (lf 66526426882073) (lf 66526426882073)) (lf 3490133) (lf 15435874344)))) (node (node (node (node (lf 1138821) (lf 589868) (lf 1138821) (lf 1138821)) (node (lf 102816082649251) (lf 7969669054559328321544) (lf 102816082649251) (lf 102816082649251)) (node (lf 12765696388745191374922) (lf 972865486348484640) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3506533)) (node (node (lf 1663115) (lf 14227947604) (lf 1663115) (lf 1663115)) (node (lf 9076653868811560468630) (lf 6272559594774731063308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108012517094375590) (lf 108857020432432) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 9329000472)) (node (node (lf 116558232961156) (lf 981886980462428218) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235326147) (lf 828744804740546580) (lf 15235326147) (lf 15235326147)) (lf 2089087) (lf 9060515912)) (node (node (lf 53328528777241) (lf 119853881786458) (lf 53328528777241) (lf 53328528777241)) (node (lf 1695943) (lf 7969732112650693017622) (lf 1695943) (lf 1695943)) (lf 3391789) (lf 1144040757645852696))) (node (node (node (lf 872488965) (lf 139646433263660) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 7010501413119470108680) (lf 7449485359) (lf 7449485359)) (node (lf 761941) (lf 855785095276511268) (lf 761941) (lf 761941)) (lf 3424627)) (node (node (lf 1433745) (lf 15033204832) (lf 1433745) (lf 1433745)) (node (lf 102816351084699) (lf 7231799293808627335180) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007735) (lf 972886383511928902) (lf 1007735) (lf 1007735)) (lf 100059182333963)) (node (node (lf 18143619768329) (lf 1035933474525855808) (lf 18143619768329) (lf 18143619768329)) (node (lf 116561454579844) (lf 7969714097152671875092) (lf 116561454579844) (lf 116561454579844)) (lf 3383707) (lf 119856096428122)) (node (node (lf 2617548835) (lf 891787500862357512) (lf 2617548835) (lf 2617548835)) (node (lf 102762974726248130400632900) (lf 891813891356016662) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3522875) (lf 123155772080156))) (node (node (node (lf 13221666949) (lf 12482953274) (lf 13221666949) (lf 13221666949)) (node (lf 12550856883) (lf 891787497708060680) (lf 12550856883) (lf 12550856883)) (node (lf 1585320401054597152) (lf 891803990382477350) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3441021)) (node (node (lf 5436088337) (lf 837769592020877366) (lf 5436088337) (lf 5436088337)) (node (lf 106115691372719) (lf 7969714092754625363980) (lf 106115691372719) (lf 106115691372719)) (lf 958549) (lf 12483354682)) (node (node (lf 102814874558611) (lf 1117012562409111624) (lf 102814874558611) (lf 102814874558611)) (node (lf 48933703852103) (lf 101165002260500) (lf 48933703852103) (lf 48933703852103)) (lf 3178773) (lf 12214255640)) (node (node (lf 11074289796) (lf 630578717843881992) (lf 11074289796) (lf 11074289796)) (node (lf 12618104419557713788998) (lf 6272613645666841002010) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3490121) (lf 5771722792))) (node (node (node (lf 79791760605864921497911300) (lf 136352327729216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015777091735) (lf 7969876220142187741192) (lf 105015777091735) (lf 105015777091735)) (node (lf 1603345245796859940) (lf 891806189405732906) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 9060024344)) (node (node (lf 14161191059) (lf 981884781036519478) (lf 14161191059) (lf 14161191059)) (node (lf 175926222913568) (lf 855785093665898508) (lf 175926222913568) (lf 175926222913568)) (lf 17114783927) (lf 837769595577647158)) (node (node (lf 86322065875085) (lf 1008922871475208276) (lf 86322065875085) (lf 86322065875085)) (node (lf 5436432453) (lf 7969903248337021779988) (lf 5436432453) (lf 5436432453)) (lf 3490077) (lf 1144016568389681176)) (node (node (lf 819750800901554310) (lf 7453151213295266594824) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 66526426865737) (lf 747685502295261216) (lf 66526426865737) (lf 66526426865737)) (lf 3424599) (lf 837769590141796392))))) (node (node (node (node (node (lf 155653) (lf 1035933474257109032) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 5903633718300100444168) (lf 26940786663461) (lf 26940786663461)) (node (lf 66526963769369) (lf 7305676353091263610912) (lf 66526963769369) (lf 66526963769369)) (lf 3473755)) (node (node (lf 9195012228) (lf 15033172040) (lf 9195012228) (lf 9195012228)) (node (lf 105015642841239) (lf 891787500392595464) (lf 105015642841239) (lf 105015642841239)) (node (lf 65427854647335) (lf 7453367404769078444074) (lf 65427854647335) (lf 65427854647335)) (lf 100064618266648)) (node (node (lf 14161240211) (lf 1116992771199893558) (lf 14161240211) (lf 14161240211)) (node (lf 12953518240) (lf 101164465897484) (lf 12953518240) (lf 12953518240)) (lf 1693419988264583256) (lf 981884783653765174)) (node (node (lf 86321998758028) (lf 9372062998708729348180) (lf 86321998758028) (lf 86321998758028)) (node (lf 1495245659191197764) (lf 828747003898052630) (lf 1495245659191197764) (lf 1495245659191197764)) (lf 3227943) (lf 119852807815192))) (node (node (node (lf 1204359) (lf 819244) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 6051252706886319079432) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569883) (lf 7969741127546529169444) (lf 14698569883) (lf 14698569883)) (lf 3359083)) (node (node (lf 702640716170477700) (lf 819286) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 136352328261814) (lf 7305577262904345001996) (lf 136352328261814) (lf 136352328261814)) (node (lf 58830516477995) (lf 882809992917844030) (lf 58830516477995) (lf 58830516477995)) (lf 10470121500)) (node (node (lf 47830836387863) (lf 105559827742784) (lf 47830836387863) (lf 47830836387863)) (node (lf 15235375299) (lf 675621315348185108) (lf 15235375299) (lf 15235375299)) (lf 17114783935) (lf 1008922874092453972)) (node (node (lf 87046201075363972919820304) (lf 123152416669792) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6107603027) (lf 747680006884605974) (lf 6107603027) (lf 6107603027)) (lf 3244337) (lf 85766739132444))) (node (node (node (lf 2483134469) (lf 12214517814) (lf 2483134469) (lf 2483134469)) (node (lf 7449600047) (lf 828753600028393480) (lf 7449600047) (lf 7449600047)) (node (lf 17114603727) (lf 972878685588357156) (lf 17114603727) (lf 17114603727)) (lf 3408249)) (node (node (lf 1695879) (lf 15435874404) (lf 1695879) (lf 1695879)) (node (lf 855786745484361882) (lf 6051225687487578062860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 811091) (lf 118759604731992) (lf 811091) (lf 811091)) (lf 136348502523944)) (node (node (lf 48929945329673) (lf 116554944118856) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217785703672605851654) (lf 7231862348601457147924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3293449) (lf 136348502524004)) (node (node (lf 11208532131) (lf 666609718919331852) (lf 11208532131) (lf 11208532131)) (node (lf 119311307530389) (lf 7305793441184017317910) (lf 119311307530389) (lf 119311307530389)) (lf 3440961) (lf 139648446742556))) (node (node (node (lf 319495) (lf 12483117114) (lf 319495) (lf 319495)) (node (lf 837769598262853778) (lf 891813890416492552) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6913040483) (lf 909828290939273254) (lf 6913040483) (lf 6913040483)) (lf 3383707)) (node (node (lf 87970662154376) (lf 954863182198407222) (lf 87970662154376) (lf 87970662154376)) (node (lf 140200551866543) (lf 828753600296828940) (lf 140200551866543) (lf 140200551866543)) (lf 8121147447) (lf 1106006)) (node (node (lf 981886983751221386) (lf 126450951569480) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 48933166948361) (lf 882806691967041556) (lf 48933166948361) (lf 48933166948361)) (lf 3277079) (lf 14630469656)) (node (node (lf 1351812) (lf 5534689829625983565832) (lf 1351812) (lf 1351812)) (node (lf 66526426882133) (lf 6272631660065350516762) (lf 66526426882133) (lf 66526426882133)) (lf 3178833) (lf 12885426216)))) (node (node (node (node (lf 286731) (lf 981901273039798312) (lf 286731) (lf 286731)) (node (lf 1333088032240467976) (lf 675614714117668872) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 15034163412) (lf 101165807829024) (lf 15034163412) (lf 15034163412)) (lf 3440993)) (node (node (lf 106507) (lf 16643981384) (lf 106507) (lf 106507)) (node (lf 135802505322647) (lf 74774173319176) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504007367) (lf 111063023042608) (lf 15504007367) (lf 15504007367)) (lf 9060401176)) (node (node (lf 83418980732527781374738436) (lf 864793387868880954) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 5033746499) (lf 7969903243938975268876) (lf 5033746499) (lf 5033746499)) (lf 16711884985) (lf 105562176553024)) (node (node (lf 4228128799) (lf 123152013983830) (lf 4228128799) (lf 4228128799)) (node (lf 5436465223) (lf 7969714098252183502870) (lf 5436465223) (lf 5436465223)) (lf 3424553) (lf 1008922871206674456))) (node (node (node (lf 1335435) (lf 17046683692) (lf 1335435) (lf 1335435)) (node (lf 1351106279510458404) (lf 7231844327605877866504) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6510321755) (lf 765702101975515172) (lf 6510321755) (lf 6510321755)) (lf 3244399)) (node (node (lf 85771370446980) (lf 17046683734) (lf 85771370446980) (lf 85771370446980)) (node (lf 11585104751532957909034) (lf 666609718046916620) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69826438324327) (lf 104465953570878) (lf 69826438324327) (lf 69826438324327)) (lf 981870490002604060)) (node (node (lf 84023517546408279781031942) (lf 954868680830386240) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6778593349) (lf 7010456383720266088468) (lf 6778593349) (lf 6778593349)) (lf 3195139) (lf 123154362794070)) (node (node (lf 123708011454621) (lf 136347495776356) (lf 123708011454621) (lf 123708011454621)) (node (lf 5839151123) (lf 7231889371298733047830) (lf 5839151123) (lf 5839151123)) (lf 3424567) (lf 100066027552796))) (node (node (node (lf 10000343173) (lf 126456051843126) (lf 10000343173) (lf 10000343173)) (node (lf 35737416605737) (lf 7969741112153366380552) (lf 35737416605737) (lf 35737416605737)) (node (lf 139653010899150) (lf 7969903257133114802212) (lf 139653010899150) (lf 139653010899150)) (lf 3506553)) (node (node (lf 1140957193) (lf 15435907174) (lf 1140957193) (lf 1140957193)) (node (lf 69823350956087) (lf 7010456379322219577356) (lf 69823350956087) (lf 69823350956087)) (node (lf 2023603) (lf 891820483728162884) (lf 2023603) (lf 2023603)) (lf 116557561364524)) (node (node (lf 10330573015638421454856) (lf 123151745466440) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1035941177349128326) (lf 828753600833699860) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3293453) (lf 85766739034136)) (node (node (lf 11476983971) (lf 81372115501076) (lf 11476983971) (lf 11476983971)) (node (lf 118761551708308) (lf 891795194960723990) (lf 118761551708308) (lf 118761551708308)) (lf 3457347) (lf 1008892084880998428))) (node (node (node (lf 1368199) (lf 116561118134336) (lf 1368199) (lf 1368199)) (node (lf 65424633159703) (lf 101164197462024) (lf 65424633159703) (lf 65424633159703)) (node (lf 7181459523) (lf 7305793449980110340134) (lf 7181459523) (lf 7181459523)) (lf 3506559)) (node (node (lf 3422724115) (lf 1116992771199664182) (lf 3422724115) (lf 3422724115)) (node (lf 1144019871287689390) (lf 7305676342096147333132) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 7986798679) (lf 15033524320)) (node (node (lf 15944730714125) (lf 1008922871206690900) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663051) (lf 7969849205141493235732) (lf 1663051) (lf 1663051)) (lf 3522841) (lf 868376)) (node (node (lf 56628540203047) (lf 6124985639985762959368) (lf 56628540203047) (lf 56628540203047)) (node (lf 53332287348761) (lf 828753601236353050) (lf 53332287348761) (lf 53332287348761)) (lf 3391829) (lf 14630469672)))) (node (node (node (node (lf 548899) (lf 12214255660) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 7305586267904576503816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1794139) (lf 882793493264105504) (lf 1794139) (lf 1794139)) (lf 3391845)) (node (node (lf 1155211) (lf 123159530176596) (lf 1155211) (lf 1155211)) (node (lf 9076653869361651925142) (lf 5903624713299868942348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15503777959) (lf 891817184522125360) (lf 15503777959) (lf 15503777959)) (lf 123154631229464)) (node (node (lf 85771907383428) (lf 1144016568389795898) (lf 85771907383428) (lf 85771907383428)) (node (lf 13356277955) (lf 5903633724897170210836) (lf 13356277955) (lf 13356277955)) (lf 1007707) (lf 9060401224)) (node (node (lf 1318945) (lf 1144040757645852758) (lf 1318945) (lf 1318945)) (node (lf 7449731143) (lf 828752501456273430) (lf 7449731143) (lf 7449731143)) (lf 3260715) (lf 119853479051288))) (node (node (node (lf 1597603) (lf 1117009263874179116) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 6272631650169745866760) (lf 3288719403) (lf 3288719403)) (node (lf 6510321749) (lf 891802890870849572) (lf 6510321749) (lf 6510321749)) (lf 3482023)) (node (node (lf 81605370723245044590002182) (lf 14630600794) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015911276715) (lf 6272568601973985820684) (lf 105015911276715) (lf 105015911276715)) (node (lf 974965) (lf 972885284000301124) (lf 974965) (lf 974965)) (lf 1105960)) (node (node (lf 18143619768341) (lf 1008911876358930496) (lf 18143619768341) (lf 18143619768341)) (node (lf 116561454579844) (lf 7010483405318030360596) (lf 116561454579844) (lf 116561454579844)) (lf 3449251) (lf 136348502523990)) (node (node (lf 123158188531868) (lf 1144050653250650218) (lf 123158188531868) (lf 123158188531868)) (node (lf 14698569875) (lf 972859988790083606) (lf 14698569875) (lf 14698569875)) (lf 3391803) (lf 116558702215196))) (node (node (node (lf 11074117765) (lf 105565599039546) (lf 11074117765) (lf 11074117765)) (node (lf 11215908654132681310224) (lf 7969759126551875895304) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287299617) (lf 828755801064947750) (lf 53332287299617) (lf 53332287299617)) (lf 3375485)) (node (node (lf 3288473609) (lf 17046683754) (lf 3288473609) (lf 3288473609)) (node (lf 96114251527134608588390430) (lf 828750301761896460) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 135255098540210) (lf 108859033780294) (lf 135255098540210) (lf 135255098540210)) (lf 9329000492)) (node (node (lf 85231410240267290920763402) (lf 136347495612488) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 44535120453701) (lf 765693303735009300) (lf 44535120453701) (lf 44535120453701)) (lf 3260687) (lf 360472)) (node (node (lf 15235113123) (lf 5460866824533992112136) (lf 15235113123) (lf 15235113123)) (node (lf 48934106488855) (lf 972859988790345750) (lf 48934106488855) (lf 48934106488855)) (lf 3293511) (lf 360488))) (node (node (node (lf 40134926082057) (lf 12885721152) (lf 40134926082057) (lf 40134926082057)) (node (lf 101717107957927) (lf 7305793433487435923464) (lf 101717107957927) (lf 101717107957927)) (node (lf 1603345245797105732) (lf 972868784883367974) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 102263909990407)) (node (node (lf 10134659219) (lf 954863183674900534) (lf 10134659219) (lf 10134659219)) (node (lf 35738356162593) (lf 855760899175481356) (lf 35738356162593) (lf 35738356162593)) (lf 16712130791) (lf 16644104312)) (node (node (lf 10478164982626875768844) (lf 981901273710936148) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 113263322349706) (lf 891794095449096212) (lf 113263322349706) (lf 113263322349706)) (lf 3326235) (lf 864791188308672536)) (node (node (lf 88859811120685952352403462) (lf 7010429355525432049672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53332287332425) (lf 738678303040503840) (lf 53332287332425) (lf 53332287332425)) (lf 3539285) (lf 868392)))) (node (node (node (node (lf 1204357) (lf 14227767340) (lf 1204357) (lf 1204357)) (node (lf 837765199679471754) (lf 675614718278418440) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12765696388745191374874) (lf 6272640672762163413028) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3539301)) (node (node (lf 1155085) (lf 136353669906516) (lf 1155085) (lf 1155085)) (node (lf 136902151184567) (lf 666609713886167052) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040039) (lf 972886377069330480) (lf 2040039) (lf 2040039)) (lf 136348502523928)) (node (node (lf 116558702747780) (lf 102261695742010) (lf 116558702747780) (lf 116558702747780)) (node (lf 13624729795) (lf 7010438369321756573716) (lf 13624729795) (lf 13624729795)) (lf 1720444884832141422) (lf 126452897726536)) (node (node (lf 53330676293661) (lf 1117012562409193562) (lf 53330676293661) (lf 53330676293661)) (node (lf 6510223433) (lf 747680004737122326) (lf 6510223433) (lf 6510223433)) (lf 3457325) (lf 136347495776280))) (node (node (node (lf 1409359877) (lf 136347495776300) (lf 1409359877) (lf 1409359877)) (node (lf 3154468903) (lf 7305649318299359805448) (lf 3154468903) (lf 3154468903)) (node (lf 6241820701) (lf 882806693040783396) (lf 6241820701) (lf 6241820701)) (lf 3473779)) (node (node (lf 1695889) (lf 126458870415456) (lf 1695889) (lf 1695889)) (node (lf 104466155454634) (lf 7305586270103599759372) (lf 104466155454634) (lf 104466155454634)) (node (lf 974947) (lf 111063023091786) (lf 974947) (lf 974947)) (lf 102263909990440)) (node (node (lf 48930482233367) (lf 9371981922920320254016) (lf 48930482233367) (lf 48930482233367)) (node (lf 14228693124) (lf 6125057704176870785044) (lf 14228693124) (lf 14228693124)) (lf 3178761) (lf 1144034161448697946)) (node (node (lf 2885984291) (lf 891787501265010696) (lf 2885984291) (lf 2885984291)) (node (lf 102762974726248130400632852) (lf 909828289865531414) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3309887) (lf 10469802012))) (node (node (node (lf 13221798021) (lf 119859250413626) (lf 13221798021) (lf 13221798021)) (node (lf 12282388643) (lf 74772159791112) (lf 12282388643) (lf 12282388643)) (node (lf 12986944727638820388896) (lf 972868784883105830) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3473789)) (node (node (lf 5436219409) (lf 8486340043499488362550) (lf 5436219409) (lf 5436219409)) (node (lf 140200686117047) (lf 828752500785184780) (lf 140200686117047) (lf 140200686117047)) (lf 2023543) (lf 12483387450)) (node (node (lf 120407060603027) (lf 1035951066443415624) (lf 120407060603027) (lf 120407060603027)) (node (lf 44535120453641) (lf 855765297221992468) (lf 44535120453641) (lf 44535120453641)) (lf 3195157) (lf 12482723864)) (node (node (lf 1351842) (lf 7231754255613330292744) (lf 1351842) (lf 1351842)) (node (lf 12618104419557713788950) (lf 828750302701420570) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3342667) (lf 123151745122344))) (node (node (node (lf 79791760605869320014209030) (lf 139650862661696) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 135802505339063) (lf 882780301137838088) (lf 135802505339063) (lf 135802505339063)) (node (lf 1892455) (lf 972870983906361386) (lf 1892455) (lf 1892455)) (lf 9328459800)) (node (node (lf 10403111059) (lf 981884781439172662) (lf 10403111059) (lf 10403111059)) (node (lf 106115691389089) (lf 882806691430170636) (lf 106115691389089) (lf 106115691389089)) (lf 16577781943) (lf 100064618414134)) (node (node (lf 88521223348365) (lf 9150593983432754987092) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436432397) (lf 972858889278717972) (lf 5436432397) (lf 5436432397)) (lf 3178785) (lf 1035933474257109016)) (node (node (lf 1035923583015338118) (lf 666607517010395144) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933972287513) (lf 828753601639006240) (lf 48933972287513) (lf 48933972287513)) (lf 3490135) (lf 864791188308672552))))) (node (node (node (node (node (lf 286725) (lf 123151745351720) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 6051207670890045292552) (lf 22542605918217) (lf 22542605918217)) (node (lf 66526426767385) (lf 891800691847594016) (lf 66526426767385) (lf 66526426767385)) (lf 3490139)) (node (node (lf 9664798854) (lf 819272) (lf 9664798854) (lf 9664798854)) (node (lf 100617327796375) (lf 909801896888844296) (lf 100617327796375) (lf 100617327796375)) (node (lf 13208400242012121219142) (lf 7969903260431649685546) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 9060286488)) (node (node (lf 1220629) (lf 1144014369366769718) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 7305766414088694906892) (lf 1597507) (lf 1597507)) (lf 206716307144792) (lf 1035927978913873974)) (node (node (lf 87971467526284) (lf 119853479051350) (lf 87971467526284) (lf 87971467526284)) (node (lf 1495245658788495372) (lf 6051252714582900473878) (lf 1495245658788495372) (lf 1495245658788495372)) (lf 3309863) (lf 123151745351704))) (node (node (node (lf 1335431) (lf 15435874348) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 6125039683181291503624) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504347) (lf 828755800930730020) (lf 14698504347) (lf 14698504347)) (lf 3391851)) (node (node (lf 702640716170477700) (lf 15435874390) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16644571321) (lf 7453151215494289850380) (lf 16644571321) (lf 16644571321)) (node (lf 13355992209000575549514) (lf 891817192172601406) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 819740903416971292)) (node (node (lf 47832447000599) (lf 1035933474257174592) (lf 47832447000599) (lf 47832447000599)) (node (lf 8338874188302428700867) (lf 6125012668180596998164) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 17114775742) (lf 116557561544788)) (node (node (lf 87046201075363972919787536) (lf 1117015860944076896) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5704933443) (lf 7969741119849947774998) (lf 5704933443) (lf 5704933443)) (lf 3309873) (lf 1008892084880736284))) (node (node (node (lf 4630683653) (lf 119858981978166) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 7231871349203642138632) (lf 11745452199) (lf 11745452199)) (node (lf 17114554575) (lf 101166076510244) (lf 17114554575) (lf 17114554575)) (lf 3424633)) (node (node (lf 1695919) (lf 868452) (lf 1695919) (lf 1695919)) (node (lf 1564735) (lf 6125012663782550487052) (lf 1564735) (lf 1564735)) (node (lf 111830139851395718072385586) (lf 891817185193279550) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1138732)) (node (node (lf 48930482233353) (lf 116555346772040) (lf 48930482233353) (lf 48930482233353)) (node (lf 98531217821735768159698950) (lf 738671708118220820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3326217) (lf 139647305891946)) (node (node (lf 11476967587) (lf 891789699885613068) (lf 11476967587) (lf 11476967587)) (node (lf 117112149942421) (lf 7453367393773962166294) (lf 117112149942421) (lf 117112149942421)) (lf 3506497) (lf 9150404801462079504412))) (node (node (node (lf 581639) (lf 136351925076026) (lf 581639) (lf 581639)) (node (lf 1499191) (lf 909828288926007304) (lf 1499191) (lf 1499191)) (node (lf 7181475939) (lf 101166210482214) (lf 7181475939) (lf 7181475939)) (lf 3408255)) (node (node (lf 1204243) (lf 100061330079798) (lf 1204243) (lf 1204243)) (node (lf 140200551833775) (lf 7305658327697637818380) (lf 140200551833775) (lf 140200551833775)) (lf 8523800679) (lf 1138774)) (node (node (lf 1286173) (lf 1144040757645852744) (lf 1286173) (lf 1286173)) (node (lf 48933703852041) (lf 891813891221798932) (lf 48933703852041) (lf 48933703852041)) (lf 3293463) (lf 15033171992)) (node (node (lf 1368103) (lf 5682263782215928414216) (lf 1368103) (lf 1368103)) (node (lf 48934106603545) (lf 738675004505620506) (lf 48934106603545) (lf 48934106603545)) (lf 3244369) (lf 589864)))) (node (node (node (node (lf 548875) (lf 1117009263874179112) (lf 548875) (lf 548875)) (node (lf 1333091880732491784) (lf 828744803935240200) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16644776148) (lf 101165808074784) (lf 16644776148) (lf 16644776148)) (lf 3490145)) (node (node (lf 221195) (lf 17046683720) (lf 221195) (lf 221195)) (node (lf 135801968320663) (lf 972852293685411848) (lf 135801968320663) (lf 135801968320663)) (node (lf 15504007335) (lf 12348686384) (lf 15504007335) (lf 15504007335)) (lf 9328836632)) (node (node (lf 10182981044251920580612) (lf 864793388808405050) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5570617411) (lf 972854491232206860) (lf 5570617411) (lf 5570617411)) (lf 136905708208312) (lf 105562176667712)) (node (node (lf 2080595991) (lf 1117015860944044118) (lf 2080595991) (lf 2080595991)) (node (lf 7449747535) (lf 6125057705276382412822) (lf 7449747535) (lf 7449747535)) (lf 3522857) (lf 116555346771992))) (node (node (node (lf 1597579) (lf 1144014369366392876) (lf 1597579) (lf 1597579)) (node (lf 1351104630041640972) (lf 7305631303900850290696) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6241869909) (lf 7969759141945038684196) (lf 6241869909) (lf 6241869909)) (lf 3285391)) (node (node (lf 253969) (lf 123159932829786) (lf 253969) (lf 253969)) (node (lf 11585104751532957909018) (lf 5682272791614206427148) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13503516619794991923246) (lf 891820490707484740) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1008892087766876188)) (node (node (lf 100065692762246) (lf 105559827857472) (lf 100065692762246) (lf 100065692762246)) (node (lf 55531042054213) (lf 7969687075554907602964) (lf 55531042054213) (lf 55531042054213)) (lf 3260675) (lf 123154631229526)) (node (node (lf 123708011454609) (lf 139646433312868) (lf 123708011454609) (lf 123708011454609)) (node (lf 14698586323) (lf 7969759134248457289750) (lf 14698586323) (lf 14698586323)) (lf 3506487) (lf 102265050841116))) (node (node (node (lf 11074084997) (lf 12214681654) (lf 11074084997) (lf 11074084997)) (node (lf 26941055115281) (lf 765686706665242632) (lf 26941055115281) (lf 26941055115281)) (node (lf 17047486670) (lf 972867685371740196) (lf 17047486670) (lf 17047486670)) (lf 3539321)) (node (node (lf 2214731789) (lf 136354877866086) (lf 2214731789) (lf 2214731789)) (node (lf 34638576148527) (lf 7305604284502109274124) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859795) (lf 7969885260326791331908) (lf 1859795) (lf 1859795)) (lf 9328836652)) (node (node (lf 10330573015638421438472) (lf 6711590984) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 126457193447558) (lf 7010510426915794632724) (lf 126457193447558) (lf 126457193447558)) (lf 3162383) (lf 327704)) (node (node (lf 12013854883) (lf 101165137092630) (lf 12013854883) (lf 12013854883)) (node (lf 972894631594852500) (lf 7969885235038023893014) (lf 972894631594852500) (lf 972894631594852500)) (lf 3162439) (lf 9150539909450900865052))) (node (node (node (lf 1630343) (lf 12885606464) (lf 1630343) (lf 1630343)) (node (lf 11437512784544503578662) (lf 7305766411889671651336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007363) (lf 882796791798988838) (lf 15504007363) (lf 15504007363)) (lf 3539327)) (node (node (lf 1812127763) (lf 1144014369366540342) (lf 1812127763) (lf 1812127763)) (node (lf 1144019871287656622) (lf 765688907835981836) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 7986798647) (lf 1138788)) (node (node (lf 18143888187405) (lf 116554944135252) (lf 18143888187405) (lf 18143888187405)) (node (lf 7181393995) (lf 7305793440084505690132) (lf 7181393995) (lf 7181393995)) (lf 3162395) (lf 16643981336)) (node (node (lf 88858040197222780681601030) (lf 6272559592575707807752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 66526426882121) (lf 909828290133966874) (lf 66526426882121) (lf 66526426882121)) (lf 3424597) (lf 15033172008)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12482723884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 7453160220494521352200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133398212635) (lf 891800692518862880) (lf 51133398212635) (lf 51133398212635)) (lf 3424613)) (node (node (lf 1269899) (lf 14227898452) (lf 1269899) (lf 1269899)) (node (lf 9076626847213796245654) (lf 6051198665889813790732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 127008828350631) (lf 891820483057057840) (lf 127008828350631) (lf 127008828350631)) (lf 9060515864)) (node (node (lf 954848892909928580) (lf 102261695627322) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624713411) (lf 6124994653782087483412) (lf 13624713411) (lf 13624713411)) (lf 1007675) (lf 9328836680)) (node (node (lf 53330676293663) (lf 136347495776342) (lf 53330676293663) (lf 53330676293663)) (node (lf 13893198023) (lf 7231862349700968775702) (lf 13893198023) (lf 13893198023)) (lf 3309867) (lf 119853881704472))) (node (node (node (lf 7158066364012550996100) (lf 136347495612460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719399) (lf 738665108900970504) (lf 3288719399) (lf 3288719399)) (node (lf 794717) (lf 90165322580004) (lf 794717) (lf 794717)) (lf 3359091)) (node (node (lf 1187979) (lf 136354072559706) (lf 1187979) (lf 1187979)) (node (lf 105015911276699) (lf 675616913140924428) (lf 105015911276699) (lf 105015911276699)) (node (lf 958547) (lf 909835988728627270) (lf 958547) (lf 958547)) (lf 1138728)) (node (node (lf 13745439023113) (lf 105560230625344) (lf 13745439023113) (lf 13745439023113)) (node (lf 13222035588) (lf 7305631310497920057364) (lf 13222035588) (lf 13222035588)) (lf 3514795) (lf 139647037456470)) (node (node (lf 123158188531856) (lf 666607519493423112) (lf 123158188531856) (lf 123158188531856)) (node (lf 1744981) (lf 855785094336987158) (lf 1744981) (lf 1744981)) (lf 3440955) (lf 10469687324))) (node (node (node (lf 13221601413) (lf 12482838586) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 101164196954120) (lf 1466419) (lf 1466419)) (node (lf 1585320401323098192) (lf 7969759143044550311974) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391869)) (node (node (lf 5435957257) (lf 139654620758136) (lf 5435957257) (lf 5435957257)) (node (lf 106115691405495) (lf 7010483400919983849484) (lf 106115691405495) (lf 106115691405495)) (node (lf 991349) (lf 972886378545872966) (lf 991349) (lf 991349)) (lf 139647305891884)) (node (node (lf 85232590831888008332066826) (lf 119853479051336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933166964805) (lf 828755799856988180) (lf 48933166964805) (lf 48933166964805)) (lf 3293455) (lf 4832198680)) (node (node (lf 8338730055520019054755) (lf 6051162634893771505672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834326425623) (lf 972859990266806294) (lf 47834326425623) (lf 47834326425623)) (lf 3342663) (lf 102258474057768))) (node (node (node (lf 79790579942186610048679940) (lf 126456722931776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101717107957911) (lf 7453367386077380771848) (lf 101717107957911) (lf 101717107957911)) (node (lf 1603345245797105700) (lf 972868786359828518) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 9060401163)) (node (node (lf 10403094675) (lf 100062269718582) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028272) (lf 891789696731316236) (lf 175926223028272) (lf 175926223028272)) (lf 16712130743) (lf 16644137080)) (node (node (lf 88521223397525) (lf 981901274113589332) (lf 88521223397525) (lf 88521223397525)) (node (lf 119860593516682) (lf 7969885233938512265236) (lf 119860593516682) (lf 119860593516682)) (lf 3375389) (lf 1144014369366392856)) (node (node (lf 127005875298467) (lf 7231790284410349322248) (lf 127005875298467) (lf 127005875298467)) (node (lf 66526963769429) (lf 828752502127362080) (lf 66526963769429) (lf 66526963769429)) (lf 3359063) (lf 16643981352)))) (node (node (node (node (lf 1335429) (lf 704556) (lf 1335429) (lf 1335429)) (node (lf 95668988559498) (lf 828747002958528520) (lf 95668988559498) (lf 95668988559498)) (node (lf 12765696388745191309338) (lf 828753601907441700) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3359079)) (node (node (lf 3020136461) (lf 139652204838996) (lf 3020136461) (lf 3020136461)) (node (lf 12886417590) (lf 828743704692031500) (lf 12886417590) (lf 12886417590)) (node (lf 2031846) (lf 972888576092618800) (lf 2031846) (lf 2031846)) (lf 139647037456408)) (node (node (lf 30238247673875) (lf 1035930175990972474) (lf 30238247673875) (lf 30238247673875)) (node (lf 14161600707) (lf 7453160227091591118868) (lf 14161600707) (lf 14161600707)) (lf 14093884496544902529086) (lf 136348502523976)) (node (node (lf 53330676293657) (lf 1144034160576069722) (lf 53330676293657) (lf 53330676293657)) (node (lf 12396644407632502259728) (lf 828753600967917590) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3522861) (lf 139646433312792))) (node (node (node (lf 2483101701) (lf 1144050653250650156) (lf 2483101701) (lf 2483101701)) (node (lf 4228243499) (lf 738665111048454152) (lf 4228243499) (lf 4228243499)) (node (lf 761885) (lf 891813892295540772) (lf 761885) (lf 761885)) (lf 3506547)) (node (node (lf 1433739) (lf 15033253984) (lf 1433739) (lf 1433739)) (node (lf 104466155454618) (lf 7453160222693544607756) (lf 104466155454618) (lf 104466155454618)) (node (lf 974931) (lf 972888582535184458) (lf 974931) (lf 974931)) (lf 9060286504)) (node (node (lf 48929945346057) (lf 116554004594760) (lf 48929945346057) (lf 48929945346057)) (node (lf 47834058006599) (lf 6272631656766815633428) (lf 47834058006599) (lf 47834058006599)) (lf 3211529) (lf 123154362826848)) (node (node (lf 2886000675) (lf 74774643081224) (lf 2886000675) (lf 2886000675)) (node (lf 102762974726246480931749908) (lf 101165136740374) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3350935) (lf 126454307012636))) (node (node (node (lf 1105927) (lf 123157785346106) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 972852292208689160) (lf 12282388627) (lf 12282388627)) (node (lf 15101272225) (lf 855785095410728998) (lf 15101272225) (lf 15101272225)) (lf 3506557)) (node (node (lf 9731940489) (lf 864791188845625398) (lf 9731940489) (lf 9731940489)) (node (lf 140200686117039) (lf 7305649320498383061004) (lf 140200686117039) (lf 140200686117039)) (lf 8523817079) (lf 1105992)) (node (node (lf 120409073885339) (lf 1117015860944044104) (lf 120409073885339) (lf 120409073885339)) (node (lf 48933166964745) (lf 81369229557780) (lf 48933166964745) (lf 48933166964745)) (lf 3227925) (lf 589848)) (node (node (lf 11074289796) (lf 7453115184498247565320) (lf 11074289796) (lf 11074289796)) (node (lf 1777753) (lf 7010483408616565243930) (lf 1777753) (lf 1777753)) (lf 3375437) (lf 139646432804904))) (node (node (node (lf 79174032212100) (lf 14227767368) (lf 79174032212100) (lf 79174032212100)) (node (lf 101717107859607) (lf 7453376393276635529224) (lf 101717107859607) (lf 101717107859607)) (node (lf 61029808365607) (lf 855785095679164458) (lf 61029808365607) (lf 61029808365607)) (lf 9328492568)) (node (node (lf 12013723795) (lf 1008906378800791606) (lf 12013723795) (lf 12013723795)) (node (lf 12953567416) (lf 891813890684928012) (lf 12953567416) (lf 12953567416)) (lf 2039929) (lf 954863185889493046)) (node (node (lf 720662262378037388) (lf 1117009263874310228) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730061) (lf 81371243085844) (lf 5033730061) (lf 5033730061)) (lf 3244321) (lf 1144019866924613656)) (node (node (lf 1035927981061849222) (lf 7969660047360073564168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 66526426865689) (lf 7305658338692754096160) (lf 66526426865689) (lf 66526426865689)) (lf 3359067) (lf 864793387331960872))))) (node (node (node (node (node (lf 548869) (lf 6711476264) (lf 548869) (lf 548869)) (node (lf 26940786663433) (lf 6124994647185017716744) (lf 26940786663433) (lf 26940786663433)) (node (lf 136904298930389) (lf 891813892027105312) (lf 136904298930389) (lf 136904298930389)) (lf 3318163)) (node (node (lf 9664798852) (lf 15435874376) (lf 9664798852) (lf 9664798852)) (node (lf 105015642742935) (lf 7969903241739952013320) (lf 105015642742935) (lf 105015642742935)) (node (lf 13208400242012121219110) (lf 972870985383084074) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 116557292929048)) (node (node (lf 46731190542357) (lf 9371981917422762115126) (lf 46731190542357) (lf 46731190542357)) (node (lf 4765294659) (lf 891789697402585100) (lf 4765294659) (lf 4765294659)) (lf 16712130777) (lf 100064887128118)) (node (node (lf 2214846491) (lf 119853881704534) (lf 2214846491) (lf 2214846491)) (node (lf 1695823) (lf 828750302432985110) (lf 1695823) (lf 1695823)) (lf 3326247) (lf 6711476248))) (node (node (node (lf 1597575) (lf 868396) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 720650710391455752) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410684874907) (lf 7010528450110397169700) (lf 120410684874907) (lf 120410684874907)) (lf 3441003)) (node (node (lf 79174300680324) (lf 868438) (lf 79174300680324) (lf 79174300680324)) (node (lf 1531963) (lf 666609716033650700) (lf 1531963) (lf 1531963)) (node (lf 13355992209000575549482) (lf 909831590682116158) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 954848892238331932)) (node (node (lf 84022336846697872777953286) (lf 105560230395968) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1613893) (lf 6272586620770541846548) (lf 1613893) (lf 1613893)) (lf 3162371) (lf 1144030862913814612)) (node (node (lf 106113677893777) (lf 9371981940512506298464) (lf 106113677893777) (lf 106113677893777)) (node (lf 6107619411) (lf 765694403246637078) (lf 6107619411) (lf 6107619411)) (lf 3359031) (lf 10469343260))) (node (node (node (lf 4630814725) (lf 123157516910646) (lf 4630814725) (lf 4630814725)) (node (lf 12819226795) (lf 7305658325498614562824) (lf 12819226795) (lf 12819226795)) (node (lf 15034171598) (lf 891802891542118436) (lf 15034171598) (lf 15034171598)) (lf 3449251)) (node (node (lf 927837190414745734) (lf 16643981412) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 35738356244535) (lf 6272586616372495335436) (lf 35738356244535) (lf 35738356244535)) (node (lf 2023651) (lf 7969885257028256448574) (lf 2023651) (lf 2023651)) (lf 102263909990444)) (node (node (lf 10330573015638421454868) (lf 1117009263874179144) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 127007486173379) (lf 7969732111551181389844) (lf 127007486173379) (lf 127007486173379)) (lf 3195149) (lf 85764591550488)) (node (node (lf 12013838499) (lf 891789700288266252) (lf 12013838499) (lf 12013838499)) (node (lf 119311307415701) (lf 882787995705966614) (lf 119311307415701) (lf 119311307415701)) (lf 3522881) (lf 864776895194464284))) (node (node (node (lf 1122439) (lf 139650460008506) (lf 1122439) (lf 1122439)) (node (lf 30239992635415) (lf 101164197216264) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181492323) (lf 972878685722574886) (lf 7181492323) (lf 7181492323)) (lf 3441023)) (node (node (lf 1543675923) (lf 1008906378532159542) (lf 1543675923) (lf 1543675923)) (node (lf 864796144299327662) (lf 7969741114352389636108) (lf 864796144299327662) (lf 864796144299327662)) (lf 8523800663) (lf 14630838362)) (node (node (lf 18143888236565) (lf 136347495776328) (lf 18143888236565) (lf 18143888236565)) (node (lf 12101460473106039095364) (lf 101165002522644) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 3424537) (lf 819224)) (node (node (lf 30239724216359) (lf 5903624711100845686792) (lf 30239724216359) (lf 30239724216359)) (node (lf 53332287348809) (lf 828752501724708890) (lf 53332287348809) (lf 53332287348809)) (lf 3342673) (lf 14227767336)))) (node (node (node (node (lf 286739) (lf 126450683002920) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 7010438362724686807048) (lf 1400875) (lf 1400875)) (node (lf 16644833497) (lf 7305766425083811184672) (lf 16644833497) (lf 16644833497)) (lf 3514795)) (node (node (lf 352267) (lf 14227783764) (lf 352267) (lf 352267)) (node (lf 7010591510958326464662) (lf 5534689831825006821388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577781959) (lf 118759604551728) (lf 16577781959) (lf 16577781959)) (lf 119856096296984)) (node (node (lf 117108525670547) (lf 8486367067296275890234) (lf 117108525670547) (lf 117108525670547)) (node (lf 6644359235) (lf 972854492708667404) (lf 6644359235) (lf 6644359235)) (lf 1040507) (lf 1035933476472012864)) (node (node (lf 4228112411) (lf 136347495727190) (lf 4228112411) (lf 4228112411)) (node (lf 5302214727) (lf 6272631657866327261206) (lf 5302214727) (lf 5302214727)) (lf 3162411) (lf 1117009263874179096))) (node (node (node (lf 1335443) (lf 5771952172) (lf 1335443) (lf 1335443)) (node (lf 1351106279510409228) (lf 720650712538939400) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 761947) (lf 101166076002340) (lf 761947) (lf 761947)) (lf 3309935)) (node (node (lf 253963) (lf 14630551642) (lf 253963) (lf 253963)) (node (lf 11585104751532957843482) (lf 6051207673089068548108) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13503584176538181550126) (lf 909834889216999492) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 85771235967004)) (node (node (lf 10134634630) (lf 1144019866924793920) (lf 10134634630) (lf 10134634630)) (node (lf 6778691653) (lf 6272613642368306118676) (lf 6778691653) (lf 6778691653)) (lf 3318163) (lf 126452897726550)) (node (node (lf 105563922071696) (lf 1144050653250650212) (lf 105563922071696) (lf 105563922071696)) (node (lf 14295916739) (lf 882787994900496406) (lf 14295916739) (lf 14295916739)) (lf 3522871) (lf 105563585773596))) (node (node (node (lf 13221568645) (lf 136351656640566) (lf 13221568645) (lf 13221568645)) (node (lf 91880723694654925561987088) (lf 828755799051681800) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 17047437518) (lf 90167336108068) (lf 17047437518) (lf 17047437518)) (lf 3187075)) (node (node (lf 3288473613) (lf 139653412798566) (lf 3288473613) (lf 3288473613)) (node (lf 69823216705591) (lf 7969687071156861091852) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859763) (lf 972885277557784644) (lf 1859763) (lf 1859763)) (lf 9328951340)) (node (node (lf 1269787) (lf 126450683002952) (lf 1269787) (lf 1269787)) (node (lf 126457663250566) (lf 747678907372978196) (lf 126457663250566) (lf 126457663250566)) (lf 3211535) (lf 105557411561496)) (node (node (lf 15235080355) (lf 765696606900404250) (lf 15235080355) (lf 15235080355)) (node (lf 117112082825364) (lf 909809593470238742) (lf 117112082825364) (lf 117112082825364)) (lf 3227975) (lf 1116978477548617756))) (node (node (node (lf 1122313) (lf 119859653066816) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578646) (lf 855758701360300040) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007331) (lf 891803991053746214) (lf 15504007331) (lf 15504007331)) (lf 9059893259)) (node (node (lf 3422740499) (lf 8043735279319965663286) (lf 3422740499) (lf 3422740499)) (node (lf 1144019321196298414) (lf 7969759128750899150860) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 7986667575) (lf 1106026)) (node (node (lf 10478164982626875817996) (lf 116555346788436) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 58829174300739) (lf 7453367392674450538516) (lf 58829174300739) (lf 58829174300739)) (lf 3195163) (lf 17046683672)) (node (node (lf 88859811084653856798556166) (lf 666607514862911496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48934106505241) (lf 972878684917268506) (lf 48934106505241) (lf 48934106505241)) (lf 3473749) (lf 819240)))) (node (node (node (node (lf 1106053) (lf 12885426220) (lf 1106053) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 675614716265152520) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033349713947) (lf 7969885240535582031904) (lf 50033349713947) (lf 50033349713947)) (lf 3457381)) (node (node (lf 1400971) (lf 126458065109076) (lf 1400971) (lf 1400971)) (node (lf 9076653869361651826838) (lf 6124985642184786214924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135805189808295) (lf 107757508788272) (lf 135805189808295) (lf 135805189808295)) (lf 126452897726488)) (node (node (lf 116558702747794) (lf 1144016568389910586) (lf 116558702747794) (lf 116558702747794)) (node (lf 14161584323) (lf 6272568606372032331796) (lf 14161584323) (lf 14161584323)) (lf 208915397509212) (lf 123154362794056)) (node (node (lf 35736342732825) (lf 1035947767908565082) (lf 35736342732825) (lf 35736342732825)) (node (lf 1695947) (lf 7453223278585886048278) (lf 1695947) (lf 1695947)) (lf 3326251) (lf 7114358808))) (node (node (node (lf 1089541) (lf 1117012562409111596) (lf 1089541) (lf 1089541)) (node (lf 4228259887) (lf 828752500516749320) (lf 4228259887) (lf 4228259887)) (node (lf 6510321693) (lf 972867685371478052) (lf 6510321693) (lf 6510321693)) (lf 3391859)) (node (node (lf 1187975) (lf 139652607492186) (lf 1187975) (lf 1187975)) (node (lf 105015911211163) (lf 828744804203675660) (lf 105015911211163) (lf 105015911211163)) (node (lf 958515) (lf 108863999836230) (lf 958515) (lf 958515)) (lf 100064618266664)) (node (node (lf 48929945346069) (lf 1144019866924908608) (lf 48929945346069) (lf 48929945346069)) (node (lf 116561454579844) (lf 720657309608706068) (lf 116561454579844) (lf 116561454579844)) (lf 3547567) (lf 139647305891926)) (node (node (lf 1335331) (lf 666607519896076296) (lf 1335331) (lf 1335331)) (node (lf 48933972254741) (lf 882806692101259286) (lf 48933972254741) (lf 48933972254741)) (lf 3506491) (lf 119857237147676))) (node (node (node (lf 11074183301) (lf 116560715481146) (lf 11074183301) (lf 11074183301)) (node (lf 3959873587) (lf 882780298319101960) (lf 3959873587) (lf 3959873587)) (node (lf 1585320401323098144) (lf 101166210220070) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3416479)) (node (node (lf 3288604689) (lf 837769591081353270) (lf 3288604689) (lf 3288604689)) (node (lf 140200686117051) (lf 7305631306099873546252) (lf 140200686117051) (lf 140200686117051)) (node (lf 958565) (lf 118754638495824) (lf 958565) (lf 958565)) (lf 12214951990)) (node (node (lf 85232590957989897410068490) (lf 119853881704520) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 40136939708425) (lf 7969759133148945661972) (lf 40136939708425) (lf 40136939708425)) (lf 3326223) (lf 5771722776)) (node (node (lf 55528357437477) (lf 6272523563778688778248) (lf 55528357437477) (lf 55528357437477)) (node (lf 65426780905495) (lf 6125039693076896153626) (lf 65426780905495) (lf 65426780905495)) (lf 3457353) (lf 105557411594280))) (node (node (node (lf 79791760533807327459983364) (lf 12885770304) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015777091751) (lf 882780299124572168) (lf 105015777091751) (lf 105015777091751)) (node (lf 13134604253569890156580) (lf 101166478655530) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 85771235328024)) (node (node (lf 12013707411) (lf 1144014369366655030) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028256) (lf 972854491231944716) (lf 175926223028256) (lf 175926223028256)) (lf 17114783975) (lf 17046757502)) (node (node (lf 88521223397517) (lf 9150566961834990714964) (lf 88521223397517) (lf 88521223397517)) (node (lf 981897982089117834) (lf 909808493958610964) (lf 981897982089117834) (lf 981897982089117834)) (lf 3440925) (lf 864793387331960856)) (node (node (lf 127005875364007) (lf 7305577260705321746440) (lf 127005875364007) (lf 127005875364007)) (node (lf 53332287332377) (lf 7969732118148251156512) (lf 53332287332377) (lf 53332287332377)) (lf 3408215) (lf 17046683688)))) (node (node (node (node (lf 1597573) (lf 14630469676) (lf 1597573) (lf 1597573)) (node (lf 102266259726474) (lf 7305604282303086018568) (lf 102266259726474) (lf 102266259726474)) (node (lf 104576584816600607743361050) (lf 7010510435711887654948) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3408231)) (node (node (lf 80999653353768227677749252) (lf 14630469718) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 136352328261814) (lf 7010429357724455305228) (lf 136352328261814) (lf 136352328261814)) (node (lf 61030076801099) (lf 118753162035248) (lf 61030076801099) (lf 61030076801099)) (lf 139647305891864)) (node (node (lf 47830433718291) (lf 9371981919621785370682) (lf 47830433718291) (lf 47830433718291)) (node (lf 15235342531) (lf 675621313334919188) (lf 15235342531) (lf 15235342531)) (lf 1720444884832141374) (lf 116557561380948)) (node (node (lf 87045020344130017658339344) (lf 1117012562409242714) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1728595) (lf 7231871356900223533078) (lf 1728595) (lf 1728595)) (lf 3178801) (lf 10469310492))) (node (node (node (lf 4630585349) (lf 12214403126) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 7969732104954111623176) (lf 4228243495) (lf 4228243495)) (node (lf 15101288655) (lf 909828290805055524) (lf 15101288655) (lf 15101288655)) (lf 3252619)) (node (node (lf 1695883) (lf 136354475212896) (lf 1695883) (lf 1695883)) (node (lf 104466155389082) (lf 675616915288408076) (lf 104466155389082) (lf 104466155389082)) (node (lf 1007715) (lf 111063023337546) (lf 1007715) (lf 1007715)) (lf 9060401192)) (node (node (lf 18143619751945) (lf 981901273039798344) (lf 18143619751945) (lf 18143619751945)) (node (lf 56630687899719) (lf 738671705970737172) (lf 56630687899719) (lf 56630687899719)) (lf 3227913) (lf 1035951068658057312)) (node (node (lf 3422871587) (lf 74775045734408) (lf 3422871587) (lf 3422871587)) (node (lf 102762974726248130400518164) (lf 972878684648833046) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3375425) (lf 10469851164))) (node (node (node (lf 73735) (lf 12483067962) (lf 73735) (lf 73735)) (node (lf 12550824099) (lf 855785093397463048) (lf 12550824099) (lf 12550824099)) (node (lf 15101264032) (lf 882806693175001126) (lf 15101264032) (lf 15101264032)) (lf 3539325)) (node (node (lf 10805715085) (lf 864791189785149494) (lf 10805715085) (lf 10805715085)) (node (lf 105015911309487) (lf 7969732107153134878732) (lf 105015911309487) (lf 105015911309487)) (lf 8121147495) (lf 1138760)) (node (node (lf 837755303000948874) (lf 7114358856) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 48933703852101) (lf 972858889278455828) (lf 48933703852101) (lf 48933703852101)) (lf 3162391) (lf 14227767320)) (node (node (lf 11074289796) (lf 630578719991365640) (lf 11074289796) (lf 11074289796)) (node (lf 53332287348821) (lf 7305631313796454940698) (lf 53332287348821) (lf 53332287348821)) (lf 3457357) (lf 12214255656))) (node (node (node (lf 79174032212100) (lf 704584) (lf 79174032212100) (lf 79174032212100)) (node (lf 135802102669479) (lf 891787498379329544) (lf 135802102669479) (lf 135802102669479)) (node (lf 56631493189671) (lf 909828291207708714) (lf 56631493189671) (lf 56631493189671)) (lf 1105944)) (node (node (lf 14161207443) (lf 1035927976699265078) (lf 14161207443) (lf 14161207443)) (node (lf 106115624272032) (lf 909828289194442764) (lf 106115624272032) (lf 106115624272032)) (lf 1693419988264583256) (lf 100064618528822)) (node (node (lf 87971467575444) (lf 1144030862041186388) (lf 87971467575444) (lf 87971467575444)) (node (lf 6241738765) (lf 972858890755178516) (lf 6241738765) (lf 6241738765)) (lf 3277089) (lf 116553870278680)) (node (node (lf 1035927981531652230) (lf 666607519023661064) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 66526963769417) (lf 747685504442744864) (lf 66526963769417) (lf 66526963769417)) (lf 3391835) (lf 1035930175722176552))))))
set_option maxRecDepth 524288 in
private def p21321 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x145a32ac65d0a2d18f632a85168c77196c28b46358cb2145a262c63d0989172e31d84c48a5b18d426243118b960c4200ac52d002914ae29580148a4f149c00a4da181a2017c6d0423d8552063c11e82d09aab018c6aa4d6f81da01846b74d978a26365a28fc50f0a3d346e04b8d1a9a3b025c68e40ab812602aa0fcc06b03f10dce04c837283fb01ac0fe41fb80d607ea0ffc06b03fd086e04b821a843b025c10e421f812e087a110c0970441021603380848153024c0544ce5812a33920b0c09502c1057e04a815e869b01b41a6434f80da0d3a680c31b1a0133f60278cfc840301ac1004da19b4201d22cdc6330b3535ee0698d7a9b7f080c12840a58126037c0524dbd88ba06c26ddc45d03650d4603683509b73142c2074db788ba1132683cd07089916ee30385ba8bb716f42ed456d8c9e15b26dac08b019e08a4021809e99e3039c09981268aa702ec2274417882e105467840b38aa602ca6b2c04900ce3592097c3a719e501f6012801d00f901fe034807f003604ba043c04f010d1f760638029025d1f563eb87d505921f726d9c5cd0a7514be02f80910a5e36aa1b8c30b06e107c60f880b29aab08ec6aa4d7d816635f4094437781320dda6d8c2690ac936be24f8cf09b5336a41bb455581661554303862f095d36ae1c4805f061636aa6d6c05f1b570d6c1a145518aa202ca6d4c027018d15462a8853f00f1155e2ab80b29b4f126c1524411878e10426bfc05f027204a21b8c4a106e115362a680b29aaf355c0f74d618a160a7a31bc6570c6e13123fcc2c90ff1174e02f8205007a01d22d1c53f0b45161609c80d1040e08d42b2c05f0aca181c2c281ed001e00146b0456580be150c2b28d7e83e3174c0f84d69802a02cc6b4852a9b4b01a4079812e9b4701a409745d58b7a17522a7c54f0165042601d805f01a2059c03b855b021136866c4819e9b3f09dc1804d73838635ca096c0690259152629f85489b2f10ac1d3841a8427023c10945b389aa365a2c5c24b05f114ce299858a8b2b195c2d9454b8b2a181c2a54d9d8a02366e28b86430cae19526b1c0691ac5366668c84569b2f13742804d958cca17fe32b85fe8c8b191c3224d938aaa02ca6c8c5fb0c1e19aa2f5c6570bd5363e0d583008a3f139c28f40a381be028a330c6630cc235122adc55b0ca214f22c7c64f0b1d36360268d0c8b0718fc2c14d8b84f204c26c4c57d0a7f18fc29f413180d204c26bdc063040e35ea041c0670096020a6c3c139033d04ae03080b31afa04aa2d8c6630b610dd604c8374814f024c0534d81809633f26bdc03b00e933c6262851719e218d229cc5390a3d35de26a85391a89164632885908ba735ec2c1458183560c0a298c0631b0114be2ea80b30a62155a294c5810b0a14a4297853b0ba635da6c2c551016535de6bb80789b070c1c05983430aa2173e31f85ce9b0306f40f74d7f80ea000c09345a1809a33e22a3c09f049e151c32885a09af335e405945618c7e15826bec5611af718fc2a84d798aa6158c09345a58a5e16926bbc0070685028e049817b0145157e327855e9aeb018401e80d10272354e03a80b31aa614ea6b9c24900d609dc0fc45718c5a15c26b8c0930149357e6af85809adf06340934d6d8c9e16022b7c6510add35ae1cb844e8b9b193c2e64d698ca2153a6b3c57b0341359606e807c9ac703cc0964d61824e01d42af8d5f8c9e14ea6aec6510ab5078e04b81e299ff026467f4d5b8a5e16126acc6650c4b195c3124d578b0a02cc297855483c7091c10f41db83b600740f14163812a058a6aac1bd03d9058e07d81629aa7193c2a640a380a2028a6a8c0b905dd353e0358249038607e26a6c3c70231352e03683130699352600f803303b114e633085390ca7194c28b45af812a058a29bc5370b5d073e0e681cf09a5351e21b819908ad351626e8d349a8713ac19f83d89a830bac69fc0c5089934f627a829b0a1934ee0e4803480a7014c0ee4d3989d2147a2d3c6630b4d34de22a85eb0cae182269ac50f0a3d14ce29985c28c73049413745fd8c7213122bbc5770bdb191c2f645758bfa198c2ba456989e2149229ac5350ad134ce03983ef143134c617d850b08bd16de302860f0b6d34be2f48d2d8cc617f2695c1ab08bd16ae29985ab04dd34a620d84c50c02191c31c4d278bd217d633185f49a4b0af415f825f0439348e269802f006211c2690c4ef07d6347e09283da9a3b091c10d4d1b848a087268cc6450c8e182a68bc4d907c20e841dc4d1580620cca689c0590675344615e82c1012e0714123821c9a1f0e642234d0d80ce020a685c099072a0c6c1bb459f84a21604327859e9a1302ec2234d07817606c21a4c06d0691158e316856286970d2c245c48b091e134a682c0bf018600d2681c5170c2a191c32c41c9838e07242694d0180da0e541a44cff872e0dda67ec0e119f133ee278850c99f3019c0404cf780da0c4c1a54cf58a2e0bd432a86570b81140e27184030a0533ce217851306da106428b85fd19e3198c3294cef89aa140423a8ced8c86184e32b861299d7145c2cd86330cb533a6331866099cf135427083f10a053396081816099c713541ff850499c31354271850299bf0ebc1d8803499bb145412b82c7055508060e582450401336e2158cd98a260e9c20c436787ce0e6c1b344ff89aa13fa1b3c33f06cd) (ReplayFast.packedGroup 6 0x2f401581f9016a33e404c809508520e7c0d8844105de2f8c33d869f059e2d344f9820716b52f8e5ee86e4836300a400c8113016a06c45f186928d1b0fdc34646938d262f743964be587420f941dd4be38d020fdc0cc850b16712f7621d84ef024a0f9408383db1a4e0eea5ecc46504222f5e1b684a89703024c04a81809587024c04b809515862f8c1128be4958b0eb42144aad958a09a45888b8102da2ab2592c02902592b16049809517ae2c940b68ac4939f145404b80950562273c6e04b278c76185c2394ac78126025c04a8ac717b205b459347078e0e0b3c3a2473b8e760b3c3814b33803200ac0ef4acb82a21ce22d8c5150b61199e04980950cce2b2a56ac4e31c69199e7198b3302d62b522d5c5ab0ccd2b2e5658bdc84df14dc1374e37812602545ed8ac902da2ca271ac26f09fe14de29b864c965738141dc4acb965605b45654e3382ce05a454f4ad982d62b625eac245039607ea2d8c2110ca616c415541d383a2074c2694bad89a6074c1604b7f811e08cc6c94b57838607ea591c2b702bd2c76272851c8cc319843204b1799da140250dc46508ed28562ad80c7012a0b0238cc32f06521c62504c37b06f22a824f6cd9b19c1010658b804113f22a1c09b8a1480832c5c504804113da12844ff4041826e0102504ca090942286a58bcb1d162e04d40a18bd509422eb258bcb57027a2c5c2508b2296af2d5c2508b7e9c632aa409e8a8e9b2b365420d4659853a1432020c9e114962a345298a87019e010411284a10cb138be06f8aa6813f089404f454b86ca0d845e4409f813e152c1094e2d831a03b40a94e2b8a92027a6bac60d0ca901160228d748ab7025c12380c6876f0d8c1db855b00ed38a607380ed1521156e2ad810a9afb01846be4e27844a06f41094e2580b6077a711c05b0069388623684fb09a501f606280bb00fa07ea70fc0fb0259189e1ca86269c3b0adc12382e69a3b0adc68e4e1b894e0b1410782ba9c3312ec28d4e1788ba05fa70ac2d504b20aea6f8c2c51be1384e23184749c230e841ef83ba9c1f1874308411b81ea057a08bc11b0036045a706c24705d9382e21f83729c130eb41e44e07880e380a313c31b06a10cee307862686630cc400f833a9c0b17c432a4e03875a0f2a700c5eb0c2611cc26183b89bff0eb41e74dfd8c7618a425442ff83560bfa6fdcd1909fd37e626e84fe9bdb10b46f64df78352031a6fac3e31be7366c27f4df183260bfa6f7c465095137b61d1841e9bd7361400581ee9bd302441c8854c9bcf024c06f80c69bcb006c0ec4db380aa35c2672c3431b6601e2579c23904862bca1d2c399074a108c0d484468bfb08dc1798d930b760b42293c01b1ae111a604a84430882031c0118160874b108c6724127832209a4093410d840e08ec0de805f011e00ec6bd80e70a7614f42938d6d0b1e35746aa8531042e13b4133826908d20ab408685b5074a17f232cc23b037a19626f1c055014d3786209844696f31464227447188e2134a58ecb1d026a050c5e84b1d963a04f45bc431f863e0c742694d5f9abe07ba6efc5fd0c0210626eecd5f03d9376e01781129bb309940984dd786ca01dc2a285e70739375602880a69b9f0bac6e782ec9ba7005c6b84dd18552063c0a94dcf84b20b026e6cda30b9700c41a443118622172a6e5c399069d37266c481a09b8f0c4c6e2c3990691370e2b681549a2b0f1c68a81189b8316c43294dad86260d226bfc033066935de2a685570a76175403c8007800e0d026b3c54d1acd35d61db810a9aaf05946dd4d39860e0d0a678c2fb053901260248d708cc7037c053465f854e0bc4173465d9a5a106232dc0510155196604f854b0429195e28b85c705ed0c5e18c831709a519460258cf88c9f195430684548a8f08d410180cf008608a42a342978826113a147c28f09960a5a2a3c08b0a8d191e0318d5683e3018c0f845398a1e14e21a5c06d069514be1c7852e8a530194294463f831235d21b8c09106e1042607481088c7b143c6bb4633831233c2040c06d010118c60c48d7e8b0b06242c2462f871636b2316c05703b118562878d3880f3017c03c407580be01d203bc05f00ed01ee02f807a8953144425444a78a22129a252c51109491076289841c8833144c20c447789ae11da0a9c08d02a507b603181ec842b023c10a4155811a05520abc08d02ad0d0e0328342813f022c04f434180ca0d021a2c065068907ce03181f283df018c0f7412980c204a2093c061024d0efe26c83be877b13641de43bb89b20eea10bc08f042d140626a85008a37143c28d42ab8a2a0aaa20fc513083d106e289841a8563145415842af8a2a0aba156c5150559141626a8504877313641dc451d8a1e1472290c50f0a4111e626b847888e7135c239447589ae11d22fec6470bf917e632385f88acf191c2b3460f8c8e18522e4c6570c79166632b85988abb18fc2ae454d8c9e1532293c64f0a4d171e2e485c68b7317242dc459d8b9216722c6c5c90b1915ae2e4856a8c1b183c30646058c1e18122fdc60f0bf517c630785f08bc3183c2f045d98c1e17622bcc60f0af10c4631983108c5318cc31446218c6618822efc6330bbd175e31985d68c2f18cc30b452d8cc614b2311c6630c451876331861c8b7b16f431845e78b7a179a303c6070c5d15fe316857e8a57194429545178cbe)) (q (ReplayFast.packedGroup 6 0x1ace061844c8d2f1a5c05b81b50da2019c00b802503be1bfc342871b15120814359471b80d2019c5cc8a3f02722fda38bc20702862cfa38aca0b026e27ba37fc6ff00d601a40338a4b174a04e460046978e2a1b44035806900ce005c012829b0d2e1a145258ba503be308c62d82090dad1a5e34b86858d0a1bfe37f872b08021c4a37fc3eb07de1c5a342c6910d0a0f9c34546978da2019c54487150da201a45e9829b0dae081c64f46838cf21a5c34146bf8d7e1bfc0f4849b0e5d1c5636885178186145c28646d181861b44226470d8e161c344f8806900ce1c460998a0c8e1b01a4385806714511c2e3858139027e2c62385cb31026a2e1a384c023002e0462383c2cb0c2a0bd4336c5c70cd91c0e0ae817e8e031c5c342819d0e151bf609c813f163d1be6395819d0e191b4628586d08d2f07a434b46f5858a15a2375c2d706011b4624d86d08dab019c35e871b0daa12043698a6a8db701b403480671772298c09c8c068da302dc0368cb70db606d436886e98d2e1a1419f868a8db7019c533806b18ca01a45de86cb0dae081c64646d78cf21afc09286b68dab01ac0338a4318ae082460e46d3840e081461746d180d2019c5de8a670272302a367c06d00ce298c1028c3c8d9b005c01281de8d9701ac03482db051d1b2611a86468a5314a40f746c7899a13440ea46c5860e0d541a046bb809e3432357c49316ad1ab605d81b48d570c541bb46a989f21492350c4230b5d027e119809e86470c8c2694597816e02d418a8059006909362128d0a842b01942408091094206f410a81ef0d42161a10ac24d042a165c350c5bd095909361268ac309591a7e6d182988d331d9c3dd810711291a3e03487dc8cfb190c30984728cef0fc40928ac117a60dec5e84575883615d40b74173813a05ca339c46508e5199e19584728aef06046ea817e8673118c239838305df178430c41d9885610620b9c1730aee0ef20d8c1d7049608ba08ac2cb05ed02ae02a80aa817f357c03c4089836202fc36386f9164a02f405a8093003200ac0fc86bb022a079c0f48cf90e1207740eb8a3715b6032c5c9809517ce026461f86730df202f4044826918720bbc0c685190aaa311208ac6c70126025c6298ae3044a315a05fc1b10dae0ce435a81d9017e1b34333850d022a1b4a333c6a1080e1b2c33e850387422f7208ac0bd09e613c436882ef0daa12ac1678caa817f06c435a8b25017e1aa43578211012e19dc0928ba8817f06c435a80bf0a06104c0a881150a1a13c4227411580520064203811508ba38da281c1b1164a140c34782110132025439c87310dc210a4392839f17ba1a62281c2cf0cce140c04c8095088210a439b8727073e2f7434f46678dc2101c67d873a8a070b1428186b50e7613c4333845d0a191a3e12b80bd012e0aac2da85ed18fa0bbc27884410a1a1ca420387210d1e1a9e21d810717c91a9627b852486730ce40ecc1d90de91a8e1148ae88d1b0dec658468983ae11e219cc3390d122ab428a872d0e3e1a3421984d901260254156819303011a4e08283ba8d132ab419c86a9067206c4049802d00321b3438f8715013a0ca41998afa8cf719ec55f8379157119ee1bd837d178d0ce619c80bf088e024c0148019012a1b843444339817e0ce422346678052006408986668a0702f401581f886731b5c04c80950dc210a41cf83390126025c28186a70e461c4404e839b15da084439245038a2a19ec21985028cf71a4c3564339817e02f4016801900561b2c24d86cf067207e435886d106a21b2419781e9067e31aa281c4d91c0a140a28bc4f10899140e33d8e10855b35d422b41d98a2a06c426a86c503b2140c15686a50a2e1bf421d87010b7313846fa45b18c8613fa28bc6e10e0605440498095013a2b22156cb250362076428185b10d460ab437086e8855b135405e802b012a10c40a882570a2a2e0c28b85b9055a09a40fc8bea8d471b8435584e309aa14542178d9c8b631b140ec81b10a061a8c26a86db0dd61c8c21e821104ae16c44e782cf02a21c9c22087208dd7084412b80930052006404b843b139e2ba40b5811516a91b6e0ec86eb0e4a1b140ec81b10a061a8c04980950876027456486db08821d14383863c95970cbc262c4c5158f17c41dc46898232060a281c6b50dd5076636b81d90dc2135428a86e90856172432185030d01076636b84d5013202540ec843308561a2439085030852190438f839f0bea34820ecc4510a2a07641fa84d50a2a27b2562c32f07712ab637080bf088d1b965988b2902d22a72333c6e50cce0aa455646b58126025435a455587221552561c6071b252ab60498095155a199a51cc20504062932500c46508e906c60d882a08dcb025c56386e502d205ac59746e5958e024c04b8a9902ce2b4236dcacb0d5d1ad60d5818083b3135434486fd0e46366c28141b1964a02f405a8019005633e40fc81b117020bec36b86db0d6a076436286e503ae1bb2372c09715861b941548c1f1472081c61846e5984e2e3c1348c1a8dbf0db420c41b1964a06c435186d7003202d467c86810dc21b6c35a86e902a21b7c09286e48dbf025450080730dbd1b8604c8095158906c633d81b10dad19ee3518681020e1b820d8c6e10d461b6c014801902262c940d88681012a1ba43728151024a2c4231cc4ef0c7106c601480190226) (q (ReplayFast.packedGroup 6 0x284c08f8129088206fc08e86f707ae036428d838d03450f5e03680670122023453e8425143d068e033806d00d2284c0c4805d0a9a02cc2bd85710826019c0368069142606240118017022605940aa81a3143e0b240ae86d887570174337869b0d161a7427085b30c8233a42fa8d350a360f6411f8269071a0eac6bc41c1825201b403481c106c20d5c5e5845d182a04e433f41c1837e04a40e0867e87ab30441ad8c1285470f1c38441c18046005c6a6806d00d207041ad8bc308ba1c3a0e0cbc708ba04e460941298d2e070408e81bf02520d6c1ae83d48253070408e85170e82030c0348067054628642b185d10e7e1cac22683d70d0613fc036806b0c86184c09484988ba30cfc395456380ce29e41a98a8888ff0d6c66741c18d2e01b403381c105462a020e0c1c100da0a8c208cccd06c233420e0c11d0a2e1d040e081be87ab01ac012862d0e5e1b02151c11d0a2e0a8c3a041c183820a8e1f6872a8383009c00b8333078e0c340368067004a2a0431682a303810c36036806b18e21c7c63741c198920d9462341bf837e01b45b986cf0d9506fe0e0811d037e0c32187c2070d810c361ad86cd00d62d3c151c2050d8106fe0e0835d06b604740348b6716f6142c22e8b3701a21bf44e489cb00d62d3c5b38069163e0174345866f0d360cfc1ea83d7067a13fc32081bf054609045be41c180ce04740e085170d0a103c4fe41c180ce01ac4f5806913c627c4061805d0822279c0c4847f13fa27ec365838b06a60364285830d067e0f541eb81c1061e0a8c048808d13f227941a2c4250d550c3e033806b13d609044ff42a3831202cc6c9857f1ab60a8a0e0c06713fa27c428589b700d627ac4da81b9038206fc308864108ee13fc3a142a3831207cc132812505460bc40d241bf838206fc296430d80ce26dc03589eb00d2278c4da805d0cea1ccc186806713fd0c3624082411b0a173c1a28011061e0c34095826b04ce120e27f852d0c8111fe09d845987a61a2a208c45d13fa0d644fd4129864e1184239873c823b019c228839b0ba604744fd40098ba2173c2b18d85001204a208ec4510ba60e6c036806714fe0e6c2e9811d00ce005c01281df147904762e9839b0a2e047437d84590c1619142b3814d19c61a6a08ec5d30736145c033811d0df62a2208ec0670736145c1ee841114ee0c1c023847f14b601a40338a17031201ac52481b9137a26fc10180d70d86047223fc0670116023433789df144206640bc8670823b08d402e854f1b261b242958d5b090611fc07780f103da14b408e864109fe1a6a361c06707262a2a2e9c6970ba60e6c012872d06ba1b0c282864b0c9a18342e3845908aa10dc316806b0e5e1b4239bc46308e51b46068806b00d22f4c6398c4d0272062401e81b900ea368429d8d6d0da20bd4398c23f1b611b460358c73046a1b440f746c38e5a0d742e9839b0a2e01ac012862d0d861cbe626820518e51cb628b86fb073601b466845d3873601b45b9839b06ba174c366c6cd1689174e5ae806b169e081401e8069163e145c2e982f10d861414325860d08b2115437e8189086e36822e9c06b169e08d406981b9040a01a43968b370dfa174c29d8d6d03de12045be472d816e06d2394c35719610cde0138017066d1c9605b8dd28e271c4c5ef816b15ad1c4e0b6816715991c3e09c8c108e1b01b40348b89026a2cd2382c2b504c51bfe10286788df70ffc1f387328813145c20446db8592351236bc35306b60d6403386cf0d2e29e236ac0c3004e0dca341c06b00ce292c0348a1909f213dc29186ff0d0629c2367c027002e0cd234bc40f0a2f02dc03386970a2e1bec28586dd0daa06d4367835b06a629841e386bf0e1d1b3e285806d00d6318436d86790d9a1b3a36ac06d00ce009c00b86d50dae298a36ac067004e005c1ad83530da91c0635e8a628027004c0028ce48df71acc33f46f986c22f0a36bc35b06c20cdc65646d5866e2982365c06d0d960d6c1b08b6c8d9701b403389f706a627d235fc06900ce1c32359c5170a161afc36586b28d7f145c28586970dae1afc36a835b06c201b40348bb9195a04d41e38b648dab145c285806d00d2005c01286fb0e2604945dc849b03be1b5235fc5170a1601ac0338a430d7e1bec37c87128d7f145c285806d00ce1afc37c849b0e0a0cfc53146f9824a145c285806900ce283236bc40b0a2d0476090811d1ad11af61ad836119591a0e13487048a2f145c341868500d6005c01281df0d7a308c1048c5a8d7b081435bc207186d145e28b86bc8d07145c34280b700ce1a0c0da870114611a0e0348067143234f436b806b00ce292c00b80250d6d145e03386850d2e01ac0348017004a145c37c8d3d0d06286452586d70d6f077c51f820314b91a0e69e806d00d601a41ad872d179a31c417d8683198e01cc13486b68df302dc036806b002e00940da86f906b61ca463887250cf11be6036806715021be4387c49b0dd11be605b81b500ce28c40368a810df20cfc387849b0e7d1c3e0ce849b0e1d1cb6036806b06b61ca4638868389361a0a394c06d00d20d6c5e68139182d07ae2e9853b03d61532393c3a107711c9610281df18911c8e1e98b8c8e4330841048c588e3f01b4035806706b20d94523471b8406081452e46ff80da019c546848115011b460368cd10902335a34bc6970cfd) (ReplayFast.packedGroup 6 0xb2c30a452988663842235c46908d6029a23ec37506e60eb418a83ce88d7007400f821d018a0dca009c481002511a605c80bb043a00cc1b94459838607e2225c60f08e9104616d86a8881b075c709440983ae0f661058e1307ab184c2c443a9805e37921b7c27303f90cf60e181fc866f134414a4013802614a2188c32f143504360868ad917c108fe01c823e861f040c350404981ba0122135c46f0069099e0e58d1a847f032c715807484771c841038682823f0384042406b872e109422540698f3e1e9c0eb87ba80cf0234076818d1ad101761f283eb07e225ea013c0851a1a02ec00f8348802f137c231867d0a01003e00780170d9e01a4298835706b62f1a00bc00f00da019c367801706ae08ec013845d07a9009e007801706ae0d6c367806b18da009c09a805d023e325a11dc69700cd005e3678067004e005c11d81331b7211742e9423b80ce005c11d850b0d3508ee3678067001e009c082806d00d613f4374840d079e1324266849883cf10b41d183b881df06e407741c19aea116a0d1c42502c1049e1328e1c823f062406880e71af6081c11a853b0a7e157c6b68631067e0cf46f54067804e019c09a867e821b05b40b38ace80cf009c033800f026e1162075ce03089d019e03381c1001d030626484d10531005e0138067002e03040758135026e29a2075c0c1001e01a40338a0d06ba2efa060c027020a005c35f80b708ba06d4359840e802f030400b8067001e299c08f845d0dad030600b806714ce003c1c5802700d22834073806b1486030405b805d145219bc0c480d907361a440758561024e18cc52f8265021a02cc2bf81a503420bc40b2816705da11a450e410d80ce01ac52181e70cf103ae0338069141a06240358a4300ba008c2be8d85034208fc11d816502ce297c2b18a4e802f1b3c007835706b632c2007c00f01d6117400b810d00da3222086c67500da005c65b839b00d60c3c63040eb8cea01b40d180178d9e005a058c2a70435005e33a806d004e005c28580b1026a1a6c1ee81050a0a190407585f50d0e0f3c1cf868b09c20f62085c2651ac103ae28286430e321a5421c8e00816301b403486f91795005e208836506c6332a007c06d001e3014013806d00d2003c5c480e700d62ff408286750e1a008c6bd82350a76163c2af8127181e005c0b280b115ae1c4c591815f18060a9c71340b1804e19d4007801702ca1c9200bc06d00d22e2407381050e1a01ac5fe8d7b0a7a357401d810b076a0cdc1948c10801f009c33a803b00da01ac034813f002e0434058818903162ee45d08bcb17620d841b28d7b040e2f0c5e6853b0a7a142c6b68d5d066e0ed4085800f01d607b456a869a821b19d4013813f01a200ec036806b00d2099c6378bcb1932039c6bd82070a7611f42af84510c6219c40868cd084cf19d4013813f01a200ec036806b00d20d841cd81a10afa14fc2ae826b1af62e841338c6a84d701b40348c951762099e19b80e7076a042a086c18901ce04fc068803b0a7a15046ae857f021606841da84510811005e01380b700da005c0b2816d021a35c4583410d804e05b40b2806d016e01a400b810d1ae22aea086c165004e05b403680b700d6005c0868d7115c904360c4802701ce0594011867506c21a140b3816d027e034401d806d00ba1c944e389c515ea1a746bd82070b0a36c429d853d04d6099c582855f164618c4575808f021a14ac2a683a906de11ac188469d80da008c11a823f0476324c5918c788d0b059403680b7002e35c43894129859204a2341c205186514ae04781bd0a5519d6033806d14fe1b3c36a8a7306f229f2338c3e707da145c3a045d380da019c5158a2f06a628b22e8c08b046a033c2ab456396462872298c06900ce28441a98a1688fb04e46e4807487af06e40f643ab84223372186c4e109fd0a8e0698207046a15346be853b000601d208fc06d023e068e0d1835d037f0d6c66041a39972030e1b28cb6804f068c0df80c3004d08560de8646804f0d741ab835b004e005c19a8cce837f06fc06181a300da01a4012830d042a0d945e5862d027a1bfc623421580da33441b086cf199907ce11d85308347030c036806703462a0453f835f0d9e29ca0d1c0670346070654483530d9e29e20d1c06706b20d543678a76825319842d9411f80da019c5318a6906b2299a077c2030d91030e0df8129038203bc22e80c306a6047c03580670546291208fc38b00d2019c1518a111456062408f8a5104761b5453d8a75042a295a08fc0c1004a0872061c1c100ce06fc0948709078e29dc22e80c300ce008c00b8113023e10940bc80f181e22a1208fc0b70aed04760ae82590579030e0e08067037e1c241e38a7700ce030c0138377150a02dc00b837d014e277a078c37d13bd03be0e0806d00ce29fc37180ef0382019c0368a630a160f7437984e109fe19042fa83d9074e1b9a077c1c100ce01b4531850b0252117451680d900d2284c0c4806b148e26ec4dc805d08820f5c08e87330e6a13742d986430c8233a469a851b047e09a41c6812b1b0a003c07780f10b0618dc23e81f2823b019c0e0806d14c6142c3798067038201b40348a1307ba01ac5238a6302521174516818901b2142c22083ab09c213fc3208ce900ce01b40358a47023a08d452c411d8252110408e8d350ded0476033806d00d2)))) (q (q (ReplayFast.packedGroup 6 0x1cf444285df073607043cb473d8866248c2ef893487ef0fdc43788b30a2222041cd87630cff10cc26c8aba87ef10cc28983a3065e0fdc33f873287ef0cbc21985df06da1cf44dc83f70ea91d0626b836d0a26194c31989bd150907561b6832f03ce07542f7814f0c521d041604c27862e0cd2610c4f10cb1307e457889f18270cbc10c46cb82ba2e0c5d884291456111413083730d962b42608c8c5181f0cbc4dc4c05863e0d42374c4d70dd12a166968a84976300740178bb0980705fc0c08051023130061d084c497bf2f7c49e83eb0efd1a5e34b894b07ca1e125fec5110ca9070626c83f703812f8e099845697c306741564bdf87ce10043c44bdd87e634dc68b4bcb803a00bc08c4bb986e6007c5d8c1190cc52e0e0ae8b828307198c02a818297530e6c55d4a8586da10721ddc3bb150a0ab25d0c27705752e3657a842897130b0470682bc8d2300740178690870b089c1c24b8389a20ecc515801d0d212df61708a8a8e0f092c38345759132210444785110ae92db605d844c95ab0b5c56a4b5b85da34925aac50f0a2226ca5a6c39706e52cde05c8576966b18c445b4b319b36338442045df87460db41f9832907360ee41c185df0bdd00562b880148d3f29f40ac869e8cc705fc33181828d3f385413384f90d3d1e3e2f585c90a261304288878f0771268617086a8931b10d44a0497b8a2226824b8c3a308351e3e19489568dfb144c28889748087322c57f8c7f0086027a348c11915a10bd612582f484330e843994021812a008415f41d5885a1a42012c02503aa0864063405d8dfa158c201878f00ba25c237ec97b0dfa26324bdc96b12f60fb44a0402b812a00ac515498d92ba0f844c64b2f9b460a3a595c36d11692ca645a83e9113d2c9616b8568963f0e5c1ba46d9914222fc42386d90ec92c76453876b109a0e9c6904b1795d622fc45483eb0ed92c46289851111652c1e27184e110852c1620783c895eb0e5c2264aed95da1d741f5887e95db10041f3876095d7100c3c845d189aa174215fc2bd057e025c56c440388060fa41ff878095d32b6401a8ae582b228aa527ca7d02b2293a3c8c79107e210144a547918f0a0fb43c84a4f9b46293a56cc25f04c200d2235cd25057e02e42358ad7836a060256ac2bd09962b32568c17f0306037c0da4acf8a2614444cf48fb8a26144447d4acd85ae1492527c25905c213e45278298958f03142234ac5862a0dca561c36d06e12afe28986531a5a0db466d4abb8802070255cc4670956386c58e4745841e1d12556c1a7060128760a782bc8d3f0b5412c869e86e310ac1b8457589c615d21b8c5110ca634b431d862906e207640a784c3097a12a429c820f14392a2e27a825914f52686287851313412a16082819302fd29f612c82e1057926e628989b894f70af415d815904ce1a7a535c5f90c011cae395884c94af0fa41ff895088df13ec23784d294a310bc4564a4f84ce0aea522c14f1a49272651584cb093227241338249057d28ae16082bd1443091c10e4905920a1ee421888ac920b10ac21b87b691fb13544f6890491f323f421588f8943f13546f94a1d858a0afa50bcced09fd284e02c833493ff075c3f64615859633843208ce90c291f4621a843d0fa127e621a843d0f7127de21e87ba93eb092c67a471989561c646ac8b1c93cb096427a84d28587096416149df962e19ca4e7cac70c31272e6818672939307e424c4339918a22f446583391111271e32185eb158927161978732937f0fcc19683b88b87183c2e149bd829e083c16049bb8956139428d49b987461cca4dbc32f1c0126d60eb8cee90f70cbc392c7250bde0ee23eec03304391d160a782be8e87041c3b74741841e37ba39fc2591c2a0b5427a829b04ce0a4239ec4390a221c7a39dc46309be33ba39cc1d70fe51a5615e84ff058a1a54320448588ce12ac242473583ae1f9a0e0c19d03811cce26c8b2a8e5f17cc2b581468df71bec43d472d8336065c3b2472b89da135c6ce42ef870a0bbc23b47258c2e19ca390c4df0a011c7e19784d90caa18d431985e10c1e0e14113831086470c84191471d87c60fd44c5471988ce12ac2524713813a0e12387c32f08e51c3612c82d505791c2632a85e107091bfe0cd86568dfb0f8c45046fb895621d219cc39b06711afe35f88d28df3053c20e46f7859614e2374c51108ca1b9e68184748dc7026466f83c907960c5408780348dbb139c29c46d9824a2b5236bc3ff08061e1a368cdfb08ad16de26a84d7118d003e007871c856316dc15846cf89c215d2366c0310d97007c08c46c987d225b2361c3a712dd1b062f886188d7f0b2c42646798a1e19e2359c3e3114d1a8632185048d3b142c514469b824a34ca34bc3e111411a461d186911bd91a56674851e8d2334bc1dc46618cc213fa242c33f09091a2e6fc868789fe1a1627088aa8d070cb468b467f87e60f7c4a8467d89aa136444d46798b92190c2d94675801e1b72338c3f307be21fa337c19d0e9118ce28884651bf918c628785d389ba37ca2e8cd9b0a09162626e84e310a1161628a851110c515f6287851111a515d61f48df28ac70fd41fb876c82e710ec0b94561886215d22aec05b0669027e067809e86730cac19c452f81aa14ba29ec0630ba10dc6215841c86df0e3c1b84109827e04220e6c1cd06dd14c607d8da28a57) (q (ReplayFast.packedGroup 6 0xdc4480833904b2208442384e30b7124060e089031202295c3cd840112cd240648184d7038223444be88d30afa2404459842b0ba5240619c890112fb240c19c81c111a20964426826109ae25f458888b3085627b24bec8d1109a057456a88a7025a10d44f6876b053e04944e649798d3e1faa491c3e90c29240e19c825912062c1c57584351206144450f49038382135c19c825504b21444232890309a2076442788a909de22d41d386370bee34843b641d982ba0762481c51109ae070443c8435162e2f843b6426b88da09aa41ec3a70caa1b7430282c5143a106a38fc4dd0e3d16e631987ec86730ce457585b89077138c3194339867222f42dc833910422284270871e906f139c092852b106b36441ed469f83ae272a319c46513690ce619c81c1162d0ce619c842b0a2616e426b86330caa1814215851313da21344538d970ba6053c53e88d28c7b13743304633867216e43198a4f09ae18f421584d7157e22aa31ec42b0c6118ce19c85b909ae18cc09788428c6710ac28984d713d90eee3338880867318cc2dc81c10672158c59483bb086a22dc26b86308777207c16b869f108a338432186130a4a13dc49188b086730eec448843506710eee2dc863d077518ce31985190b72135c0e08835165210d459a48358b7218f60ae82bd058a10d431e46338c660eec2b189a1116d18ce31985b9038220d42b18b2910de185442248358c6614642dc81c10e8a224421c8b2913fd1d160ae8b888c670eec2dc81c10ac62ca421a89fe8b7316e40e084d711a204bc45445f9824a2e1a2dcc371038222d42b1c15d057a0eb43c984e98a461e5a20eca1b06da1844696841c882f0e9c1f943bb86e2158c1dd889d07ea234c0ea88b68777158c46983710ac622741fa843302ba0b0410784d50a2218d431985ed06d610a41cf83ba86e3158c0e08b550b7226bc4d2897d135610cc26c841709a20954267825f04b2240c27485c90cca17e44cd83a306e236bc3a245f99356057421489bb135234044e444178b7207042b18b55135e26944be84d9135610cc2e486650bf2266c1b88745093e105c4c745f982ba0af4162851f131d16e60e088bf0382135c2b18b550bf216e441e883b106e11941b88417106916e60e088d1038216e421985f90ca622d22fcc5f90ac6240626887928bf30574515801d057a0b140e084d70ac62d542dc84330c6a17b446a8663020a0cbc29c84bd077916662cc85c08b73070444d45639762158c2dc89791346144426a8ae5131516e65d88563112a0fd42198c390bf216e460089a1120130061fa843309aa27b22dcc5f907ea10cc26a8c0114fa053c2dc8df3097a2e0c4c24c0189aa10cc1fa8c009873057453e88c5186313542888c0193da21225d8c563175b07044634b8397fa181420d49ff89ae2c444f688448e7f1cfc282471f93fe272a2b1c56311261c7c26b88bd11421444572c4390b711c7e0e088be8aeb13bc26245638aea158c4d0871e938f27b4426471f960e271c58883f508661c7a4e3c15d14fa0fd42198ae5109a229c67083a1138d2b96288815d14fa135c4f68c1310852aee41488b50ca623422b1c575038210cc454856311a20e8443d45758382226c4d0843509ae15d24e5c4ff0e7f33b4500471f89ae37ca1f9c4ef024a0fca188c6c106210fce1f9841a8cbb197430846cb89de30020eccad50f2507060ec81c1117107660e081d91179145e16285168ca7144438f41d983b2070445688a109ae04ba28bc4e7074e365469a43f7805e2b9218dc0991b5107660ae81d915aa2aea0ecc15d038207641d686e108521e4c2788b7d15a2145c0988797022222843b2884715b2049418a831b0936220c45d832b067e2f0a0ecc6cb16fa0574232851109ae070444988a107ee211c3b284ef024a0e841f282550c6e17dc1ed41c18ca61cfc4e581c103b222ba576c32f07be08620e0c1c1157705743c984d1075a2a165d88a2a9397135c329873f1396143c54284350b9217dc55d84d70a1e10d42e4866515da26ec58ec49b11612bb626b8ac295772c744594a858ca61cfc4e5897309ae07040ae879309a20af416284350a71272e26b81c11156234c4e5812f116d272e455857d0f260e7c1d6889d08660f7c4e24339867222024dec5d90c31076645188c510921d9c1d38d210bee17fc1b681d892e3387c096802f04c228aa491c40d0fd5148649a8d590a41129e70c84a68ca7248c0e08448882f10ac3298d2d0b921994273851f1b2e105c162814f04aa0af238fc36d0e3d1d1626c85c90e8a199470c47458856172432986651a5a188c2908971094e0b143a24999826a2eca4b9c4e709d2210a49ac465094d248e0e086cb8d961e4a3cbcbad14551e4e0ae8b8c8e7b167430d4719913a226438c88968d970eb45c14691886610ac4b945f98a2614444cc45df81c2061225ac2b30ad111560f4848687ef1a4451543f394d60f6a0e0cb2503810ce61f984d7073611543c786088383070446281c1086a2df4288888510920e6c45183e708aa0fdc30584b50bf234843b341c1886a07042ef88890d9622cc44c815d075a10a41b5849b06711b2e26b851310ee0e6c55d876a8bbf177c33fc32b0c9f144426b89ca8bbf21a428884d715da2f843ae43f78736193a0e0c3b50d960fdc0e0886f12aa26643c9839b0a2219fa0e0c4330a26) (ReplayFast.packedGroup 6 0x76c25a8b2b0085003e0ea800f002a0764265852483b3070400a82bd0a4a132402383ca802b07041708c21002a09841598441025a110c1ba8308802b070400a83cb008e13a200ac01505c20fdc09681d918420ebc1e28cff05c60adc184c29f177e330c65e8c81094224244ca81250f350b8e515801d0cc500560e082e107ee04b40ec83c907a213241d78cff0cb20a7c5df8cbd196602441848015008f05d422f401580c205941538d1114562fbc62181b71c5a03b40238014813f2a3463a8ca1190e2c3c01e81b9013d07865438c9d190a2c2c01e81bb013d019e6168c4b09423142012c45f088637da007c0250996149401281c1056a385c01282b504be07042658403043a134422084cf03aa101c527829f001e25c408883c703c22344221845d06ea2e042bb8181096a2b640648d65060a0c941a78493165632ec5328c8b197e2fb46318bbb18fe0e3402f803d046606e4033402583aa07042038a4f053e003c17182bb004a11740c284c1094a0f3a260c0551bc60cd405c87dc894b1324292402583b20704015844306ea1a946e582bb04ce0af452789710a32059408883c3078e05d40bc8525098e0c9457481c5004a032426084c5094a148c1be868c8a47024455b8ae315fa2be45798061032212042aa44a5992230346348b03094a32aa262cadb06fa30ea260cc3f15fe322c6538c6318121296179854685c707640ea81c1080e293c00782e3094a11740bf8185056e110c2918d65142a02842608c27079d13061ba8407053e0ebc1e0834903b6234425a8b2b196a29946458caf18fe0d5c1118830896b309462284a1187d12960e08407001e0b8c08883c3094a110c2918a150f2e05e425a404398c606e402144b59a1a038a252c45d03810f6e23284a4867307040d586ea83ab0f6c0ea8259067213044598513096a22621edc3db03aa096412a83390982144423284d708720cbc2b1881f10260e8c27184c48ac7194c4ff43db83aa096419c83db098222421edc42f0a22135c59841d583aa22642fb8439182222ca0eac5630bee0f6c0ea881e87b7158c0ea833907b617dc45b84dd12f1158e1ed85f70672224426b889d085e18c2253c42f1be50f6e19c81d9082e0f6c25388b30a2612d621684d7138d129e20b81d903aa207c42284e30c661faa1edc3db1131105e27c82e114f50f6e0ec8891085e076444886fd09ae2ff431d86050c520db46f7820f0df20b021b8c3a71a3d0ce61b883390982129c55d889a870b02e4053433983820cc412c826104aa135c1c2857d067206ac601814f02ba158c20b843907b60e8c232857512e634a219cc331070a15f419c88a70432226219cc331070a13042be825904aa135c23284b5067210e41d1857512e62b2a2bac4d71156214419785748983098426881c102ba10a421f8bb8896b0cc41c28259096a0ce421784c0896b0964420889d10d60b2c268815d08520dac24d8718870b096412a84d7038212d42208b11163e0e144538899109a0cbc21c83a109de1314231852d8936232a1c2c44104b209542328385087214b41d1887a8a5b10e426b889f108a0cbc365438588ca135c44788411036224443e84ef06da10bc1d3832b0a5a320c30885dd070918060398a3e87b7229c426876b07b622ca260c4d710d6210444e89730ded0e161c28a1a86e30dc426045f782ba2a1220bc417111e10bc1d385f7083618043078a1b0e6a206a2fbc32b10f9158e44888b3113e0cbc1d084390e49130626b8a8502ba25ec26085630bee10b460745f7930225bc2e9c42f1079158e4bd898712ea08661978218882f10bc20b421988720862260ca8502ba0ce426081d5111d1306542814f074e135c2178b82867325ec448843906710fce27388350a350f6e21683a109de04941f983db029e17dc0bf85eb0d25128e39e822e882f25bc47984170f190dc62518370894f10bc21c89768947076424fc42f08722242235c32b0d1110ae2858bb688070b8c292437186e21d0420183a30d85100e28989c511310dc60ec8371159e25dc609898886e30dc40ec84c106710dc65be81d909ae0dc425c85110dfa23ec3c789870f2a17dc68f437183b20ce660f889083b311040e0c1c111720704462843506e210ac12c84cb04aa134419c81c103b22b3436b84d5115e100c45184dd09fe0e9c28886430c8217fc312863719d2336c251849f094d10ae21a85d28807144447e4371867207041b884030672070423585d3085618542b1899d130a13741f484ff0c8619043128ce91572147c4cb82c509f629ea30ac43303821b24348897f12da057426e86948ba7174c2b184030672135428881c10b72261456189908ba7100c19c851103821b2426a85d3119111ae2018339038211ac2b1861511f210ac498899d1246261230ac403067214440e084d50b9216e43328991125a14ac47a446b88060ce40e086c908d610cc4bf892b0c2a23c2235c1c108d60ce2364c71d0d910dc612c837088d711ac45144039342100a2dcc4d50d9d11ae1f48c3088070ce40e08371880610d46184339975a070648088bd038216e44808790838307042dc890110421c7c46041c1867224040e085b904b2095442384e3115a119428884d709fe190c31b83a71141070619c825902ba2b540e0837109a210a4370890104aa1b64162846a8b73070448088be86e3))) (q (ReplayFast.packedGroup 6 0x168c12948098fda22e40eb88208ffb057438647fb88c62c9a3fcc0d50da91f760e286f888ab13b422a479b81ea068a3cbc1d714010c86190842106ed116e14a845b1b451e5616b82fc8b6338042d8465d89a612640e7865c8f2328f41ae8c468e7b00746bf465d84920a040fc426d83d209b2127c73d0412093a216c42d07461194197847306da19723bcc05907910aae167825705551b7e1d386de8b3f0164089416b8f2205ac3bc40cf8452033c2cf479182da1de2336c93b121e0b3c47040138726004a08ac66d02291e3e098844f05b21aa23c6c01f19f11e265548b2d02d22ce23bccad302ce2b220b5c16b17b51dc60eb88c68eaf21240eb88128e7b00f439e46eb8eae05143754757947e04ec50241c9839218b210dc1d304350d161cb83448eab0e5c355424f8b46093a3a0c3350062044a39ec20900e91cd6185838f06851c9601c80768e3f006c0188334853f00cc018829e8e3b072c12281f88233012c08c471981c206d238bc31516991c4621b82ac877f10ec08383be8e1715ac2f946fd99be0f22334c6210cd11bee26a843d0cf11be602d856282f305e40b0455180be154237bc49319ed1b161c583d30d891bce070845e876f00ec1db46eb82722e62371c0d300f116ae27385ab0a3d130633684c08dc310d42e444a9842212a2136c25704d9067e068819f1b1201da0f5c06303d51b660308d788bfb062c2fe400980c2002236bc2050e2d1b561b0803f00ed1b4e26b85c88d9f10bc31a433380b20cca365c42f143d1b260d686c385ba031a359cb6914d204d45df45d3812a024c2e940bd88662f72010c095012e02f46e780208d4710d45284695885a26e2349c9250956249a348c1ab03091a3616487708d1710e44c642bf806a056415f4671842208aa330c70b14521c444f8465380e60da231bc7e706521f9230ac435118112ce67484b31a6917de16482f48bbb31dc3518c248ba702d456b45638132158a2cbc59718f62bdc1138c368b2f165c111822915dd165e56f8225185915de10882aa8aeb092c1064563862a00d22aac555167227f409c8b208aab151c50c813f1715151e09981351461148e1fc88288a430c841bb44e99b460a52262c24903f5130616482f687670ecc0ad8b4d085112d633a803484df13741378df8894f20241cd881085c70b8c5b5439f89f60e7c26944a58592235a234c43517510fde1fb87f90ff50ace1598a370da6307222dc295083b03fc269441781720baa1fcc865042223421cfc25b07f10ace1cf82b287f3097401a43f785960b3c3fe42a380c60a8a1ddc4350736116a1cfc2090406290a1c2ccdf006a043c1e5433985920b2c46c42e385c62f02184c2c70ef10b8e09a8a70856f19c45ef42b398ae1b4c52a429f84c60c5a148c059023108fe12e829083c30a9459741d587da229a0d4c88d07da22aa029c3f9080a1e22020c041105e10143ab404187da0fc43aa40158d6625141f6896e801f003c0ea81c100a600540d582d50601005600a8339038206ac1d6815d061201040bf85770302097c13086d51a02165c08880dd1b461b8c15982c5160e198445588510ede2234092832b178e28441ad8bc280a707040ea800f025e101c02988d11052222c12c870d06560c240a788b5085e1fd40eb841c825f34ac0e040678cea031a029c00f038207540d5840712e2234441488a90eda213c44581250656019c45a83ad02ba0e1418480410aee06041e3825f08d2014c5ca8baf04462eaa033c4ef074e0db4217837114d61062007c06703aa134409783cb0222003c12c83c9066a0c540208014825f019c12c800f03aa00540e0815d0dc2110422e8b3716b5027e217895680cf0754007809f06122c4426b812f00ce1a2c3218613008504be44688810ba621fa04fc309082e0052021c4650ccd00565838b1109ae005458884a71165005658384ff0c86184c26b84651be610bc1dd400f83aa005400784d10996097c12c83cb0222196414f86f30dc632f40208b2b11a101060ae8428801f003c0ea830909ae010c0e0800f002a075418484a507ee368c0d484d702ca0a9c09783cb07a20b8c26483af1bc6143432c8cff010e2a2c0ed82b704ee0104033c97b1166229c2e988d28083019c0f0809f0942315463d8aef14a628e40208229047d04be24d8309094a064c4bd83f7025e05d46d184f51516344451582c11b0214343cb82c504ee00cc107839f19fe0d3426084b50fe6075c41344c1984631446258c4d17d22e6451f8c37189208d4240818d0a5d12d626b84b50a421bec2558657085e22c225accf3116d129622f81c0861307041d6815d145600cc184412f82ea2e2200ac00f03aa135c0e08407002a0964252812f05c5129600a825903aa0704007840709ae1294097c15d0087010c454812f116912961e18259038228ac019830908ba154c2bb43099c1610a200ac1c103aa003c203801506120e160ae8e16802b00540ea81c1080e003c0888309056707040ae86e108ba0aca00ac0150382003c0ec82b508ba15da00ac1d50382101c0078015070a0b8a00ac1d50382101c0078015057a0e160ae830990f222a4427876d116a23541d38836802b07540e08407053e003c26b82a71712057415b82ed018a09241ba801500850ace0c083851a49076605c82ec80872d544cf89b30ba6265200ac16502f2) (q (ReplayFast.packedGroup 6 0x261c5818902760d641e98009001a0042058c0b1154d002609d8359001101f6249807d069d00260c483d3001102ce1c583531a7102c647c8aa5010a343405d801f06e50206493891680c72aa41ae8d73067a2a7c13e8a8f1c620f4c0c8801080c32c8c54840299b46008e0188391154602045488023070e0e3c014402381660e445518063151e008c54b806103122a4c08f89d315562a9c0098a9a80c301840118a9701622a7c1c88aa302ae06f454d80ef040e040a0dec023152e02045488243005e08540d2cd1d1531055e2408aaa8163018c5478023152e09a40588aaa8207090454a40b180462a5c1c88aa304861204058806181022a440188091047a2a92014c1571549008e011802900c62a3c1248a9f0322241a014c023048a2a64555808f04862a6c0698063151e01841248a9f0322155c2ed81030a9a15ec6c985bb018a0394017802915260bcc0de8191088e113c2288519034a0494169410381022a441c88aa3082610941b78aa48053008c1228a99011e090c54d80d300c62a3c0308249153e06442ab85db155603140408a9107222a8c01483d3155211741548447154a104c1b7402980462a6c0698063151e092454f8191048a2a64047824301ca00bc0de402381022a4408180310036008c014802f03f207ec246839e85530e5c2d1423d872e055e212837682a711ec0fd408181022aaa095c4130aa502061c88aa30726020454b8063151e0634046830b153502c60f883431535020605980b1025600bc0a9824504922a6454f8a9b010208f20a9c0b1125504ae1c88aa307262aaa058c02f016209242f281f8816302cc54d8063151e11ec54f8aab02ae0e445518393096200bc11e8a9901620e445518063151e02340c680e5048604ac1e98aa900c2364c2dd854f0ade17f4168815315260bc46ab423d87222a8c0318a8f011a0634072824302560f4c55480611b2616ec2a7856f1ba20aa411e81650bfa0bc46dd8a928963063432f415787222a8c555839300c62a3c0c6808d00c2090c0728031005e099454d80d303f21c742a78d93018a2a642b786070552055c2098377154a12845bc84b08ae302ec1a4449786f2093455243918732172a1a5c2070dc600140f641bd8256020613281fc80c72aac54d8063152e2a7413e813080c7018c05c801b037a081c1a189d301022a8a185c0d3090203bc18541bd921e034c1a580fb152202341218063018a00c41a48aa3090206f21a5c063018a03ec54880ff01fa00c40c3818f15262a7c08f82491556274c54d8a9706962a8c0098aa6842f2a9423d8626837b37640f8406380c62a7c6c58a9c80c7018c059c923154d018e55580fb1522063c24b8a9700c6023412180e5006200bc10e8a99037a0aa41c8821709422a942c880b30ae2055c2098cfe8b2300c41c383728723023412180e50b2616442b8854f02ae0e4c1c884131546342c55244978c5e246224ac495092e134a495c02f03f5246601781f8848724ac118802f03f224ac5558243123124ae54b82351535249e019834c8dc7081c371434186a6360a004c0090681248e06a80d9124524966d68aa081a7035c06989239526047c4e949198bca2a7a48bc49303f5243e1c983911546340455249098e3a023c54c490788f6197e55382451532023c54d8aab00c208c406280db071a155c2a785bd0ade12b425784a10a322a942278413084a2a4471482a902ad0946119822304a1107607e841c849f04e43be42138466088c127865f0425240e54e8d73152908de0c582370a992406717838d155523f618b8e2291f7368c54748f98d76282247bc2391555236e54d820901b608e45ea825104462a62400c0e11c5e274c3238209007a1c223bec12d151d1c2606a80788c8f0d6c1a989d319fa2a82315c2231b7d0c161828a970386036c31585cf0c0e0e4c032830708f62f545ab8a9904922dfc54f8191151e07f4317c27d15390c1e1ad862f1b560c1c0358aa486430e5c19045e584ee2a7210ac08f04290d0e101830b952a2a9c182c013048336344e9401381b60904103835b00250a1e11a8647036e06f45108a98817f000400580be80d70e2c035862b0b9e0c141a1406b8472036c1c584af0a320c141a185cf0bca0e742288b4d00d600c4548818f031a2a7c547828702590c161828b4c860f003411c80db071601942ab85e7073a10d418583071382270c384447f8efa11fc53c477d86a60d5c54446e58a2220020b5c16b0dc919b6336891f058e241a3bac66d05960b2446d43098d1a0c243be468d8d1a1dd247ac13d0286051458948f381a2361a478c8f1044e088c55a48f1955e08945c848e18ea61e9c083881a9003144c28a89188f4b28245b847a18f422ddc1be8aa68f430e043b9c37915491d461c5845306b20e723a7c0d51bad00466be800900220d02346c68d0ee51d0e3a187c28e8f1d1c3a7819d03321e823a7c801032e1e923a3c7510e9e066c3a348d98202057a252c2cb09491e2648b88f7058e24ba295c435110504360868788822b045429546ff844e089459f4437886e1bfa46bc13516c120f612c802a858720f416189d504462762161c225044e28d204ac097012a0b84161488f82d2068243dc02d00320cd241ec9d7146608a45264837806600c413148358a2210f42e44831942e19ca408c32f1135168e212844684a7) (ReplayFast.packedGroup 6 0x17340148a8f031a2a440318005152e2a6c0058281051200d45518023152a016c0038a9880b700dc0648250804700dc71780b9016e02d401181c301022a840a980b2806b00dc0148a8f031a2a446e583a50929002e01b800300f614ec2c78029151e06345488063000a2a5c54d80c9017202c44e98023006a2a640058902806b2c8c0d38e1c801706ec109400380c6001454b800b00522a3c01b80c90162274c02f8d53000600f436c8a9504ca0712005c08f011a2a64548800783963472002c06300522a3c01b80c9017202c44e9802300da001454a81b9000e14ec2a0858f1ada15fc0f68265153a002c54d8213153200d417882fb15260624479863f02ca023403040358162274c0028a95037200dc06480b900c601b4003853b1ada07b4132800b0b1e2a6c1098a9903de00a454780711c3a07ac0c68a90801700a45478005152a06e403680070a7635b40f68a9d00c600dc06480b113a6017c09c81211526153417d800a800f001454a80b113a600f40368029151e00dc06480bb00ea04e45498e2f03ba040c0358aa0800b01b40148a8f006e02dc05889d3004601e409c8a931c5e02bc29d81dd154200142c385830baa001c047809115321f7455240078162274c01b8029151e04e45498e2f03ba2a84064805f1b0a048c6e38aa306b6001c081400580da00dc0148a8f0162274c03c8139152638bc057853b03ba2a8402d800500c62a7417d8e31021607b2002c0b113a607745508037016e02d401181b7000a00d40818313154502be03180b113a600a45478079153a04e454982fb00da00dc064805f1ada002c2a68121031a07b46aa8a91036e0692005c08f011a002c54c8a91024e07b203cc06d006e032454d807905e2094c0368037019202c44e9807500f600040574079953601b40318029151e00dc05889d300e202bc0c48a931c5e01ec29d8d6d017e01e455140bf806e00a45478189152638bc0c68a9100da02ec05b80b5004602fc24b8aa0817f016c1898035036e07bc23d8cf680f700dc0148a8f03122a4c71780c90162274c36a807b1542191c6e38aa2815f2a6c0368029151e00dc06480bb0162274c02f854d1b0a354c151853b0b06001403d81ef067e11ec1a78aa280e300a45478037019202c44e9808f011a02bc54c8a91024e1592036c0b100da274a035cdad1545018e54d80630162274c0358209040e055c54a81c3152d01ae01b80c90162274c02f8029151e2a7c0c880d31b0a160c2a6853b00c602ec0778aa1017e2a5c134873103e20d2c553847b00e2040c03540bf80c602c44e980bf007a2a540e2c1c3006e02e40fc40bf80c600a45478a9f032202c44e9805f006e0324069854d0a7603bc55080b90046354c1278a9308b202fc54a40ef8162274c01f80ee81a7018c54f8029151e00dc05c80b70046023c048800100162a6455280d3152a071437c8aa102ae03bc29d8d6d03e6116454b41f384d207b20abc037017202c44e9820703f22a5a077c037019202c44e9802303ba01d471780ee81a7018c0148a8f153e02c44e9820901a62a5c13486b881a72424031ca9f00c6034c54b40bf806e02ec05f40d381a602345488091154a023c54c803701762f5454e848d09f609cc26984270a41034e0148a8f032200dc06480b90162274c02f854d1b0a14ec2e78aa701a62a6c55081dd04122a543578b57154611ec05940d380522a3c0c880b113a6017c01b80c90a9a14ec05d80b7016a008c54d80e3153a09cc13f8081152a02fe40086f7154502060e188fc80c700a45478a9f032200dc06480b113a6018c398806d840e2a6a035ccf71545018e1328029151e2a7c0c88037019202ec05889d302722a4c7178a9b040e018c5508dad15460d6c0358001001637743714063807e07741b085510a76002c6b681ec806f0204551839901022a8c05889d3153600dc54b820700c600a45478191153e01b42ad8a99046a034c05f853b0a8635b42d281f30c5611ec54a8d4906a102fe5538081154602c44e98a9b006e2a5c10381dd1249018e553815701022a8c54d8037152e08d405889d3040e034c0318aa1007e0d842a880bf0122085a031c08115460c4c0408aa30692055c0408aa30162274c54d8037152e081c0698395154a02441a6847b00c60a1c54f41dd807e0d8438441bd83122a4a031c157153600dc54b82350162274c10380d30046018c0f84157921e2aaa090c265004604843be41238046048c47d4081954e2a6c01b8a970162274c03cc013155501ae02f854d1b0a15446bb853b0b06001403d812503d9018e13488fa806f2a6c06980b113a6017c01b8231048a2aac54c808f154e0e340408aa306b601e454a81c3060a018c23d84ad09422a94712806b06822a82031c0b113a62a6c069803704622aac1228a99154e0204551835b00f22a541c6808f153a018c285849c81032a9c01b80c50dee124c55086270ee501e601e820900f2150c2d28250806f2a9c54d80b113a60204551815708f612442468aab047206f401b8209152a2a746b9845904fa2a7c1398a8f09a606442978aa5072e108418d40378162274c0818037007a2a540e7c1c303b906f605889d30a761734183415781022a8c54d80b113a62d5c54a803d0412040c2a185a511b62aaa040c4930101040e1ad870881df093c5494011839e07ea006c2391b09))))) (q (q (q (ReplayFast.packedGroup 6 0x81459f44bf93322d7a258ca0704062812257c205173512b61618597027a070a1f4c5130d9d0b461f482d0894713cc28644838742120a15cc2091495086e26982b904350f6e617850b186d0da6231836886770cec1ed44978b3a19c2111c22315b512561898570839f01340e74491871a08e425741c58cf6071455e8381179d12360998137182d11de1c6839c86d3185c2eb862108ee0da41028488890f143c28a892088ff235c52f447d8fee11d60eb882a88df10f421c87c884671bfc001408f811e08cc6c240d38496075c0694457815e11f2213c0bb035d10860dd84988837129448943b793e604f458d43a58276278a1cac74311390c26038824906110e4e040876287231db43e081071135057e46c8d2302bd0e3e45c87bb033621ca1c3c74b0f8e06743e5437181fa04b2127c15f085103360c380cc81b3139412740b784ba02da004c0d900110dbe06c875086cf10cc4df434b89ce146a1a1c4f502610d0621786de866f1ad40e0402d81961c9200cc02d00310c7e2738370804304dc2a340198032008218dc25b08dd0a36189831d079d015e02b8d3a819b03344474285806204b4142828d063d0c3602a830b862a0cd2184c4c9066d01ae035847f06ba0d641aa8a7680d701ac184836306be29fa184cccb06ca29ca035c06b19990c1e3808cb6860b131c267812285ab0444087826a850f09240ff410b886a0cbc1fa85b080db0a1c06388d1114e138403688bd07d2042c36842ab8c26135421a8667097e1722085c10b10ee01b415588bc85a726f41b342ab833a1daa151c2c704fd09b6277833f08c607a424440b1824a02c20b7c4ed04d9042e462816f09ae0a1c08588d1054618c446942a3914e042c468828700da22f4151858505ae0c040c982d0821701b445e810b0f7e1dac0cc82ab09ae0a1c592857d05590aae24d88cb0b0a0a1c0d688888217042c45342a380da22f414385b8852b049414a410b80da0704431810b058a0a1c15588d30546147a155c10b05b6213412b876b02160b6c42682c500da22f431c85a90b5a184c2fd8d2109862314333888882170c04085828700da064c0e0858500da22f4155845685a3366418642b78ad21122151c57d05461992155c60905471b4c4624295859e095c2d5428780da10d445e4281881a170c2c5427f84ae18e213ec407079509be2038da301e603fc1e54253887226da128c4d50cf106b626b84631a06199a0b9c4630ccd05be453810b818e23441f8876a818f222446288a70936232c19f84630656199c30c85d90fe61dac1f7865280db231441380c700da229c08588d11112117c203889908721a0c2f7861708d61fca085c827118a117c44483dd11a6229c273832b0e72042a036c45d0326031c46988c509ae209c45384e7035a10fc128806d02de21da036c193104e23140d5876b0f7e05cc44c8e091c0601b41294173865e0e84083817284a70eb47018429015e0dca128c439087a22643df8e09075a380c0ba8ac5085105be469857d0caa14e42bc82c50d7e0b244318259057a053c0ae87bf013a05ba0d6c8a7018e234c2be88c509ae1bc4459844f085e0e9c06281ad10ee1b7432a82c5059218144318a45083506b6063844f018a229c45983a70aa6064c41386f103561dac3df80a9013a15840a7815110c6349416a82fb109a04c40928ab6818f031c22088b3085e229c58888c509ae06b446885c90c86339c3b541ad88be222422088b3114e0e9c21788c507ba101c44c86830bd217d46a1852c818f031c0c98441116610bc58881ad058a21dc46284d70cad06b646286a50ad21aa4465872b11a1031e22e88a7088611041ba86ef0de21b240d681ab0ad21dac06380a911a210443c78677109901ae0358cd0819f080c067424f88ce12ac243422f813a10f4675822e848b135c26c894280a709141f68052848b09141f883fd127909163bf83e30f01090e15b869712821e2c1f7896a8387070c4788ab2848320dc18f421780b2345210ac293052a0924008421397f62e7409c8a4283e7138c0f8c4d51b3907be1f4830c83db0f7c01441eb8592147a0eec15d089d072e53b837b14e9071633d8bc48387026c4788b8f04522e9a0dec09b044a17720ddc31f069106e644281b7865e21f20d2c229044a306a0c8c7bd112e041c3b4417981be02a20abc2c7059e24a20a9c0e9076d051e0c0805102fd049e31a84bf08e5048e18f834c82430ce446f410b942e11e2077c0ef0216289c1028bf8821708241018a2481df2fcc511820717e1034e2518474817f22bc3f5881f081a22c205bc70d1c2a0b5407d8bd5053102ce25f8cee816314140a385350c9502be018801f0225020644881070f6d01ee04c8397018d01e65de8b67026a299a03ac6b300ea2c640a18a0c80eb04f409b89f080e31324268829280db03d42cf406b88fe0d845404063875a137470183cf07ba0c9c418406185820aec0a7851680b70b3c12b812507e209ba01bc211055500d61f1802987420cbc21c83b88047045c330400d81ea05e2005c0d70019001e346830905960b3c3bb400580aa158a001c00311ee2a6a001c0370006240405880e3006d000e0318005152e000c2f280b113a6353c54a82091535000e0028a9700c600a454780b113a6000c09c8a9d152609dc678400380522a3c00181bd000601ec2a185a50a76) (ReplayFast.packedGroup 6 0x11fe23f8bb48b871e843d28b6e8b7727a410189ea8a972f4c2a58a188b73297464f835b193506fe21e86d28187030c0df45378a6e290a2dbcc67027a2e720dfccb9037e29a229bcc6106b6319213fc4ff0a6e09fa15cc2b90e361adc51f42b998b60ae461145b1947e31341ad8c48897f16c410384be8b632d4409a8ba48b5b30f41ad8c408b5716ac5248359148d16ae1ae836518dd123e5258c7106b631ca0ddc48f037516a61a4806a86770cec500455794a62a342508a86860f0c1c2ab872914cd030e0618a6706b2298a061c35d0185052603981488b0f18742f445578d7a0d4c53045358d3a28c21fac42f0ec50e7e21e83f484d73884135839e8a5b137445543ff87fe0eec68c8ce2824f140432186450c26049a0f9c51503e5115623384ab08a910c621a81f087eb10bc3db43b3887a07ca1d5c4251ad50dc628881f081630dc4058875d07da1d821b8c0b1080a14b2058c06d0162141432186130fbe1d5c5008848854702146b280830bbd02c627184d509fe190c05885570162161c27184ff0c9a171c32085a70c8a13543f788a307ea208c0e082f505960eca058c587054602c4288857b0ba102c627184ff0c86184c33983271402144403485d108620dc405882f98e9a075c3a940b189c613fc32685c7032e02c417c4371903a1a7c3f440b189c613fc3258535024a02c40a58105041237fc3f542a389c613fc32185870c82169c2ca800f06e20eac15188150d3e1f822c3c4e309fe190c3098873140215863f181d7102d155e41a87ba88ef1cb42ab43f58ece0a8c42f43b3919211041f488ae86e3003c2c3431d869a0c741e4410b87ea042a06dc0db08ed02ce25c80b281f30f1407c428380620eca11bc28306e1033e11a80ce824f135c09341538286054a06bc0d7046d0eae3a983ab0eb5155e33787b886e7155c2b083728b4b07b422f45a3885e1faa2c9c12d1ac60ec41e5459189c6137c47f458f8eea19b22c3c06d10da216440e83ab10851616255806c8b0710d421c88928afb0a8417e457b887210f43d945718ece0fc4451456f885e22021fbc3f70fed159617286a881f303e4148441b8a2a106a2b1c071002115861cb8557875a093c07a84288a430eb4269404b80960f3a28fc2df00cd146e26682d5079504e65de813914cd12963bc83ca88af145436942998a620a6220fc50f0a2226b220dc511123510561508580870f04c45df42c7802a22320abc2c711ba0b1c0ab890a858f106c16384a511d900561c3841100290ac622b8b4c802b0ac41c38b250029031e67d8d310ad1005600a82b109e2076c20a83ad026220640e9851b0fca075c41f80c710aa21fc20f875c8a37005415884f1082a0eb40e981db103204c4488880711d21e1c4af894d0a8e107e0928211171d074e0e98220882b076c4428b1f026220643f2883f10fe22043ae806d03ae04941b68b96870f0ac420a838705c215a21c3c415056213c400a81db0cb20f7420381310382221440c886909ae06cc14e841f03ae2fd41c3819b0aad107e26388050e8e1c443d14415910a215443482b10fca20640eb824b0746031a158c88b012a1044442883f103201b441d87e482a30db41d381510562107a04ac75d012a10f44458885012a21a426b84c7032e172432b8643058a339c39086a5129d025604a852b0ac1027e1088934812b15843d8851f012a1104007842f0a350256445852f012a338442a86430c8216542d3886905463374417821112a1025628f8095107e222c40c88550882027c10884150c86339c2178948882b16543128def0d520b1415784151101147e29084410a3d15862db84c70b92190c4458ce710fd025600783dd0ac213e404a84030049158647583f111c9156e30886231269155e3c2894b11ce065c2fc454f887a153a2a8cac705cd153e21a87ca88e31bac2388bf7027a2e122a3c1d7110911c63758a2286fb2f4c5e4837917a1072e1be81cb06f60de457d41cb995e0e0457f40f1839603c41bc838113b90df65808cbb06fa32c2131c29f04c611c22a1c32707a114be445852d8eba0fc443f452192c21e1c1f8894c8a3f131c4b0894d12aa1384365451b92b21e0c1f889488a2f1cfc03644ef80aa0cd2210c4cd09a2108205bc44109f21c3405b816089db13840f840578cea015a16ac67505a901ee33a807a84d719d413540058cea00121cfc675073d136633a86fc897b19d436144978cea1b2215fc675057d0e1633a838487fb19d42ad42458cea379a0f6c6751bed06e6083875c804b19d4012401590fa091400a81b9088222144418433098e126c1fe86350c1e17b40f6840d0c6e1cda1fec433098e2bb441741b9802a06e4220868b1282251c26385b9127906e61228497110a10e402e81b9098e18d439985ed097a287c1fe41ed92b607b44a74497888200521fec95d03da254a085c439065e042c25d84bd139e11ca129c3fd04a50e8e1d18a00883310340eb824b0747125c30d401590fa0054122888511020cbc21c842d09b2126c4b14015848a131c00a8955127e256421c86350bda00d44a44015848a131c21783a3002a25144a3836d0caa181420c84bd03e10056197842d12ce005434a43a3848a250c1d18cf312bd094e12986a089b31fec263c51100d900a638786c10051107620e8da28397072c4ed40b187e202c2261cb4913de)) (q (ReplayFast.packedGroup 6 0x30c0fb81270b4a14aa087c1111a1901c613f84fd036201041e483af09a2043c08882a504ae07d40fb83851a0a02d40158cf90d1e16a403841b1808206c42e9845d170106c60418111078609fc27e8041054a0c6c0ef810f03620f7416a84b508660c942498b0503c2105c22082b30dca168c2e84325864a0c1c1b585050c861894036885509522062219c27f09fa0f0c02082a506360b5404183dd086607dc48b83070a0a190c309806d0fca0c8c500443389fa0a9408884991a02029c0e541b1907a06c210fc1c1043d0fce19187e486970f7c21983a106960fcc332866b0bd618345f18be4876f02e417343a5807e01dc3fc80d117fd08ee1db823b074a080c2cc83d3140d0e9651d83d3140908ee11d8209040e1c8a0a0c1430dae04f458a40218aaa23d41d280210282280a1d2c8f5074a279a218c745089d0ede21883d3172212bc505422b849608aa171c2e3076e050c09b8a0e88b71bcc042444586b2296a218c59918651016143856887db07a40928b1487c70d3c1a680bb0f190ef627a850c84bb097469143b389f20b6c11f42578992095a1cfcb6716c60d4c5b2404b99f2021c025422f849608ba184c4c50ad101c61848070872721cc0ce876686e3135c370432383ae206218fc01512510c4627284e7101d0bfe273850f055a37c429c42d38fd6075c40f4293894230aa119c4f50ac60a3a001c003046608a45a9428d8a1e0ab212dc0af051900be017825b05250b461918cfe858714c45c642b1880e34f212bc4cd09a2116a0abc31102ad06fe19582d302e502f61cd80bc83630964135407185d601c20acc159058102560df8041012a06c43e888b9071e0b420dfc095114506c604a89f7012a094445184e103e2144c4648441115d055e19783bc825302740d84095812a09fc4d0827f012a096412b857b087a1f0c1cf85b30c86184c094801708e6055c23084fb0a4104a619587b0812b0b0c09482b1058604a402084fd024e0cac04a412985fe04a428a8251037d04a621e81290f850bfe3d686fb10cd0b0e02087af10a610f428a81f109c221b2158c2ff13f109fe02080b084af049c1958251058d049e26a8127097612e459341f38a2a172a0d3c52f07da10143b04157887a1ef20a8c3cb094a1d041e440b7872e0ac2059c5131bbd02260b283928083010420880b70166070404486e50d46163a044c041016602dc0a881c1011213f422284bd034e055a0a8c4fd0af902de0208411016613f420a40b38082104402080b704fe27e405987e103e61f7a059c0b7008227e40a8827f04ae075c05942579026138c12b427f89fa0b0a05bc31f016e01043f0827f0d4a181213fc7df09c60b143f4874d07e209fa18fcb070082054405b825705ff11041cf425783e202cc28a81d7102902de27e80b700810546020841102a2010412b87d1109207cc42f425785ae1f44352859106e10546020841109fa010405b808902a2110c352849702af0a84181415189fa010405b882313ee1eec036884910be084412b82ff114605440ab88ae85ff13f402080b710be212412b806d1186119c2c8841b112a228c26a83e3090502de16b86a5016e0b0e1508794855f0f742a14157875a173c0ab41bf8d0a07c2059c0b3058607c2020c1bf00821dbc15786170c9222342028686855f1fdc23a8a0100d900d63fb889d10560cbc34486190be200d445541bf8082010e2d986430c2606fc02187e4837f06fc141c5b30c86184c3cb806c837f16cc32186131032010e021806c828f16cc32185830a1e1b4a020c0411191016e055865b015237fc2a940418082016c41186070c4e0ecc37685b30c861654128842f115e0eb43fe885f03560c04181806d05060b14138821104d60abc0a7814680b716cc324862109ba230c442806d090a228a020c04109aa183c020846b00b620ac2c482fe80b701040df84dd08d616cc32186410bea143c218850f108e18ac57588a10eca016c18f885d0c1222b2315c9f90da518261d6879288d723241d9c4dd0a1e10c445c41bf808206fc464810b913a042c46041bf8082160c128404180821fdc27e82a10b0206fa0d4c43904a1010602084fd0c120a842c08475076616240d484ff08d6190a1d9c0b3076511ae309846b058d0ece3d483b310591826464804189fa105402084dd0c0e0bfe319806c808313f4304804105420bfc162863c8c4f094421c88948c1f1fdc28785b30c861b843f641bf8b66190c2878607037e1e7a304c251087a1e9a303c9f704a1181627e849c8bfb20dc191429984b20a6415e45fb818a0baa2fcc23b0b3228ea210c7170851055e0ab8dfe84cf13ec133821f03a60314210423f847e2cba2f6c2db05f9179621a825086e30dc4036458f960e07c21b9cc4314d208246474157815e0dca090c12102ae0cfc2c743ff83360ffa2efc43d0e25176e5ea8ba08bb30fac6a3409381260ae42cb86b08b5316a400a45998476291c1018a58845708ac2cc82f48ab7156c50042ef86da0bba16ec2dd0d49175e0eb85ca8953119425445d58b5e060a2e7c7170e3e093a149c4f91b460a4a2e1c1e30a49004e5878af713c22c34584801315cd040e01e8102867308cc59e42c38976172a0e2c4d70ff503c62e180f1026a07120e1c1c3026a0b0a03ac12d00e90bb606282ec82431e2409082cf067224322e5c4d70dcd) (q (ReplayFast.packedGroup 6 0x2fac118808d031a3612016c397001a2d2c0168beb01d206545718c67000a000401e8c5f0152029c6b28165003e290c022815306ee156405684131b8500f60ca803b15c500b60ca8ae3000200b40b28527034500b66328c67072e10943558c5f001a2d2c002803d173a039c02285590b9a1b14016403d884a0e5c04c800101f6058c096851f165d00e66808c60805b342c630400d98ca00b40068c5e805b31946e38c61005a00fc633402d98ca003462f83c7001a317c01680011b660ccc02b8ae2805b00b457180011ba900b601c8451068a317c0418a43005a2fec63280491b8e14da016c08302ca00e40ba81ab17d60e1452180cb00be022c632802d009e0e2c1c4803d18c100b66328a43000a14ec1bd802d18c6340429b404f831a00142af856d0a9a35bc7168231059a099415382e718b90126002802d0a8215fc0664039809200e41218c668093102c01cc04918c2371c01c804918c2382468740498072319c632803f86b20f4c43f403d9a02318a01cc3c718be3194006c001070237545714005800a3192005cd6514850016006800b000a2fec0248a43014602945a5801b026a10ca006c00b000a2fec000817b169600345218135173a00e40da8da3026203fc1d982c3089100ee0008de28073002c0028bfb02f62d2c0068a4302861174633400d9aca002e0278c5f0002021c521823d0002013c62f8087001a2e740058537062600ec1a6813104ae122a005c00b02ca2b8c000804f18be021c521803918ae00f460e82b31b6a1524384403d809e317c01e8c63062a157201ec37b15c50036000804f18be021c52181350649002e000804f18be021c521800b18ce16dc0a18b4b01e6167a005c00517f600046de400580020014521800b173a04cc3288b4a80170014521800100fd00260008084800b064c037836a8003000418580c900122fec01e800518be0244521800d074a00fc29d85410ada15fc0478beb001602d40cf400b80162b8c0048bfb011e2fac0b38b4b00a2000407b80770225002e0028c5f00122fec632800b074d01de0028c5f18ca01dc0478beb02ca001462f800100122fec01e830b0192290c00683a5007e14ec2a0819f0ada15fc05ac1a118ae11441798d0918ba104c11b815501da2e72047c00518be00040048bfb007a133c26584d10616319406480b90122290c006805f074a0e0429f8ae307ae315c10d824d18a6318c1c4808e8123001420b8c5e80ef0374027c38115c500160028a4301ba2b8c0278c6480af0dec18a8c62807b062c0c48c5d046e2e72005c16d02d100160048bfb007a2e740c4806f00be000463280c91b8e31841c580e300aa315c02b853f011e314c0e8800b012202346318beb02020012005c06f00122fec6e38c6101c6315c02f803d173a0624632838b00aa015c29f800a80af01bc0008c650206071c0ef403d800200ee07e8da2801b002400084cf0996107410940098012317c05d80b9048a2b8c632837b0e2e318a004c0bb017209141ce40018672317c03b8c6701ca290c0ca8ae301be2fec0a28c6508a6315c02f830b019202d40dd8c61071631a411c80db00121d3c2f18b9d000200ec01e80d70a9a04c45a58c1d18ba061c079828b17d60c5c02b842300190ce603b8c6701ca290c0ca8ae301be2fec0a28c6508a6315c18583a50a8a179c06d8c68847b319c2db8143067105a61a38b4a81cb319406e8ae301ca0e0462f40e581ca125463040e581ba2b8c0708bfb00ee319c632841718be0dec63183150eaa08f42098beb02d2061c1b7815501ca03b4219cda317390dbe2b985e706dd0f4e1e98384882f03741cecae3068b0e04632407780ee0c7e571819598ca0dec63183810e2e317a071c19301c50336066837b17d60d14631407783760c2c06480dd01be290c1b583d718be065403b803b0649065663281bb18c2037406f836b07ae317c1c5830b019214ec2a285e7073a037c5fd8c57061603246348303032a0c3463141958472173403287351bd211ec0ca8693063d0f5e06e8a4318c20c2c064803f00ee151429f85e718ca037c5fd8c570716019418580c906f20e74631845105522fac04681870017002c634436b97f60dac52141bb817606ec6e5410394860acc0818c1c861731941858dc71a02317c1d3c37918c50c2e632853718c203741a98ae318be013e027837b0616318a1a3c16502d20d1a1c2cda517390dae109813f06710d1e3cd8bea867336945a54325842e2d2a18dc5950aed08ae164822a81a303446b3423b98e6327c1038a8883731ec40dc887c838708ec15c403187c6352c1a68031025a152a001c1c300060ce216ac01d1bb50abe2d5848e854b104c22442998fea1dc441440b3874e02ca11ac29b0bd907ae26081ea83ef09642ed829883eb135c44241e18b621e441b28359147506c61f78600834f14042d984df12c9049e55b826915c5046611a820307ad03d60c2818101ea0462087c809033a030e2b0887280c709fc27d806280e3380c1e583d107621752031c071018601b4288810f086a10bc40482d300c6110423e410f824e0abc2e840c380e213f4061832708f2185c32481a70a09030e1e883dd0a2d01c608884fd00e20c9c1e38041054a043c0d88335068e030c093852b087e15ba0d8c07104fe13f402082a5021e04441e3832710f60cd428d83130932) (ReplayFast.packedGroup 6 0x34241d781db005a371469e8131007e01d40e1865107a101d60168d3d026200fc35d8dc50386101416e873d03f1000e0018d3d1a56022c0168593007e05441d783ad1b8a031c0ed844f0386031424d81fe800734ac69e81310936000c0138d01069e352c1a680bb003e35c4006811701e1000e08b802d1a7a000c0c8800d110e0fbc59081251095000e08b80031aca00340bc802080070cc40028117007e34f400680d508b6117c03a82fb0e3a023c20282e30006023206ac117007e00b469e8d8d067a01ac06e83ed11c60f9406a40dd807a06440f48125173e2ac41c08ba281b31d5c34d85471031035600681b9097e27f2038c49b03f900fe016800d01aa34f43ef8d3d005a01c406e80df01b204c400681250fa600fc04e8179158100fe5908b8b004205b46b2803e81b31f4c69e802d001a358c03882d50c5a03640928b9901c6037c0068b8b0332117c04c40e381462b041148bb281bf01c43cf40dd801a01c40688117005a34f406e87df024a04c459040dd801a00b41f287e680e30034016807101ab0fbc3f2407181aa0cc403880051a7a1424097808681ab035469e8131179218dc1e48e0909921344168837c81b334f43ef40d59a7a00b400681250fbd02b60f18300812f076c5908b47024a0142016c02d0fd1023e10081cd050e0aea01ec759007a1eaa046c813102a0b3c415408b8d76020c1e8402d805a126c452407581aa0ae2004c009114500c61438300805b34f442181e9001a21fc451807308122072002c08b000a228c3f48d3d108633ec455881d015a01b2002c08b00ea128c69e80050fbe1f94018800c800b022c03a84a31a7a003404680a50b02116c0ed8005005a20fc3ab81b0800b07f416a8004811b128c69e80dd011634f401680d88063049419f83ef00622f346b18b74800b07f419e81ff003a02e467c80048117128c44384a3011e025c69e884b0116225c3f8850d099209f469e845b011a003204bc4a31186128c0478cfb119e135c04c8435001a0fac17f408b8946229469e84a31096022c3de884b0a060032045c3a100ea160404c85290bd217d4690800c80eb022c25180750322128c045888700ea225c06f8581012e026206fc08b011f128c45240758a1a04142648d3d00e9022e2868105099234f40458075879a1c7c35d80750019022e047808b094634f406e800103d21f9a06ec28705f9023e047808b19f622ac06e80990fee0e8444688c904da161c1b340dd811e33ec1da85810729023e045850d011e00341f2812506862efa047c08f0b021ed406dc1070019023e1da8583011e21fc451832d1146143c0e2408f811634f404c83df001a04941c3408b81ba143408284db094634f4421884b0fbe20fc424833f0116210406d83a107c20cb421d83b9011e17ba045c50d099234f413e83cd01161c7c35d807481bb33ec69e885081b7128c69e88430f56212c2c0809901b320fc0df884881af096c1a4405f89ae1fba029c57100da144402980d703e2138426f805f1149035e029857107ba0364704832701ae110406d80dd0a5a277a06ec1d510fd036e1f8807a81b310bc44f83f10019035e21a80a481ab035c0a080d5026e12c206bc4c30b7608241038b3a81ab050438a40d18fce041c3cf40cd815e284a023c5a3080e0eb40a88e07075a101c70480470841032e0ce81ea817b04043824097865202f2049c0970125032613985da816b0a1c00040998936026445d40a98b5a28da052c0991176029424d88be813301b445c880901321ba4054885c8133208410880a5117e1fb4404840d0832156c30888710956169c46080990822211a056c40d1c1e1152052c0ad1176029445c40ad84fe22e441087ed101202b420886a510e20b84125885d074601b2056c7ed104222e414188c0815307044fc40a590121cea04cc6f502dd02465b3850b16f5023e1968368811b358c34d4087853e284a038c12f00e100363b3807f00f61db4006876509361da4046875c80ff021c3b2876700f601fc3b640878ede1d74043876681171d94043c4350a1e022c3b3807b09361db203fc49b0ed21d9c006876f0ec2139c3ae81730c221874242806c80f713f403f80870edd003603d875d02e6185c324808f001a1d4a047c7210ed902360df8760801b05cc00686190bc21844311832b08821d8c03684f10d022f64216836d0eb61d7c3898403080e00943a4408b835a1da2043c06d0a220034276876080ff1db403684650b66190c30986670eb901ee24d876880ef06e40c8833f0ec10196108822a80bf018c04a4057937619a406c40518eae1f7a027c2f90ecd0126404819b018501161448010807f164c560403d820e210201dcd6501e900e64ef806c805b07a4000400d87ea10d4220876480170d9461a40098fd2075c40e400596822d6410489f0800331940008c6306f60de4571803b18bd000618f83970072002c632802d00122fec0068b4b00021144154810917d500060028c65071601940048bfb013200345a5800100ce08c401e8beb084a0dd201ec08d030e059c068402d807a317c1a980388013319401c8005007a317c0048a430ff214fc06a805f005a000401f8b9d0a6204c45f5808d008a063c62e839700f60b946db404587163614634823918ad00fe1c5802d000a00f462f800914861fe429f80d500be000422e82a900f6)))) (q (q (ReplayFast.packedGroup 6 0x1354021408f812a11440e080d50c86005c26a843501fd018e00b87ee806b37fc00540178082025400b80d50c8a03d426a80350a2a0dc41f480d1001500d606a864501ea135401a804387d200ba01ac0e7011e0dc442e4017806a018c02188cf0102005a01ac03501d206a443540e981ce03541288641087233a436d885681cf040404a40e3867e0f9c6e580e6819f0f8400a40938a1e0bdc32b84b30b7d0236381800a804b290451d848107b1004e0098015004a02340798013080e371436684431b9a023422e850b00e902360098d650a163634013808d010a343406f80b9003a0872046c0130a16004c6b2802508ba00542038d0d01060e7c00d88e101d205f2012c013080e0cc2009c0e30206371c00985688043023400a401399f609dc08186bb03b600540468cfb001a13c40ed81031b160b9413b82e1002a110c35d826508be091400985c307de12b43ec40138d7600540f082af001a110c2dc8093023200940108245019e004a010c0cd0041040e22d849b1b9601aa074c441030a0582035c06b0029026618b8a1280f70ebc236865c80770474005402f8882002e005886f005e041c03d402f805e0264006803b116e211444f82950382216a01dc00d00f600bc04c80030262101c0d5803b002a03a4477880b12d201cc092850b141903a600a832900f600bc04c80030262101c0d5803b002a21143f5889f00e604941988a1081af0c1c00a409981320054457832b02e618642f880d7093e224468b889e81af0054457809900f6035c15880a5037e227a06bc86f001722bc03d800b116e1fac03f801500e6035c42d881f01ba14cc2fb40d780f6002c03f8015005e003c1f7889e81332c7403dc8af110222d403d84df0a02190c3098172811305cc00a407b916a22bc01788b100c62244129807a81030cac00a402f801a00540848081005e1edc4378197113e022420388910d4e17cc2b581030131022644f802f10de1edc0cb87eb00e6022444880990e161a9a044c089077a1fac039889f07de00bc43787b7032e022c29a842701ae03a419f8b1c8113227c1f7802f10de1edc0cb8081108a049404484070b262efc28480ec81132244044872f0d4d0266448808907f60532040c081115e002c03f8015005e06cc04087eb0f6e0264052819b080201cc29a8d651a1a020c00d8161021a142c0b54099805e21ba040c02f10de02943db88b507fe2202017c02f008222d2017c0810132126c01784488103026400a8003080e0a6c24d802f0fd601fc08b8073010227c401386bb073d026604c8109812a22d204cc00307ba005404c84070f6e21140068891113e022435381250be61fac2b581488133026444f4107801622ba04cc01500060f7404c87b7108a00340cc85d9024a182c2b3814b020701cc3f540dd83ae15d2069c359002900e61af80148063075c06e4015858e01b401c88870956119c00a88691032221426387e507e600c419d837f01a500e624d8038802b005403640378a1630ea00ac1070206005444283f308ca223440c883f006e112c2da41038072000c1ee888503b60fcc42a800f0212040c1634109910a00e420383310372045c05f8b42820700e40018103001a00e40fa800307ba02943d881990519041e01c829b09ea126c3f281db110a0c0c17e8323023e0b6462082b30022131439e8c3b06f20c8461f4103807211bc203854e807300e4445410180a6003a01cc0391109039e0738c7081ff106c2e4408f811e106a014c463005103f6592849b0006372c00a811f01e613c4001873d06621c7c1e0802f04c5037e2ee80df04462bc207bcd9b01a900e600a80f7111a137401c809500c602fa07bc015034e1904674888d00da26ec44340f58c86035205fc32b036d002e07a8881093621bc40f81db05a602fc3f5861b04961634106800b07b503d607a80f1060503d624d81db08221014078811f05661faa079c50b060d03c6285800281db000c32c40e98a162a02073c50b000100be14d82db005d0396203800281c7000c610402f89e200bc184823e81bf17740de8227185d0376287822e81b31f0404e882881ab014c28240d188820292063c4f503ed02b6051845e812f07a4068800c811f031c04b808f0f86031c04b80d501b202b421a80dd0c86115c0e0891e81bb07bc4c940ad80c602b206cc0d5015a031c04b8063134d035606380ad012e135406a87210c86191422b88670c120fa445b40d5818e025c30a40c78bca0292056c097028e042a04bc0a515d6141432182ab0029023e0b2809480cf0b64033408d83c20abc1018205057211142fc40758cc20032038c0a5001a11dc0cc87ae807f1004156403188c6175a016c04f0d3223840eb80d0800b367c1814003893601c40188d65005a000c002800d007e34f40988083023e025c0c2819080e300b4001800d007e34f4018813100e2009c041811f002a0cfc04b848d179901c6018800316da021201fc3eb013100c669e813103b600340168003000a090c01f8d3d01b22e6451f812500e620fa002c003000a01c4704803105f60ada018c49b00ea000c0e081db00ea01c41e483d102222e0426c8d3d006202b436340719a7a023439e8070811b126c35d81db1a7a00b4098803f1a96070a03ac00302a20eb45638449075e34f4046845903f201d416a83d0811b000c0a883ad0892) (q (ReplayFast.packedGroup 6 0x5c007804901a218ec2cd81288063040407a803f0062003c085867d01fe039c16480d5087227d4058403180620cbc00b403180c600fc07480170cfa03cc435803100a501be08d806e8143076c03c804f1881027e186817701fa0a94005406983b602a4298816b00d2058204ec0e5012b020c04286bb01760f3c6f08042811f054460a40878a6a28bc0698a2c80f701ec5308153195901ee00a814d14c501be5a6800a80cf328c0aa8ca480c30124043801680bb2ef4660813d0276299c6c08c0a80b7051453140379962299c0aa8cb6805f005c31d86170a7212ec239402d81ce029402e828c801f003c0e0402b802e03542c1805d0206043407a87270bde185c34480b0801f055c00b800f07ba00bc04f802d005613440058b4d003e1b34331402b813e00ac15e82c11456091c00e8663015a060405981ec805f040c036836d085e005c23284d700de336412a86030c522f5c1078060805b010c00583c901662b1200cc3370031009601680250e1a027c068402d804a001415081db02322d046b18b930b02003404781250129009603680250e1a053c0028017023200b40a08a1a805b059402486190af203640b8402582ca036407b802f0262059400682a10206140c09280f500b62ada002c00500f60424001802d03b61a640848331017e00da002c1050d2206ac0bf83031b1e1ad469583dd013a00140508d31002e003c07180b300cd001604e81050d2206ac0bf80a7017600940ed8004804b00fc0ee4005820a1a440d5817f0606363c05380bb1aca00fc35a830f1aa20a6c002827b04e2005c08c80b1001a09ac077811d180a04fc012409d820a06ac0bf8691007e006c096812b014d01ee0728105013a1a440d5817f08be005c1ee800f061e0f3c6e3805502be0a8424e8de3066a13ec03d8aac813b03940ed8119002e020406a84790c32186c2f0859d01ca005c040803f00b601b40ae809d0bbe08b42508ae082c330f451b81531881057e34881ab1aca05fc298807482bb03940684133977a04cc605415b80860f2a0acc50f0a2600bc0734129825202c20abc03f01cd00561a9801482ab0d5c00a415386b600520a8c35d002905361b0801482970d8c00a407380e600520a4c3fb0029051e1aa8014828b0d9400a412f87de005207dc33f0029038e20985ae801710a400540b3887e002a04fc15d001501be27380b2808b0a1c124804480cb10e40ab404b816204640324049887a034201fc03f0026012400980a5009601bc28a801501c6017c04f40e381c6012c00a82f1104600341c984010b16171430683ba81c7135c025806f0a2a005404fc469001901be025806f1342003442f819d102a218414087e08097027c080803f00260704208804a813f004c037803f01c615944d08235025e051406181db043e21cc70986110c36188c2ce8853102e01b4108809f074630941168277013606946e5848101f5051635480e2825f01bc43a40e3807e004c024c1c1009500fe01f806f093900fe0978015009200fc0378013080a029442488c303d2038c451412f802a004c4fc832b010f193c03640498fde005400980a5009206fc3f4404980de1fc201fc06d002601bc27c86a905c2104404382c5025e144401f80c300d2051402484b705ee208c42f831b0b8100fe28881db002a06cc1c789d10cae24cc288800d071e00fa097c511002601bc27c86a905c2104404382c509ae051437440878b0624140978086828b2024061843700d102de603850b182d021e1d680b7049d012e043804b028a13c400985510a49021e0a281310096004c04384468153076c00a82170d76198402780a8810f000c285806f1b96005405d8085060e076c10b80a9009e03f4330404b828a13c4076814700de0514285856909e205246e5801500260eb4214815f02960edc0da804b060e021c6f18184829703f4181414989e217f45a641478026102a0a2c119002e01bc08e84630026029407f843503e501be24d8119002e1a9403782d700da280430c85e109ee170c0ed801500260294195843507360e0c1498c4e82270a842078b17188503ee6148add044a30ca037cda70936076c08c8c2f188a005c23d80130a3205140378d6515b63104036838d0226124450085bd0c361634105853d0e32359456d8bf5030e06245f38b9301f60a8c0d1837b187d051624d811903b6004c00a849b188202a4089849305650506040801680271104005801300da10bc00b867f002904de1cd8014826b09840ac412f87620972033c067054104b60ad800a802f005c46340d9802e036208ec0171199046600b82988227005c2534111802e148a086c0171021042e00b84868213005c1c84107802e0fe2081c0171151040600b887881ff005c43240f7802e213a07ac017113503ce00b883281d3005c4c140e7802e235206ac0171051034600b87c08163005c3fa4095802e1f3a047c0170f89018e00b880c80a7005c3e64043875a002a020c25909a5005e04a80d50c9a171c029804300c6005c02080b1011e2322058c01710bd023e00b808f0bee208a047c01710e5014e02980d10015014e02985b30c8233a4020808f0161014e0218063002e20e4068800b00a6264427084ff0c9a171c13f8017023a1ff416282f5126d034600b8043083e135421780f6811f04741628d448087023c05280d50c8a) (ReplayFast.packedGroup 6 0x45c009804d004e27c401a8013002e01bc003804d022e009c0188036809f198403f404d872a00f416580b101b602ca01ccca3002a3292003c013000e047c6b286bb010605f41d581ca800f001c016c01700de0cc2003c007002e00dc06b802d08ba004c0468399052d00660338a5e800f006401b8039004a004c0558d4b000e298c0808a5e800f004c055807302a6001c6524039802e00dc03d80d504823712016c01700de1b340168dc500f500b610b8016803300dc01c8017001a004c00c80fd14be11fc0a682171945006601c8013002e01bc00c804d17961b3415f801b00b200b41cc807a809b005c006845d0cc100e6009801700de0172016c01700de1b34148834900f5005e012803700b6023c0268039002e02dc016806d0185005e01b805b009a00e405b802d002e014406182cb1a6a1c1c3328823104a184c044404d8b422ccc6a483a9009a013c25a40399886034c01c8c3d1a9630ea036c45f032604543ef402d805a02fc03e402d81da233c07687f7013e02b406280b901da1fdc016807d01a207f419e873d003a33e40368372815b02b40ff80b781a201f2056c0ed0fee027e00081e901da01f40688850811f027c01b80ad01a600e4656808f005902b635d802500b600da04fc03703b6310c09b8808810f0964056405b813e021c6a5805b1971027e04f8039028a298204fccb3029a29a2047c0d3073232b2043c0d302a629a2036c06d14c6052c656406d828e0544530406580da01940a280d314d901b65378cc502a23322032ca7102a6331a027c04f08be02ec01f844c801f021c0a28153001d013e01980bb0692038439e806a8013009403680650012020c05b806a801301b401b80d90012133c04c402b945e023c60c4009806e0364032806d1a26017c01f80f90392012c26980e5039a09d403680830056002400687f7013e02943f080cb0fd100ae01b808100da0094041804f00be01ac066803701060364027805f00d603e40e4804b08be3694009817b01321cf412c8273044200ac004800d0fee011c256831101de14e2004c23b038617e40048106809f020c689804f00d5041e0a88a3c8207009402f40b780be013e366834c8007000c027400f816e003a043c087001d000e001810e8203000c09040c7818e003a07fc0030bf501c60018070808f011c00740fd80060fda07bc233001d03d600182ec81e710ac00740f184de003a003c003000d03be00187d48187000c06140ed99f6003a074c00303b1039e00186ac81cb279400740e38006350206cc509001d0356283800e81a313d400740bf89e6003a05ec003127102ce001886a8163000c3d740ad80060baa055c00305d102a600181ae814f000c0d940a1800621d204fc0030fc5027600188728137000c3bd40918006200a040c50b001d01f6286800e80f3000c3eb406f880e003a036c00f012201b40378b7302a21aec4fd406f9b8e01b600780370122142c5b8814b028e27ec5b9807d169e2d7424d805f0c6e080c5a2804d1a92003c0488b71029627ec67c80bb028e0d245b94069800621b2032c00f0a1600da031c0030369017600182e905da076422e83fd00ba04d412f80bd1805017600182e905da10c2005caf5001500de006806300d201e402e80651a02085c01b406580ca302c034806300f2017422e800300ca302c034806300f2017420581b30d5a0f0c0ba8de1001501a6001800f00ca302c0318a670a6236945b38143198201a42038ad1036501a60328c0b08ba102a032c06314ce04fc09c8da516cd018e08f80831a1a2d9c00d8da302650186039800c80bf352c18e40538f3204bc452404b80060a72024c0ed001d00d66a58b63029a2d9a013c6bb010a34345b18b670176007c00a835116c9005e27284e7114900161a880d68007003c001850b001e005c01a81170006102c002800d00922d8c025807313e2009c5b2801516cd012e00b86368093005c1984035801e005c001840b0b0203c4007403193e2054c5b24017801e000c2858017006202ac007801700061aec24d8d4b007e0f1c01880e51a0e01a200bc00f013a003c024803501ca005a024c00f0006142c24d8031015e01161a680d68063003c00182a30a16126c0188dcb01ad00c60078003078e0f04072850b0936070439e809d03b608840c182fd0606027c298804501be028415981370fb500be6a58ca3029a32a2016c00f09360d3a015c4d700be070c45140258936003a00bc03f0549003e00b803f001e039c01280d4801f03fc0078030802f005c0804025809601b200bc02f0056005c012402b8056005c021849d005a13ec0e980b10232076c006802b0092020c35d8034809301cc0888a32805b00bc0158017000a0a842c081db02322d04057802c802f0354017801700a6012403684650232050406c82ee80a71274007800d03b60464151841504ce041c0588073146500be018800f005e076c08c806d002e035424e8a010c361674088822d0136099c2078b170b2d00c600b808100c100be08c81db022500b6021806e805700ac03680f5023200b400281030742019400b402d807e0404017802d001e00fc06a80e70cfa160c28785c90b82018c07f402d814a160c33e80d1033600b2017c0f5020200c433e803f01ce014c07f82c9005d018e2fb80b0805f056401f80e7087200ba029c0d502b2))) (q (ReplayFast.packedGroup 5 0x96400c801507a2061418b84ee8003000c0038259007e002400c801503260094000801b03b60b1400b82df00c600441e883170e7a0cd402a8021043a00343fb8047095a024c03c40118032009a005c0a90012006400880710015004600c845e801f004c00c80bb052e010c1e480110045002600c808a800700fc001800f00120064013815a8013007c00480070052047c0128019004e017c1e583b11b460a5c07f839700ca03045ea802b005a00c4164800d005e1ffa018c09b012200be039812f0aad00b648e82c9017900ae07d858519aa334c0a28a82803f00240038029023e009400180a50fee01bc013805f01e20a5c1e580ff072e03040f28bd5005626c43ce8073003d00ae037802b00a61e640398556805713ac07d84670912187c2ff83408013001c014811f004a2294004806f004e017c0788297079603fc03280c103ca22ac03482c900ae2452014c003001f008c0524009814a000e00c802b000e00a404580d108a2010c0ad83c9020a07246d28dc70012003c0018471001900ae22882a480531144073844c804f009402f808300220012011c06f08bd007e07d812f15010076014809c8003031c000401b8192000200cc0810001005e13c8000802b03440034011878a284c18c80250022000406c81cd09a50046000873d1b0218b406c83c514260c640518da50042134c01f8049001a09c412c81d300ca12b4077400b801e00aa003c04b00010016000808100d5000601f8025000e000400280d6800300941a7834d060a00041428010800b00b4002400180020094068834f0016048a008c00101a2004402080ff002900160128004802b1074147401184ae0002005c2590002031407f80f6800f000406880851a1a02e400e801b03f6368c2748087051d001600b840b000203441528d3f0086004411f80e300160ad42988214800304c40128001004e001c0028015007e070405580fd0046006200ac03f004e001c00b833103820f1c00680ab01fa11fa002c1db00020acc0ff81fd018a00cc39e80048003076c01f80371aca1aec686801d003e07f404280bb01d20d440008051187a005461d4027800e009c04a8025002e009c01780af078e0112017c007014e01d2000c001002e00e41348127070203ca013c0070816005a003c0250062004c00383e3069e03d4011c02f14bd001e00b806f000e009c01e8191006200d40118077194a025c05a4023802e01bc00381170026008c23f80e9015100d600b806f000e009c01e8191006a025c00040359aca08040e780df11c1009e00b806f000e045c013801700de001c08b803116c2004c07480a9009d00c600b806f000e) (q (ReplayFast.packedGroup 3 0x640018007049600144114007801202940098007000a23242c28ca0801300040028895007e2324451858506960032003c001000a225400683e511450016000803f000a2274197800310560184004400580020094001800d00e6001c40d8897000a1032003c007001a01cc0128003065e0524004882508c613942c28473001a000c308861919d217c428e81e7077e0b1416487a700762052004c689000b0f5406e4003800600940504003800200340598149003a01a2000c003000200fc002800f16d9001600c8003000202ec01f80ea8007006408140018012002c0008011000a000c0038259002a0262008c003000e) (ReplayFast.packedGroup 0 0x401f80030fce1fbc3fb850f0fd2033c10c40038006001401288c28007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21321 : (runProg 6 (evenMask 217) (s21321,get4 s21321 0) p21321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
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
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h76 h79 h84 h90 h100 h102 h107 h111 h116 h118 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u118 (R u116 Z2905 116) 118) 120)
  have u104 := (R u120 (R u118 (R u116 Z2916 116) 118) 120)
  have u88 := (R u120 (R u118 (R u116 Z2917 116) 118) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have good : Claims4 f s21321 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5120 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,Z6748,Z969,Z969⟩,⟨Z2260,Z7419,Z2260,Z2260⟩,Z3737⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5355 u26 26) u90 90) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1378,Z6865,Z1378,Z1378⟩,⟨Z2632,(R Z7648 u28 28),Z2632,Z2632⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z430 65),(R (R Z5495 u114 114) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R Z6996 u28 28) u104 104),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4336 u107 107)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5785 u117 117),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u38 Z1937 38),Z7173,(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3498,(R (R (R Z4840 u76 76) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z5201 u26 26) u86 86) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z6774 u104 104),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R u111 Z2332 111),Z7494,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3789⟩,⟨⟨Z284,(R (R (R Z5383 u26 26) u90 90) u107 107),Z284,Z284⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6893,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2735,(R (R Z7729 u88 88) u119 119),Z2735,Z2735⟩,(R Z4056 u86 86)⟩,⟨⟨Z499,Z5586,Z499,Z499⟩,⟨(R u65 Z1703 65),Z7049,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z3235 u47 47) u64 64),Z4560⟩,⟨⟨Z780,(R Z5834 u117 117),Z780,Z780⟩,⟨(R u57 Z2086 57),Z7220,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3546,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5317 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),(R Z6805 u119 119),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u111 Z2430 111),(R (R Z7526 u28 28) u104 104),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3858⟩,⟨⟨(R u71 Z328 71),(R (R Z5402 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6913,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2943 57),(R (R Z7759 u28 28) u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4162 u84 84)⟩,⟨⟨Z559,(R Z5665 u100 100),Z559,Z559⟩,⟨Z1787,(R Z7085 u28 28),Z1787,Z1787⟩,Z3355,Z4666⟩,⟨⟨(R u1 Z827 1),Z6029,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2164,Z7261,Z2164,Z2164⟩,Z3615,(R (R Z4950 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5335 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1280 121),(R Z6840 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2507,(R Z7590 u28 28),Z2507,Z2507⟩,Z3880⟩,⟨⟨(R u71 Z365 71),Z5438,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1592,(R Z6958 u119 119),Z1592,Z1592⟩,(R u57 Z3021 57),(R (R Z4276 u26 26) u90 90)⟩,⟨⟨(R Z647 u79 79),(R (R Z5696 u100 100) u114 114),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1831,(R Z7128 u28 28),Z1831,Z1831⟩,Z3425,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107)⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z6727,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z2244,Z7303,Z2244,Z2244⟩,Z3677,(R (R (R Z5074 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5136 u84 84) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,Z6752,Z982,Z982⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7447 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3759⟩,⟨⟨Z194,(R (R (R (R Z5359 u26 26) u90 90) u100 100) u117 117),Z194,Z194⟩,⟨Z1385,(R Z6874 u104 104),Z1385,Z1385⟩,⟨(R Z2637 u52 52),(R (R Z7690 u28 28) u88 88),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4012 u76 76)⟩,⟨⟨(R Z461 u26 26),(R Z5504 u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u1 Z1666 1),Z7018,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z3106 116),(R Z4400 u114 114)⟩,⟨⟨(R u7 Z710 7),(R Z5794 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1981 7),Z7195,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3509,(R (R Z4859 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5206 u26 26) u86 86) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z6783 u28 28),Z1088,Z1088⟩,⟨(R (R Z2346 u110 110) u125 125),Z7505,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3806⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z5388 u26 26) u90 90) u107 107),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1461,Z6897,Z1461,Z1461⟩,⟨(R Z2744 u54 54),(R (R Z7736 u28 28) u104 104),(R Z2744 u54 54),(R Z2744 u54 54)⟩,(R Z4088 u107 107)⟩,⟨⟨Z515,(R Z5597 u100 100),Z515,Z515⟩,⟨(R u38 Z1723 38),(R Z7058 u28 28),(R u38 Z1723 38),(R u38 Z1723 38)⟩,Z3318,(R Z4592 u107 107)⟩,⟨⟨Z799,(R Z5855 u114 114),Z799,Z799⟩,⟨(R u57 Z2097 57),(R Z7228 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3574,(R Z4936 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5321 u26 26) u90 90) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1172 71),(R Z6813 u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u111 (R (R Z2450 u79 79) u107 107) 111),Z7548,(R u111 (R (R Z2450 u79 79) u107 107) 111),(R u111 (R (R Z2450 u79 79) u107 107) 111)⟩,Z3862⟩,⟨⟨Z334,(R (R (R Z5407 u26 26) u90 90) u114 114),Z334,Z334⟩,⟨Z1557,(R Z6922 u28 28),Z1557,Z1557⟩,⟨(R u121 Z2956 121),(R Z7787 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4208 u86 86) u100 100)⟩,⟨⟨(R Z570 u28 28),(R (R Z5672 u100 100) u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7096 u88 88),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3375,(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z6149 u104 104),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7268,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3620,(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1358,(R Z6844 u28 28),Z1358,Z1358⟩,⟨(R u57 Z2521 57),(R (R Z7596 u28 28) u119 119),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3884⟩,⟨⟨(R u1 Z392 1),(R (R Z5448 u100 100) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1602 u79 79),(R Z6972 u28 28),(R Z1602 u79 79),(R Z1602 u79 79)⟩,(R u57 Z3031 57),(R (R Z4284 u26 26) u90 90)⟩,⟨⟨Z654,(R Z5753 u107 107),Z654,Z654⟩,⟨(R Z1842 u52 52),(R Z7133 u28 28),(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z3437,(R (R (R Z4794 u26 26) u76 76) u90 90)⟩,⟨⟨Z926,Z6734,Z926,Z926⟩,⟨Z2248,Z7316,Z2248,Z2248⟩,Z3707,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5176 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z6756,Z1032,Z1032⟩,⟨(R (R Z2294 u76 76) u100 100),Z7461,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3775⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5374 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1389,Z6885,Z1389,Z1389⟩,⟨(R u116 Z2648 116),(R (R (R Z7696 u28 28) u88 88) u119 119),(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4022 u76 76)⟩,⟨⟨Z484,(R (R Z5526 u100 100) u114 114),Z484,Z484⟩,⟨Z1680,Z7037,Z1680,Z1680⟩,(R u62 (R u57 Z3129 57) 62),(R Z4476 u100 100)⟩,⟨⟨(R u7 Z722 7),(R (R Z5806 u107 107) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1993 7),(R Z7204 u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3519,(R (R Z4869 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5256 u86 86) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,Z6789,Z1129,Z1129⟩,⟨(R u62 Z2358 62),(R Z7513 u88 88),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3825⟩,⟨⟨(R u7 Z314 7),(R (R Z5392 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1472 u30 30),Z6904,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2851,(R (R Z7743 u28 28) u104 104),Z2851,Z2851⟩,(R (R Z4124 u84 84) u86 86)⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z5626 u114 114),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z7072 u28 28),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,Z3328,(R (R Z4608 u107 107) u117 117)⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5865 u117 117),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u121 Z2119 121),(R Z7241 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3589,(R (R (R Z4940 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5326 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1205 u56 56),Z6821,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2454,(R Z7563 u119 119),Z2454,Z2454⟩,Z3868⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1574,Z6934,Z1574,Z1574⟩,⟨(R u121 Z2963 121),(R Z7823 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4236 u86 86)⟩,⟨⟨Z609,(R (R (R Z5676 u100 100) u107 107) u117 117),Z609,Z609⟩,⟨(R Z1817 u107 107),Z7103,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3385,(R (R Z4761 u76 76) u84 84)⟩,⟨⟨(R u65 Z854 65),Z6293,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7279,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3647,(R Z5036 u114 114)⟩⟩,⟨⟨⟨Z156,(R (R Z5345 u26 26) u90 90),Z156,Z156⟩,⟨Z1368,Z6852,Z1368,Z1368⟩,⟨(R (R Z2556 u114 114) u117 117),Z7614,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3899⟩,⟨⟨(R u1 Z402 1),(R Z5467 u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1606,(R (R Z6982 u28 28) u88 88),Z1606,Z1606⟩,(R u121 Z3045 121),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨(R Z677 u30 30),(R Z5759 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1897,(R Z7147 u104 104),Z1897,Z1897⟩,Z3446,(R Z4799 u76 76)⟩,⟨⟨Z942,(R Z6738 u28 28),Z942,Z942⟩,⟨Z2252,Z7398,Z2252,Z2252⟩,Z3713,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5196 u26 26) u86 86) u90 90) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1060,Z6760,Z1060,Z1060⟩,⟨(R Z2316 u47 47),(R Z7479 u104 104),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3782⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1393,Z6889,Z1393,Z1393⟩,⟨(R Z2665 u119 119),(R (R Z7713 u88 88) u104 104),(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5562 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),(R Z7043 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3211,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨Z771,(R (R Z5824 u114 114) u117 117),Z771,Z771⟩,⟨(R u111 (R u71 Z2021 71) 111),Z7211,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3528,(R Z4897 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5302 u86 86) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),Z6797,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z7522 u28 28),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3837⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1490,Z6909,Z1490,Z1490⟩,⟨(R u57 Z2938 57),(R Z7750 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4131 u84 84)⟩,⟨⟨Z551,(R Z5643 u117 117),Z551,Z551⟩,⟨(R (R Z1763 u102 102) u114 114),Z7078,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,Z3341,(R Z4636 u117 117)⟩,⟨⟨(R u1 Z814 1),Z6001,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2157,(R Z7250 u28 28),Z2157,Z2157⟩,Z3596,(R (R Z4945 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1274 121),(R Z6832 u88 88),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7581 u88 88),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3876⟩,⟨⟨(R u7 Z343 7),(R Z5422 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1584,Z6942,Z1584,Z1584⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4258 u26 26) u90 90)⟩,⟨⟨Z631,(R Z5685 u100 100),Z631,Z631⟩,⟨Z1823,(R (R Z7118 u28 28) u88 88),Z1823,Z1823⟩,Z3412,(R (R (R Z4784 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z6720 u88 88),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z2210 u47 47),Z7295,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3658,(R (R (R Z5064 u84 84) u86 86) u107 107)⟩⟩,⟨⟨⟨Z164,(R (R Z5350 u26 26) u90 90),Z164,Z164⟩,⟨Z1373,Z6859,Z1373,Z1373⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7636 u88 88),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u65 Z422 65),(R Z5482 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6992 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z3057 121),Z4316⟩,⟨⟨Z683,(R Z5768 u114 114),Z683,Z683⟩,⟨(R u38 Z1925 38),Z7159,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3456,(R Z4825 u76 76)⟩,⟨⟨(R Z964 u84 84),Z6742,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2256,(R Z7412 u88 88),Z2256,Z2256⟩,Z3719,(R Z5088 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5122 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,Z6749,Z971,Z971⟩,⟨Z2261,Z7427,Z2261,Z2261⟩,Z3738⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z5356 u26 26) u90 90) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1379,(R Z6868 u119 119),Z1379,Z1379⟩,⟨Z2633,Z7661,Z2633,Z2633⟩,(R Z3990 u76 76)⟩,⟨⟨(R u65 Z431 65),(R Z5497 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R Z7000 u28 28) u119 119),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,(R (R Z3094 u28 28) u64 64),Z4340⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5788,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R u38 Z1945 38) u54 54),(R Z7178 u28 28),(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,Z3501,(R (R Z4841 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5202 u26 26) u86 86) u90 90) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,Z6779,Z1077,Z1077⟩,⟨(R u111 Z2334 111),Z7497,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3801⟩,⟨⟨(R Z294 u86 86),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6894,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2738,(R Z7733 u28 28),Z2738,Z2738⟩,(R (R Z4060 u26 26) u90 90)⟩,⟨⟨Z500,(R (R Z5592 u100 100) u114 114),Z500,Z500⟩,⟨(R u65 Z1704 65),(R Z7052 u119 119),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u111 Z3256 111),Z4564⟩,⟨⟨Z782,(R (R Z5839 u114 114) u117 117),Z782,Z782⟩,⟨(R u57 Z2089 57),(R Z7222 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3547,(R (R Z4909 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1149 7),(R Z6808 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u111 Z2435 111),(R Z7527 u28 28),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3859⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5403 u26 26) u90 90) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1499 u125 125),Z6918,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2945 57),(R (R Z7765 u28 28) u119 119),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4182 u84 84)⟩,⟨⟨Z561,(R (R Z5666 u100 100) u114 114),Z561,Z561⟩,⟨Z1788,Z7087,Z1788,Z1788⟩,Z3357,(R Z4686 u114 114)⟩,⟨⟨(R u65 Z840 65),Z6031,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2166,Z7265,Z2166,Z2166⟩,Z3616,(R (R Z4951 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1282 u90 90),(R Z6841 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2509 57),(R Z7591 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3881⟩,⟨⟨(R (R Z386 u88 88) u104 104),(R Z5444 u100 100),(R (R Z386 u88 88) u104 104),(R (R Z386 u88 88) u104 104)⟩,⟨Z1594,(R Z6961 u28 28),Z1594,Z1594⟩,(R u57 Z3022 57),(R (R (R Z4278 u26 26) u90 90) u107 107)⟩,⟨⟨(R Z651 u79 79),(R (R Z5698 u100 100) u117 117),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1833,(R Z7129 u28 28),Z1833,Z1833⟩,Z3427,(R (R (R Z4791 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),Z6731,(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨Z2245,Z7308,Z2245,Z2245⟩,Z3689,(R (R (R Z5075 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5149 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z6753 u88 88),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R Z7448 u28 28) u104 104),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3760⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1386,(R (R Z6877 u104 104) u119 119),Z1386,Z1386⟩,⟨(R u116 Z2642 116),(R (R Z7691 u28 28) u88 88),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z462,(R Z5509 u100 100),Z462,Z462⟩,⟨(R u1 Z1672 1),Z7023,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z3117 116),(R Z4422 u100 100)⟩,⟨⟨(R u7 Z713 7),(R (R Z5796 u107 107) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1984 7),Z7198,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3510,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5207 u26 26) u86 86) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6785,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u62 Z2351 62),(R Z7507 u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3821⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z5389 u26 26) u90 90) u107 107),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1469 u30 30),(R Z6900 u119 119),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2836,(R (R Z7740 u28 28) u119 119),Z2836,Z2836⟩,Z4092⟩,⟨⟨Z519,(R Z5611 u114 114),Z519,Z519⟩,⟨(R u38 Z1724 38),Z7059,(R u38 Z1724 38),(R u38 Z1724 38)⟩,Z3319,(R Z4594 u107 107)⟩,⟨⟨Z800,(R (R Z5858 u114 114) u117 117),Z800,Z800⟩,⟨(R u57 Z2099 57),Z7230,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3575,(R (R Z4937 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5322 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,Z6814,Z1193,Z1193⟩,⟨(R u111 (R Z2451 u79 79) 111),Z7553,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,Z3863⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1560,Z6923,Z1560,Z1560⟩,⟨(R u121 Z2957 121),(R Z7798 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4216 u86 86)⟩,⟨⟨(R Z571 u28 28),(R (R Z5673 u100 100) u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1814 u100 100),(R Z7097 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3378,(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R u65 Z849 65),(R Z6151 u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7273 u104 104),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3627,(R Z4995 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5342 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1361,(R (R Z6847 u28 28) u119 119),Z1361,Z1361⟩,⟨(R u57 Z2524 57),Z7605,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3885⟩,⟨⟨(R u1 Z395 1),(R Z5452 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1603 u79 79),Z6975,(R Z1603 u79 79),(R Z1603 u79 79)⟩,(R u57 Z3032 57),(R (R Z4288 u26 26) u90 90)⟩,⟨⟨Z657,(R Z5754 u107 107),Z657,Z657⟩,⟨Z1871,Z7141,Z1871,Z1871⟩,Z3439,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩,⟨⟨Z935,Z6735,Z935,Z935⟩,⟨Z2249,(R Z7322 u28 28),Z2249,Z2249⟩,Z3708,(R (R (R Z5080 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5193 u26 26) u86 86) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,Z6757,Z1044,Z1044⟩,⟨Z2295,(R Z7463 u104 104),Z2295,Z2295⟩,Z3776⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5375 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1390,Z6886,Z1390,Z1390⟩,⟨(R u116 Z2649 116),(R Z7698 u88 88),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4024 u76 76)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5531 u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1689 65),Z7038,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨Z758,(R Z5810 u107 107),Z758,Z758⟩,⟨(R u7 Z1996 7),(R Z7205 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3522,(R (R Z4877 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5275 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),Z6794,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 Z2360 62),(R Z7515 u88 88),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3830⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1484,Z6905,Z1484,Z1484⟩,⟨(R u57 Z2933 57),(R Z7744 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨Z547,(R Z5632 u114 114),Z547,Z547⟩,⟨(R (R Z1760 u100 100) u102 102),Z7073,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z3333,(R Z4614 u107 107)⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5871 u117 117),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u121 Z2128 121),(R Z7244 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3591,(R (R Z4942 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5327 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1207 u56 56),Z6825,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2472,(R Z7568 u28 28),Z2472,Z2472⟩,Z3873⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1578,(R Z6936 u28 28),Z1578,Z1578⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7826 u104 104) u119 119),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4240 u86 86) u117 117)⟩,⟨⟨Z620,(R (R Z5678 u100 100) u107 107),Z620,Z620⟩,⟨Z1819,(R Z7107 u88 88),Z1819,Z1819⟩,Z3386,(R (R (R (R Z4768 u26 26) u76 76) u86 86) u90 90)⟩,⟨⟨(R u65 Z856 65),Z6713,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2198,(R Z7283 u104 104),Z2198,Z2198⟩,Z3649,(R (R (R (R Z5057 u26 26) u84 84) u86 86) u90 90)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5346 u26 26) u90 90) u114 114),Z161,Z161⟩,⟨Z1369,Z6856,Z1369,Z1369⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7623 u104 104),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3918⟩,⟨⟨(R u65 Z415 65),(R Z5469 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1614,(R Z6983 u88 88),Z1614,Z1614⟩,(R u121 Z3046 121),(R (R Z4306 u26 26) u90 90)⟩,⟨⟨(R Z678 u30 30),(R Z5762 u114 114),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z7153 u104 104),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3449,(R Z4800 u76 76)⟩,⟨⟨Z943,Z6739,Z943,Z943⟩,⟨Z2253,(R Z7400 u88 88),Z2253,Z2253⟩,Z3715,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5198 u26 26) u86 86) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u86 86),(R Z6763 u119 119),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2318 u47 47),Z7489,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3783⟩,⟨⟨Z247,(R (R Z5380 u26 26) u90 90),Z247,Z247⟩,⟨Z1427,(R Z6890 u88 88),Z1427,Z1427⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7714 u88 88),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R Z4042 u76 76)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5573 u114 114) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),Z7044,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z3232 u47 47) u64 64),(R Z4494 u100 100)⟩,⟨⟨Z774,(R Z5826 u114 114),Z774,Z774⟩,⟨(R u38 Z2041 38),(R Z7216 u88 88),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3531,(R (R Z4899 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5308 u86 86) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1141 7),Z6799,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2367 62),(R Z7523 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3839⟩,⟨⟨(R u71 Z322 71),(R (R Z5398 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6910,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2939 57),(R (R Z7754 u28 28) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4136 u84 84)⟩,⟨⟨Z553,Z5646,Z553,Z553⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z7082,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,Z3351,Z4648⟩,⟨⟨(R u1 Z817 1),Z6003,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2159,(R Z7251 u28 28),Z2159,Z2159⟩,Z3611,(R (R (R Z4946 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5332 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1276 121),(R (R Z6834 u88 88) u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2480 u64 64),(R Z7584 u88 88),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3877⟩,⟨⟨(R u7 Z344 7),Z5426,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1586,(R Z6949 u28 28),Z1586,Z1586⟩,Z3018,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z632,(R Z5688 u100 100),Z632,Z632⟩,⟨Z1825,(R Z7119 u88 88),Z1825,Z1825⟩,Z3413,(R (R (R Z4785 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),Z6723,(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R Z2212 u47 47),(R Z7297 u28 28),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3670,(R (R Z5066 u84 84) u86 86)⟩⟩,⟨⟨⟨Z166,(R (R Z5351 u26 26) u90 90),Z166,Z166⟩,⟨Z1374,(R Z6862 u119 119),Z1374,Z1374⟩,⟨Z2613,(R Z7639 u88 88),Z2613,Z2613⟩,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R u65 Z424 65),(R Z5484 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1638,(R Z6993 u28 28),Z1638,Z1638⟩,(R u121 Z3059 121),(R Z4322 u100 100)⟩,⟨⟨Z689,Z5772,Z689,Z689⟩,⟨(R u38 Z1928 38),(R Z7163 u104 104),(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3469,(R Z4833 u76 76)⟩,⟨⟨(R Z966 u84 84),(R Z6743 u104 104),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2257,(R Z7413 u28 28),Z2257,Z2257⟩,Z3722,(R Z5089 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5131 u84 84) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,Z6750,Z973,Z973⟩,⟨Z2262,(R Z7437 u88 88),Z2262,Z2262⟩,Z3739⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1381,(R Z6869 u104 104),Z1381,Z1381⟩,⟨(R Z2634 u52 52),Z7674,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z440,(R Z5498 u114 114),Z440,Z440⟩,⟨Z1659,Z7002,Z1659,Z1659⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4350⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5790 u107 107) u114 114),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R u38 Z1949 38) u54 54),Z7188,(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,Z3505,(R (R Z4842 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5203 u26 26) u86 86) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,Z6780,Z1079,Z1079⟩,⟨(R u111 Z2336 111),(R Z7502 u28 28),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3803⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5385 u26 26) u90 90) u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6895,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2740 u54 54),(R Z7734 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z4064⟩,⟨⟨Z503,(R Z5593 u100 100),Z503,Z503⟩,⟨Z1706,Z7055,Z1706,Z1706⟩,(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z4576 u117 117)⟩,⟨⟨Z783,(R Z5841 u114 114),Z783,Z783⟩,⟨(R u57 Z2091 57),Z7223,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3550,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5319 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1167 71),Z6810,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u111 Z2441 111),(R (R Z7530 u28 28) u119 119),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3860⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z5404 u26 26) u90 90) u114 114) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1553,Z6919,Z1553,Z1553⟩,⟨(R u57 Z2948 57),(R Z7777 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4192 u26 26) u86 86) u90 90)⟩,⟨⟨Z564,(R (R Z5668 u100 100) u117 117),Z564,Z564⟩,⟨Z1791,(R Z7090 u104 104),Z1791,Z1791⟩,Z3359,(R Z4720 u117 117)⟩,⟨⟨(R u65 Z843 65),Z6073,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2171,Z7266,Z2171,Z2171⟩,Z3618,Z4964⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5338 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1341,(R Z6842 u28 28),Z1341,Z1341⟩,⟨(R u57 Z2512 57),(R (R Z7592 u28 28) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3882⟩,⟨⟨Z387,(R (R Z5445 u100 100) u107 107),Z387,Z387⟩,⟨Z1597,Z6964,Z1597,Z1597⟩,(R u57 Z3029 57),(R (R (R Z4280 u26 26) u90 90) u107 107)⟩,⟨⟨Z652,(R Z5701 u100 100),Z652,Z652⟩,⟨Z1836,(R Z7130 u28 28),Z1836,Z1836⟩,Z3428,(R (R (R Z4792 u26 26) u76 76) u90 90)⟩,⟨⟨Z917,Z6732,Z917,Z917⟩,⟨Z2246,(R Z7309 u88 88),Z2246,Z2246⟩,Z3691,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5155 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z6754 u28 28),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z7452 u28 28) u119 119),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3762⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1387,(R Z6880 u119 119),Z1387,Z1387⟩,⟨(R u116 Z2643 116),(R (R (R Z7692 u28 28) u88 88) u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨(R Z464 u26 26),(R Z5512 u107 107),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u1 Z1674 1),(R Z7027 u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R Z3120 u122 122) u128 128),(R Z4434 u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z5800 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1987 7),Z7202,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3515,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5221 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6786,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u62 Z2354 62),Z7508,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3823⟩,⟨⟨(R u7 Z304 7),(R (R Z5390 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1470 u30 30),Z6901,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2848 u56 56),(R Z7741 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4096⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z5619 u107 107) u114 114),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1726,Z7064,Z1726,Z1726⟩,Z3323,(R Z4596 u107 107)⟩,⟨⟨Z804,(R (R Z5859 u114 114) u117 117),Z804,Z804⟩,⟨(R u121 Z2115 121),Z7234,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3578,(R (R Z4938 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1194,(R Z6818 u88 88),Z1194,Z1194⟩,⟨(R u111 (R (R Z2452 u79 79) u107 107) 111),(R Z7557 u104 104),(R u111 (R (R Z2452 u79 79) u107 107) 111),(R u111 (R (R Z2452 u79 79) u107 107) 111)⟩,Z3864⟩,⟨⟨(R u7 Z336 7),(R (R Z5410 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1564,Z6925,Z1564,Z1564⟩,⟨(R u121 Z2961 121),Z7799,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4220 u86 86) u107 107)⟩,⟨⟨(R Z572 u28 28),(R (R (R Z5674 u100 100) u107 107) u114 114),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7098,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3382,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z6195 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2186 u122 122),Z7274,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3642,Z5019⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1363 u28 28),Z6849,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2547 121),(R Z7607 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3886⟩,⟨⟨(R u1 Z398 1),(R Z5453 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1604 u79 79),(R Z6977 u104 104),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u57 Z3033 57),(R (R (R Z4292 u26 26) u90 90) u114 114)⟩,⟨⟨Z663,(R (R Z5755 u107 107) u114 114),Z663,Z663⟩,⟨(R u38 Z1879 38),Z7145,(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z3441,(R (R (R Z4797 u26 26) u76 76) u90 90)⟩,⟨⟨Z938,Z6736,Z938,Z938⟩,⟨Z2250,(R Z7356 u28 28),Z2250,Z2250⟩,Z3710,(R (R (R Z5081 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5194 u26 26) u86 86) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,Z6758,Z1046,Z1046⟩,⟨Z2304,(R Z7469 u104 104),Z2304,Z2304⟩,Z3778⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5376 u26 26) u90 90) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1391,Z6887,Z1391,Z1391⟩,⟨Z2655,(R Z7705 u88 88),Z2655,Z2655⟩,(R (R Z4026 u76 76) u114 114)⟩,⟨⟨(R Z488 u76 76),(R (R Z5555 u107 107) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1692 65),Z7040,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4480 u100 100) u107 107)⟩,⟨⟨Z768,(R (R Z5812 u107 107) u117 117),Z768,Z768⟩,⟨(R u71 Z2016 71),Z7207,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3524,(R (R Z4879 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5283 u86 86) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1135 7),(R Z6795 u88 88),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R (R Z7517 u88 88) u104 104),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3833⟩,⟨⟨(R u71 Z318 71),(R (R Z5395 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1485,(R Z6906 u88 88),Z1485,Z1485⟩,⟨(R u57 Z2936 57),(R Z7748 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨Z548,(R (R Z5639 u114 114) u117 117),Z548,Z548⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z7075,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,Z3337,(R Z4618 u107 107)⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5957,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z2136,(R Z7248 u28 28),Z2136,Z2136⟩,Z3593,(R (R (R Z4943 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5328 u26 26) u90 90) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,(R (R Z6829 u28 28) u88 88),Z1235,Z1235⟩,⟨(R (R Z2475 u47 47) u64 64),Z7574,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3874⟩,⟨⟨(R u7 Z341 7),(R (R Z5417 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1580,Z6937,Z1580,Z1580⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7829 u119 119),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4252 u86 86)⟩,⟨⟨Z621,(R (R Z5681 u100 100) u114 114),Z621,Z621⟩,⟨Z1820,(R Z7108 u28 28),Z1820,Z1820⟩,Z3388,(R (R (R Z4772 u76 76) u86 86) u100 100)⟩,⟨⟨Z859,Z6717,Z859,Z859⟩,⟨Z2204,(R Z7289 u119 119),Z2204,Z2204⟩,Z3651,(R (R Z5059 u84 84) u86 86)⟩⟩,⟨⟨⟨Z162,(R (R Z5347 u26 26) u90 90),Z162,Z162⟩,⟨Z1370,Z6857,Z1370,Z1370⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7629 u119 119),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u65 Z418 65),(R (R Z5475 u107 107) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6985 u88 88),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z3048 121),(R (R Z4308 u26 26) u90 90)⟩,⟨⟨Z679,(R Z5764 u117 117),Z679,Z679⟩,⟨(R (R Z1921 u102 102) u117 117),Z7154,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,Z3451,(R Z4812 u76 76)⟩,⟨⟨Z958,Z6740,Z958,Z958⟩,⟨Z2254,(R Z7401 u28 28),Z2254,Z2254⟩,Z3716,(R (R (R Z5086 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5199 u26 26) u86 86) u90 90) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z6769 u28 28),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R Z2319 u47 47),(R Z7491 u28 28),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3784⟩,⟨⟨(R u38 Z267 38),(R (R Z5381 u26 26) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6891 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),(R Z7719 u88 88),(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116)⟩,(R Z4046 u76 76)⟩,⟨⟨Z496,(R Z5577 u117 117),Z496,Z496⟩,⟨(R u65 Z1700 65),Z7047,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z3233 u64 64),(R Z4506 u100 100)⟩,⟨⟨Z777,(R Z5827 u114 114),Z777,Z777⟩,⟨(R Z2055 u56 56),(R Z7217 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3534,(R (R Z4900 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5312 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1143 7),(R Z6801 u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z7524 u28 28),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3840⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6911,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2940 57),(R Z7755 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z555,(R (R Z5663 u100 100) u107 107),Z555,Z555⟩,⟨Z1770,Z7083,Z1770,Z1770⟩,Z3352,(R Z4650 u114 114)⟩,⟨⟨(R u1 Z823 1),(R Z6009 u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2161,(R (R Z7252 u28 28) u104 104),Z2161,Z2161⟩,Z3613,(R (R Z4947 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z5333 u26 26) u90 90),Z88,Z88⟩,⟨(R u121 Z1277 121),(R Z6835 u88 88),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2487 111),(R Z7588 u28 28),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3878⟩,⟨⟨(R u71 Z361 71),(R Z5431 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1588,Z6952,Z1588,Z1588⟩,(R u57 Z3019 57),(R (R (R Z4266 u26 26) u90 90) u100 100)⟩,⟨⟨Z635,(R Z5691 u100 100),Z635,Z635⟩,⟨Z1827,(R (R Z7123 u88 88) u104 104),Z1827,Z1827⟩,Z3415,(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100)⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),Z6725,(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z2242,Z7298,Z2242,Z2242⟩,Z3671,(R (R Z5072 u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5353 u26 26) u90 90) u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1375,Z6863,Z1375,Z1375⟩,⟨Z2626,(R Z7643 u28 28),Z2626,Z2626⟩,(R (R Z3984 u76 76) u86 86)⟩,⟨⟨(R u65 Z427 65),(R Z5488 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z6994 u28 28),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,Z3071,Z4332⟩,⟨⟨(R Z700 u110 110),(R Z5777 u114 114),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u38 Z1931 38),(R (R Z7166 u104 104) u119 119),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3471,(R Z4837 u76 76)⟩,⟨⟨(R Z967 u84 84),Z6744,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2258,Z7416,Z2258,Z2258⟩,Z3733,(R Z5102 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5132 u84 84) u100 100) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z976,Z6751,Z976,Z976⟩,⟨Z2280,(R Z7446 u28 28),Z2280,Z2280⟩,Z3756⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z5358 u26 26) u90 90) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1384,Z6870,Z1384,Z1384⟩,⟨(R Z2635 u52 52),(R Z7684 u119 119),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4010 u76 76)⟩,⟨⟨Z453,Z5502,Z453,Z453⟩,⟨(R u1 Z1663 1),(R Z7017 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z3105 116),(R Z4356 u117 117)⟩,⟨⟨(R u7 Z707 7),(R (R Z5792 u107 107) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1977,(R Z7192 u28 28),Z1977,Z1977⟩,Z3506,(R (R (R Z4843 u76 76) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5204 u26 26) u86 86) u90 90) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R Z6782 u88 88),Z1082,Z1082⟩,⟨Z2339,Z7503,Z2339,Z2339⟩,Z3805⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1447,(R Z6896 u104 104),Z1447,Z1447⟩,⟨(R Z2741 u54 54),(R Z7735 u28 28),(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z4084⟩,⟨⟨Z514,(R (R Z5594 u100 100) u117 117),Z514,Z514⟩,⟨Z1712,Z7056,Z1712,Z1712⟩,Z3317,Z4588⟩,⟨⟨Z798,Z5846,Z798,Z798⟩,⟨(R u57 Z2095 57),(R Z7227 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3572,(R (R (R Z4921 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5320 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1169 71),Z6811,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 (R (R Z2449 u79 79) u107 107) 111),(R Z7547 u104 104),(R u111 (R (R Z2449 u79 79) u107 107) 111),(R u111 (R (R Z2449 u79 79) u107 107) 111)⟩,Z3861⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z5406 u26 26) u90 90) u114 114),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1554,Z6920,Z1554,Z1554⟩,⟨(R u121 Z2955 121),Z7778,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4200 u86 86)⟩,⟨⟨(R Z569 u28 28),(R Z5670 u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1803,Z7091,Z1803,Z1803⟩,Z3373,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R u65 Z845 65),Z6075,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2177,(R Z7267 u104 104),Z2177,Z2177⟩,Z3619,(R Z4979 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5339 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1355,(R (R Z6843 u28 28) u104 104),Z1355,Z1355⟩,⟨(R u57 Z2518 57),(R Z7593 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3883⟩,⟨⟨(R u1 Z389 1),(R Z5447 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1600 u79 79),Z6967,(R Z1600 u79 79),(R Z1600 u79 79)⟩,(R u57 Z3030 57),(R (R Z4282 u26 26) u90 90)⟩,⟨⟨Z653,(R (R Z5703 u100 100) u117 117),Z653,Z653⟩,⟨(R Z1839 u52 52),(R (R Z7132 u28 28) u104 104),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3434,(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114)⟩,⟨⟨Z922,Z6733,Z922,Z922⟩,⟨Z2247,(R Z7310 u28 28),Z2247,Z2247⟩,Z3696,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5160 u84 84) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,Z6755,Z1023,Z1023⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z7454,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3763⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1388,Z6884,Z1388,Z1388⟩,⟨(R u116 Z2647 116),(R (R Z7693 u28 28) u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4020 u76 76)⟩,⟨⟨Z473,Z5516,Z473,Z473⟩,⟨(R u1 Z1675 1),(R Z7033 u119 119),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u62 (R u57 Z3125 57) 62),Z4450⟩,⟨⟨(R u7 Z719 7),(R (R Z5805 u107 107) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1990 7),Z7203,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3517,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6788 u104 104),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R (R Z7512 u28 28) u88 88),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3824⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1471 u30 30),Z6903,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2850 u56 56),(R Z7742 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4108 u117 117)⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z5624 u107 107),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u38 Z1729 38),Z7070,(R u38 Z1729 38),(R u38 Z1729 38)⟩,Z3326,(R Z4602 u107 107)⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5862 u114 114),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u121 Z2117 121),(R Z7240 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3579,(R (R Z4939 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5325 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1203,(R Z6819 u28 28),Z1203,Z1203⟩,⟨(R u111 (R (R Z2453 u79 79) u107 107) 111),(R (R Z7560 u104 104) u119 119),(R u111 (R (R Z2453 u79 79) u107 107) 111),(R u111 (R (R Z2453 u79 79) u107 107) 111)⟩,Z3866⟩,⟨⟨(R u7 Z337 7),(R (R Z5411 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1566,Z6928,Z1566,Z1566⟩,⟨(R u121 Z2962 121),(R Z7808 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4232 u86 86) u114 114)⟩,⟨⟨Z599,(R (R Z5675 u100 100) u107 107),Z599,Z599⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7102 u104 104),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z3384,(R (R Z4755 u76 76) u84 84)⟩,⟨⟨(R u65 Z853 65),Z6245,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7278 u104 104),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3645,(R Z5027 u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z5344 u26 26) u90 90),Z141,Z141⟩,⟨(R Z1364 u28 28),(R Z6851 u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2548 121),(R Z7613 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u1 Z401 1),Z5465,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1605 u79 79),Z6978,(R Z1605 u79 79),(R Z1605 u79 79)⟩,(R u57 Z3034 57),(R (R (R Z4298 u26 26) u90 90) u117 117)⟩,⟨⟨(R Z676 u30 30),(R (R Z5757 u107 107) u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1883,Z7146,Z1883,Z1883⟩,Z3443,(R (R (R Z4798 u26 26) u76 76) u90 90)⟩,⟨⟨Z940,(R Z6737 u88 88),Z940,Z940⟩,⟨Z2251,(R Z7358 u28 28),Z2251,Z2251⟩,Z3712,(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5195 u26 26) u86 86) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1049,(R Z6759 u104 104),Z1049,Z1049⟩,⟨Z2313,Z7470,Z2313,Z2313⟩,Z3780⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5377 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1392,Z6888,Z1392,Z1392⟩,⟨Z2659,(R (R Z7707 u88 88) u104 104),Z2659,Z2659⟩,(R Z4030 u76 76)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5558 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1694 65),Z7041,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z4486 u100 100)⟩,⟨⟨Z770,(R Z5823 u114 114),Z770,Z770⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7209,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3525,(R (R (R Z4890 u76 76) u114 114) u117 117)⟩⟩,⟨⟨⟨Z35,(R Z5290 u86 86),Z35,Z35⟩,⟨(R u7 Z1137 7),(R Z6796 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 Z2364 62),(R Z7518 u88 88),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3835⟩,⟨⟨(R u71 Z319 71),(R (R Z5396 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1487,(R Z6907 u28 28),Z1487,Z1487⟩,⟨(R u57 Z2937 57),(R (R Z7749 u28 28) u104 104),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4130 u84 84)⟩,⟨⟨Z550,(R Z5642 u114 114),Z550,Z550⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z7077 u104 104),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z3339,(R Z4620 u107 107)⟩,⟨⟨Z811,Z5959,Z811,Z811⟩,⟨Z2151,(R Z7249 u28 28),Z2151,Z2151⟩,Z3595,(R (R Z4944 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5330 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1248 57),(R Z6831 u88 88),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z7578 u28 28) u88 88),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3875⟩,⟨⟨(R u7 Z342 7),(R Z5419 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1583,Z6939,Z1583,Z1583⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7845 u104 104) u119 119),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4256 u26 26) u90 90)⟩,⟨⟨Z625,(R (R Z5683 u100 100) u117 117),Z625,Z625⟩,⟨Z1822,Z7114,Z1822,Z1822⟩,Z3390,(R (R (R Z4775 u76 76) u86 86) u107 107)⟩,⟨⟨Z877,Z6719,Z877,Z877⟩,⟨Z2209,Z7294,Z2209,Z2209⟩,Z3656,(R (R Z5060 u84 84) u86 86)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5348 u26 26) u90 90) u117 117),Z163,Z163⟩,⟨Z1372,(R Z6858 u104 104),Z1372,Z1372⟩,⟨(R Z2585 u54 54),(R (R Z7633 u28 28) u88 88),(R Z2585 u54 54),(R Z2585 u54 54)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u65 Z421 65),(R Z5480 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6988 u88 88),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z3055 121),(R (R Z4310 u26 26) u90 90)⟩,⟨⟨Z680,Z5766,Z680,Z680⟩,⟨(R Z1923 u117 117),(R Z7158 u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3454,(R Z4813 u76 76)⟩,⟨⟨Z961,Z6741,Z961,Z961⟩,⟨Z2255,Z7407,Z2255,Z2255⟩,Z3718,(R (R (R Z5087 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5200 u26 26) u86 86) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1073 u86 86) u117 117),Z6772,(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨Z2320,Z7492,Z2320,Z2320⟩,Z3786⟩,⟨⟨Z268,(R (R (R Z5382 u26 26) u90 90) u107 107),Z268,Z268⟩,⟨(R (R Z1443 u76 76) u90 90),Z6892,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2731,(R (R Z7723 u88 88) u104 104),Z2731,Z2731⟩,(R Z4048 u76 76)⟩,⟨⟨Z497,Z5580,Z497,Z497⟩,⟨(R u65 Z1701 65),(R Z7048 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z3234 u47 47) u64 64),(R Z4556 u107 107)⟩,⟨⟨Z779,(R Z5833 u117 117),Z779,Z779⟩,⟨Z2083,Z7219,Z2083,Z2083⟩,Z3545,(R (R (R Z4905 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5315 u26 26) u90 90) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),Z6802,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u111 Z2429 111),(R Z7525 u28 28),(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3854⟩,⟨⟨(R u71 Z326 71),(R (R Z5401 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6912 u104 104),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2942 57),(R (R Z7758 u28 28) u119 119),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z557,(R Z5664 u100 100),Z557,Z557⟩,⟨Z1773,(R Z7084 u88 88),Z1773,Z1773⟩,Z3353,Z4654⟩,⟨⟨(R u1 Z825 1),(R Z6011 u104 104),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2162,(R Z7253 u28 28),Z2162,Z2162⟩,Z3614,(R (R (R Z4948 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5334 u26 26) u90 90) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1279 121),(R Z6839 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7589 u28 28),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3879⟩,⟨⟨(R u71 Z362 71),(R Z5434 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1590,Z6955,Z1590,Z1590⟩,(R u57 Z3020 57),(R (R (R Z4268 u26 26) u90 90) u100 100)⟩,⟨⟨(R Z646 u79 79),(R (R (R Z5694 u100 100) u114 114) u117 117),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1829,(R Z7124 u88 88),Z1829,Z1829⟩,Z3422,(R (R (R Z4789 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z6726 u104 104),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2243,Z7300,Z2243,Z2243⟩,Z3675,(R (R (R Z5073 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1376,(R Z6864 u104 104),Z1376,Z1376⟩,⟨Z2629,(R Z7646 u28 28),Z2629,Z2629⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z428 65),(R Z5494 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6995 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R Z3092 u52 52) u64 64),(R Z4334 u107 107)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5778 u114 114),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u38 Z1933 38),(R Z7169 u119 119),(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z3472,(R (R Z4839 u76 76) u100 100)⟩,⟨⟨(R Z968 u84 84),(R Z6747 u119 119),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2259,(R Z7418 u104 104),Z2259,Z2259⟩,Z3735,(R Z5110 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21321 ok21321)
