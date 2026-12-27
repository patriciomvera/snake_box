import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s33882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 53330676293649) (lf 981901273039798312) (lf 53330676293649) (lf 53330676293649)) (node (lf 119311039013001) (lf 1117015860944076896) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203773485263) (lf 828753600296828940) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13490004101) (lf 1008900880973791243) (lf 13490004101) (lf 13490004101)) (node (lf 8633859947400709554314) (lf 1144008871808516140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995510293) (lf 1103489670912180246) (lf 51132995510293) (lf 51132995510293)) (node (lf 893021) (lf 882806692101259286) (lf 893021) (lf 893021))) (node (node (lf 10805715081) (lf 1117009264881107028) (lf 10805715081) (lf 10805715081)) (node (lf 11363716796102272647188) (lf 119859653066816) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690001999) (lf 134703329247300) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375389) (lf 999900283352629284) (lf 3375389) (lf 3375389))) (node (node (lf 972878684649324680) (lf 116558702215196) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13624713411) (lf 126458467762266) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 828753600028393480) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293515) (lf 1071964475802632260) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335429) (lf 9060024331) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 1035951066443415592) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436465227) (lf 1103473177297993736) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 7674728317161321299980) (lf 974947) (lf 974947))) (node (node (lf 9887652997286160605194) (lf 139647037456436) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 97318390243469) (lf 9372062976718496792620) (lf 97318390243469) (lf 97318390243469)) (node (lf 65426780905495) (lf 1103486373048336416) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204243271870) (lf 7453277323980437848090) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10134659219) (lf 1035947770123173978) (lf 10134659219) (lf 10134659219)) (node (lf 1581241) (lf 1144019866924908608) (lf 1581241) (lf 1581241)) (node (lf 140202699612319) (lf 134704671522884) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309863) (lf 7674638259462424887334) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 8634058096983858167836) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953940559313576148996) (lf 136355146301546) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 909828288926007304) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424599) (lf 972886384317087812) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 1008892084880637963) (lf 4630585349) (lf 4630585349)) (node (lf 55528357437477) (lf 1008900880973856812) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040714443) (lf 1103466580496564236) (lf 16040714443) (lf 16040714443)) (node (lf 135256306630866) (lf 972867689397911572) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 647215) (lf 109960223293512) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 15435874356) (lf 7449468967) (lf 7449468967)) (node (lf 104576584825608357357895706) (lf 1103496268921569316) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 7305676353091263610912) (lf 3178761) (lf 3178761))) (node (node (lf 14295408773) (lf 139647037456484) (lf 14295408773) (lf 14295408773)) (node (lf 1581247) (lf 1008916274136924232) (lf 1581247) (lf 1581247)) (node (lf 123710025179345) (lf 1103512765488545886) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244337) (lf 972886382303821862) (lf 3244337) (lf 3244337))) (node (node (lf 121506572181645) (lf 1008900880973791272) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 1144030862041186388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207851638955) (lf 8191246156226359771144) (lf 129207851638955) (lf 129207851638955)) (lf 3375461))) (node (node (node (lf 7231862348606289805445) (lf 123154362794024) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 123156845821996) (lf 15503515811) (lf 15503515811)) (node (lf 123709085524113) (lf 1103475377126588436) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783975) (lf 7674737328758622568468) (lf 17114783975) (lf 17114783975))) (node (node (lf 7600842271574581133446) (lf 15033524320) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 1117012562409111604) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810525) (lf 1103478677137915946) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 8191246169420499304480) (lf 3326223) (lf 3326223))) (node (node (lf 14563942551) (lf 94568469331996) (lf 14563942551) (lf 14563942551)) (node (lf 175926223028256) (lf 14227783764) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772475619) (lf 7674521149379438624776) (lf 15772475619) (lf 15772475619)) (node (lf 3522881) (lf 118759605272624) (lf 3522881) (lf 3522881))) (node (node (lf 6375858207) (lf 1116998268757737512) (lf 6375858207) (lf 6375858207)) (node (lf 114912455614661) (lf 136347495727190) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438324303) (lf 7305577262904345001996) (lf 69826438324303) (lf 69826438324303)) (lf 3285391)))) (node (node (node (node (lf 548869) (lf 3441021) (lf 548869) (lf 548869)) (node (lf 10805829789) (lf 1117009263874179112) (lf 10805829789) (lf 10805829789)) (node (lf 1663051) (lf 1117019159478976612) (lf 1663051) (lf 1663051)) (node (lf 16040960209) (lf 828755799320117260) (lf 16040960209) (lf 16040960209))) (node (node (lf 106507) (lf 109955995041803) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 8634058105779951190060) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530437) (lf 1103503964563554326) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941725) (lf 7305793441184017317910) (lf 1941725) (lf 1941725))) (node (node (lf 14027071633) (lf 1144030862041055243) (lf 14027071633) (lf 14027071633)) (node (lf 16577454265) (lf 136352327729216) (lf 16577454265) (lf 16577454265)) (node (lf 69825498701855) (lf 134704134553680) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490077) (lf 7674728330355460833316) (lf 3490077) (lf 3490077))) (node (node (lf 10404098780955983101962) (lf 10469802012) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 14161600707) (lf 15033204832) (lf 14161600707) (lf 14161600707)) (node (lf 15504007335) (lf 972868788104249352) (lf 15504007335) (lf 15504007335)) (node (lf 3244369) (lf 999907981276201030) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597575) (lf 123154362793995) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 136347495727144) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 1103486371437723656) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 7674755338759085572108) (lf 1007699) (lf 1007699))) (node (node (lf 702640716170477700) (lf 12885426187) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062946280693907596) (lf 13422362676) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709622493385) (lf 134704671227936) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162371) (lf 7453340374375221149722) (lf 3162371) (lf 3162371))) (node (node (lf 945840594210685075) (lf 1144034161180262490) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12819194011) (lf 13422477384) (lf 12819194011) (lf 12819194011)) (node (lf 9371954918371161129118) (lf 134704671539270) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195179) (lf 891813892429758502) (lf 3195179) (lf 3195179))) (node (node (lf 10478164982626875818004) (lf 9371954881531346681884) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 109964384813188) (lf 1008922871206690900) (lf 109964384813188) (lf 109964384813188)) (node (lf 16644882632) (lf 1071957875511640072) (lf 16644882632) (lf 16644882632)) (node (lf 3440987) (lf 8191291225207982391364) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630683653) (lf 1116978478555529244) (lf 4630683653) (lf 4630683653)) (node (lf 88253503491431971867082756) (lf 105564659515436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8781650092566125297862) (lf 1103475376589717516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958517) (lf 972868788909555732) (lf 958517) (lf 958517))) (node (node (lf 1302673) (lf 1117002667811340360) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 981901273039798324) (lf 12819243183) (lf 12819243183)) (node (lf 122610379350171) (lf 1103475378334548006) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 882806692772347936) (lf 3293449) (lf 3293449))) (node (node (lf 1252017190627065862) (lf 1144050653854679160) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 17114341567) (lf 1144024264971305032) (lf 17114341567) (lf 17114341567)) (node (lf 123709890961569) (lf 7674476113383164837896) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424565) (lf 828759099868315690) (lf 3424565) (lf 3424565))) (node (node (lf 990878240020267148) (lf 426024) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486430125394151096454) (lf 9372062998708729348180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1062978719843958954) (lf 999917873659625480) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3506533))) (node (node (node (lf 319495) (lf 126453166161960) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 136350985551916) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 1103490770289606676) (lf 1728595) (lf 1728595)) (node (lf 206716307161204) (lf 8781587009179482718228) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288473613) (lf 15435874315) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 128649974808628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510321749) (lf 1103496269324222506) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 8191102056431446442020) (lf 3162391) (lf 3162391))) (node (node (lf 12416458901) (lf 900805692213329948) (lf 12416458901) (lf 12416458901)) (node (lf 106115691323553) (lf 126458065109076) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442787) (lf 7231817306008113594376) (lf 15772442787) (lf 15772442787)) (node (lf 3162439) (lf 7674728336952530599984) (lf 3162439) (lf 3162439))) (node (node (lf 14966595743) (lf 1035937872303685672) (lf 14966595743) (lf 14966595743)) (node (lf 119311039013063) (lf 8634085152666482901082) (lf 119311039013063) (lf 119311039013063)) (node (lf 13503516619794991923246) (lf 8191020978444014092300) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 12953329821) (lf 6711590952) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 9372063010803357253738) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941713) (lf 7305703363693911605260) (lf 1941713) (lf 1941713))) (node (node (lf 1155211) (lf 9060401204) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 8486511174787770613804) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9003002018649834406084) (lf 1103473178505953306) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093884496544902529118) (lf 8191246163922941165590) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1543675923) (lf 6711590923) (lf 1543675923) (lf 1543675923)) (node (lf 16577454231) (lf 105559827857472) (lf 16577454231) (lf 16577454231)) (node (lf 105784551419033653416149022) (lf 134706147819630) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244321) (lf 972886382169604132) (lf 3244321) (lf 3244321))) (node (node (lf 10537361555) (lf 139648446742556) (lf 10537361555) (lf 10537361555)) (node (lf 8338874188302428700867) (lf 139653010145376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577781959) (lf 7674611221371986198536) (lf 16577781959) (lf 16577781959)) (node (lf 3375445) (lf 118761215950928) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335443) (lf 85770967089180) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 1144042956669141032) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 891787501265010696) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 8781587004781436207116) (lf 679987) (lf 679987))) (node (node (lf 139275) (lf 1008911876090232843) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 109957874253876) (lf 3288719403) (lf 3288719403)) (node (lf 15101272265) (lf 1103475378200330276) (lf 15101272265) (lf 15101272265)) (node (lf 3260675) (lf 7305649331493499338784) (lf 3260675) (lf 3260675))) (node (node (lf 46732801187861) (lf 1035951068658057312) (lf 46732801187861) (lf 46732801187861)) (node (lf 1392794) (lf 126457259802696) (lf 1392794) (lf 1392794)) (node (lf 53332689952801) (lf 134704671572042) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375405) (lf 999900283486847014) (lf 3375405) (lf 3375405))) (node (node (lf 88521223397525) (lf 8634112140179386712092) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630279) (lf 8634058127770183745620) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261609034) (lf 972881982243979272) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3318163) (lf 8781587036667273412678) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 1144000075715018763) (lf 11074084997) (lf 11074084997)) (node (lf 11074289796) (lf 900814489246040108) (lf 11074289796) (lf 11074289796)) (node (lf 12396644407632502259728) (lf 1103492968776024076) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 972874286467776532) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433739) (lf 14227767307) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 6711590964) (lf 16040452267) (lf 16040452267)) (node (lf 122610245066955) (lf 101166210834470) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 7231979448788838760480) (lf 3244301) (lf 3244301))) (node (node (lf 10671546515) (lf 10469310492) (lf 10671546515) (lf 10671546515)) (node (lf 2089151) (lf 9371927884122838220872) (lf 2089151) (lf 2089151)) (node (lf 1013431976714764448) (lf 828743704423596040) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162431) (lf 909828291207708714) (lf 3162431) (lf 3162431))) (node (node (lf 2214846487) (lf 6711312424) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 1117012562409111638) (lf 1646665) (lf 1646665)) (node (lf 7315742765) (lf 5903624713299868942348) (lf 7315742765) (lf 7315742765)) (lf 3391851))) (node (node (node (lf 1368199) (lf 136348770959400) (lf 1368199) (lf 1368199)) (node (lf 10994466657705893576714) (lf 954857685714108460) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5839151123) (lf 1103512760522489876) (lf 5839151123) (lf 5839151123)) (node (lf 16712130777) (lf 8191075027137100775446) (lf 16712130777) (lf 16712130777))) (node (node (lf 5435957257) (lf 16644104312) (lf 5435957257) (lf 5435957257)) (node (lf 12953460909) (lf 1144042956669141044) (lf 12953460909) (lf 12953460909)) (node (lf 14832853205) (lf 1103489672657010736) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 7674638258362913259556) (lf 3293463) (lf 3293463))) (node (node (lf 14564139157) (lf 85768618278940) (lf 14564139157) (lf 14564139157)) (node (lf 106115624206496) (lf 14630469718) (lf 106115624206496) (lf 106115624206496)) (node (lf 13134604257418382426148) (lf 7231844327605877866504) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293511) (lf 972886382974910512) (lf 3293511) (lf 3293511))) (node (node (lf 12819095703) (lf 704552) (lf 12819095703) (lf 12819095703)) (node (lf 13490512009) (lf 1117012562409193562) (lf 13490512009) (lf 13490512009)) (node (lf 17114718443) (lf 7305604284502109274124) (lf 17114718443) (lf 17114718443)) (lf 3375481)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 139646433148968) (lf 123708011454621) (lf 123708011454621)) (node (lf 1053962173398212746) (lf 1103464381204840456) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 130857723101360) (lf 936849886958714892) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1155085) (lf 6711312395) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786243596) (lf 1116987273641754668) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232641470487) (lf 1103473178908606496) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310388927) (lf 7305631313796454940698) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1812127763) (lf 139647037456470) (lf 1812127763) (lf 1812127763)) (node (lf 135252682408086) (lf 9150566950839874437184) (lf 135252682408086) (lf 135252682408086)) (node (lf 123710025195679) (lf 1103512763341062206) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162407) (lf 999917875538673700) (lf 3162407) (lf 3162407))) (node (node (lf 14698111123) (lf 85768618557468) (lf 14698111123) (lf 14698111123)) (node (lf 55531042021443) (lf 17046683748) (lf 55531042021443) (lf 55531042021443)) (node (lf 127008828350631) (lf 7674638242969750470664) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490133) (lf 130856380727406) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 954848891969896476) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 11543150636) (lf 15235080355) (lf 15235080355)) (node (lf 14966989007) (lf 1103503963624030216) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 828750302298767380) (lf 2007251) (lf 2007251))) (node (node (lf 385035) (lf 13422878792) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 704564) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 1103486373316771876) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 7231871362397781671968) (lf 3350935) (lf 3350935))) (node (node (lf 10537312403) (lf 1144037459715145824) (lf 10537312403) (lf 10537312403)) (node (lf 69823350956063) (lf 954873078876897352) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401323032608) (lf 1103503968455868496) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3506477) (lf 7674728331454972461094) (lf 3506477) (lf 3506477))) (node (node (lf 121506572230805) (lf 11543085096) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630687899719) (lf 9150593983432754987092) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176132714901618730) (lf 8191237149027105013768) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 1105960) (lf 13221601413) (lf 13221601413)) (node (lf 10846892702916925472774) (lf 8633977040986658373676) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 123709085573321) (lf 1103512759985618956) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800663) (lf 7305793440084505690132) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695879) (lf 14630469643) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 1008926169741606964) (lf 1450033) (lf 1450033)) (node (lf 999920078253867210) (lf 1103496269055787046) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211535) (lf 8191237162221244547104) (lf 3211535) (lf 3211535))) (node (node (lf 12416376981) (lf 1053928081825529884) (lf 12416376981) (lf 12416376981)) (node (lf 17114325151) (lf 9371954905720602493000) (lf 17114325151) (lf 17114325151)) (node (lf 1859683) (lf 972858892499451912) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 8781541985277836836906) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 12885426216) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 1117015860944044118) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941677) (lf 6493920523659648335884) (lf 1941677) (lf 1941677)) (lf 3162479))) (node (node (node (lf 9740061023700435124228) (lf 11543085067) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204227498147) (lf 1008900880974135340) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569923) (lf 1103475377260806166) (lf 14698569923) (lf 14698569923)) (node (lf 1007723) (lf 972868789043773462) (lf 1007723) (lf 1007723))) (node (node (lf 9731940489) (lf 17046790270) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 8633977051981774651456) (lf 3557187619) (lf 3557187619)) (node (lf 14832803997) (lf 134704671359024) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 891813892295540772) (lf 3244315) (lf 3244315))) (node (node (lf 14564139145) (lf 9150449837458353291292) (lf 14564139145) (lf 14564139145)) (node (lf 4765294659) (lf 16643981398) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 8191075019440519381000) (lf 1892455) (lf 1892455)) (node (lf 3490121) (lf 891820490707484740) (lf 3490121) (lf 3490121))) (node (node (lf 35736342749213) (lf 15435874344) (lf 35736342749213) (lf 35736342749213)) (node (lf 14564270277) (lf 9150639022727563657306) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 7453205258689818394636) (lf 16040911055) (lf 16040911055)) (lf 3473785))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 10625612834976808796176) (lf 1008922871206674472) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14027399305) (lf 1144037459110953056) (lf 14027399305) (lf 14027399305)) (node (lf 140203773485231) (lf 7231871351402665394188) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13490069641) (lf 1053936877918584839) (lf 13490069641) (lf 13490069641)) (node (lf 1417261) (lf 8265123224305089069100) (lf 1417261) (lf 1417261)) (node (lf 12544308438262509879364) (lf 1103490770423824406) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1711434936395595868) (lf 891813891356016662) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 11879456905) (lf 1117009263874179083) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461588500) (lf 123158187999296) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825498701911) (lf 134703463465030) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391773) (lf 1071957877390688292) (lf 3391773) (lf 3391773))) (node (node (lf 972878685320429704) (lf 10469687324) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 14161584323) (lf 128657491050586) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 7231871349203642138632) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342667) (lf 909835988728627270) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597573) (lf 9060122635) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773776) (lf 1117015860944044072) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436465223) (lf 1103475376321282056) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 7674737324360576057356) (lf 974931) (lf 974931))) (node (node (lf 95118293082253) (lf 139646432870411) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 12885426228) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104422856248672326) (lf 1103489671583268896) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204243140798) (lf 882806692369694746) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10403094675) (lf 1053962168632688730) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 8634112159970596012096) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621479630) (lf 1103503967650562116) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326247) (lf 972874287675736102) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 9150566931048665137180) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 139653681234026) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040039) (lf 936849886690279432) (lf 2040039) (lf 2040039)) (node (lf 3490135) (lf 8191246189211708604484) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 85771235917852) (lf 1409392645) (lf 1409392645)) (node (lf 55528894308389) (lf 1053936877918650412) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966972615) (lf 1103469879031496716) (lf 14966972615) (lf 14966972615)) (node (lf 991349) (lf 828753600833699860) (lf 991349) (lf 991349))) (node (node (lf 81605370723245044590002182) (lf 1035937874518523976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 15704342580) (lf 7449600047) (lf 7449600047)) (node (lf 104576584816600607743361050) (lf 134704671260708) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 828759099197227040) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670533) (lf 1117019160485757030) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575599) (lf 109957874368584) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179297) (lf 5460866824533992112136) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309873) (lf 8191246172719034187814) (lf 3309873) (lf 3309873))) (node (node (lf 720662262378037388) (lf 1116987273641295912) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768226848774) (lf 9150621005030519259220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071986469458690250) (lf 8781541966586139164680) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3391845))) (node (node (node (lf 1105927) (lf 123151745089547) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 11543543852) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399313) (lf 134702523645972) (lf 14027399313) (lf 14027399313)) (node (lf 2089207) (lf 972886381095862292) (lf 2089207) (lf 2089207))) (node (node (lf 1187857) (lf 1106020) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 1144034160575987764) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510321755) (lf 134702523826218) (lf 6510321755) (lf 6510321755)) (node (lf 3195157) (lf 828753601907441700) (lf 3195157) (lf 3195157))) (node (node (lf 12416376969) (lf 8043555121041219354652) (lf 12416376969) (lf 12416376969)) (node (lf 1441187619047604256) (lf 119860995244116) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 972859992011096072) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 1071957878195994672) (lf 3547567) (lf 3547567))) (node (node (lf 10805829787) (lf 1144019866924613672) (lf 10805829787) (lf 10805829787)) (node (lf 119310502125765) (lf 139646433263702) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438324271) (lf 7453151215494289850380) (lf 69826438324271) (lf 69826438324271)) (lf 3309935)))) (node (node (node (node (lf 548871) (lf 3473789) (lf 548871) (lf 548871)) (node (lf 123705863954589) (lf 1144030862041055272) (lf 123705863954589) (lf 123705863954589)) (node (lf 12175256455500754599946) (lf 1117021358502264932) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958097) (lf 7453250294686092181516) (lf 1958097) (lf 1958097))) (node (node (lf 221195) (lf 425995) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 9150566939844758159404) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237829) (lf 1103512760656707606) (lf 121510599237829) (lf 121510599237829)) (node (lf 16376496348) (lf 7674728322658879438870) (lf 16376496348) (lf 16376496348))) (node (node (lf 14027202705) (lf 119855827861590) (lf 14027202705) (lf 14027202705)) (node (lf 12416508055) (lf 139650862661696) (lf 12416508055) (lf 12416508055)) (node (lf 69825364451415) (lf 114361558327376) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522845) (lf 972885282657959972) (lf 3522845) (lf 3522845))) (node (node (lf 85232590831888008332066826) (lf 126454307012636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 126458870415456) (lf 15235342531) (lf 15235342531)) (node (lf 16577847527) (lf 828755799051681800) (lf 16577847527) (lf 16577847527)) (node (lf 3260753) (lf 1071965575314260038) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1204363) (lf 136348502523915) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 139646433263656) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 1103489669972656136) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 8191264172823892541452) (lf 1007667) (lf 1007667))) (node (node (lf 774698310208405636) (lf 105562176667712) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 109956934729780) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101272277) (lf 1103503965234642976) (lf 15101272277) (lf 15101272277)) (node (lf 3187075) (lf 7674728324857902694426) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 1144034160575987723) (lf 1220629) (lf 1220629)) (node (lf 1556650) (lf 119860189937736) (lf 1556650) (lf 1556650)) (node (lf 1144037465621381278) (lf 1103503967784779846) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244331) (lf 909828290939273254) (lf 3244331) (lf 3244331))) (node (node (lf 10478164982626875817996) (lf 1053928081826021404) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 954873085387358340) (lf 116554944135252) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925227) (lf 7231979435594699227144) (lf 1925227) (lf 1925227)) (node (lf 3473755) (lf 8781587035567761784900) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630814725) (lf 1116978477548142603) (lf 4630814725) (lf 4630814725)) (node (lf 94569074278532) (lf 864785693166534700) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712209) (lf 134702523580428) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 8191102047635353419796) (lf 2040053) (lf 2040053))) (node (node (lf 1433745) (lf 1144024265575612488) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1117009263874179124) (lf 16040468655) (lf 16040468655)) (node (lf 121510733439179) (lf 1103478676869480486) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326217) (lf 891813892027105312) (lf 3326217) (lf 3326217))) (node (node (lf 10256777031044682629126) (lf 774704900767809564) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140200686117039) (lf 8265123239698251857992) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709890896033) (lf 972854494452875272) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473717) (lf 7305703380186586021930) (lf 3473717) (lf 3473717))) (node (node (lf 990879889489035404) (lf 5771788328) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1035937878814244998) (lf 119853479051350) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071985919098699946) (lf 1071975467697684488) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3539301))) (node (node (node (lf 581639) (lf 128652189450280) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 139649520484396) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839167571) (lf 1103492969312894996) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161204) (lf 999917874464931860) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5435957261) (lf 15704342535) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681310224) (lf 136347495727156) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510321693) (lf 134704671309866) (lf 6510321693) (lf 6510321693)) (node (lf 3211543) (lf 828755800930730020) (lf 3211543) (lf 3211543))) (node (node (lf 14563942549) (lf 10469408796) (lf 14563942549) (lf 14563942549)) (node (lf 106115288670369) (lf 128657088397396) (lf 106115288670369) (lf 106115288670369)) (node (lf 1053968771877191842) (lf 7674539163777948139528) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3211591) (lf 972885283463266352) (lf 3211591) (lf 3211591))) (node (node (lf 10671579287) (lf 1053952271081603112) (lf 10671579287) (lf 10671579287)) (node (lf 14027399367) (lf 9150593986731289870426) (lf 14027399367) (lf 14027399367)) (node (lf 13503584176538449985582) (lf 8781316788803793485836) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 15100813469) (lf 126450683002920) (lf 15100813469) (lf 15100813469)) (node (lf 129207314768067) (lf 16443441275) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941681) (lf 7453277316283856453644) (lf 1941681) (lf 1941681))) (node (node (lf 1269899) (lf 5771788299) (lf 1269899) (lf 1269899)) (node (lf 11068532859376786292772) (lf 8634085127377715462188) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002018649834406036) (lf 134702523695130) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902529086) (lf 972891878788300822) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812111379) (lf 128649974693899) (lf 1812111379) (lf 1812111379)) (node (lf 16577257623) (lf 8265123235300205346880) (lf 16577257623) (lf 16577257623)) (node (lf 105785658223678075989245982) (lf 1103490773108179006) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277089) (lf 8191246171619522560036) (lf 3277089) (lf 3277089))) (node (node (lf 120407060603027) (lf 8043735265026314502172) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 15435874404) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 828759097586614280) (lf 16577781927) (lf 16577781927)) (node (lf 3391829) (lf 999913478834339920) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 900805692213133323) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 1144050653250650152) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 1103492968507588616) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 7674521155976508391444) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 253969) (lf 1116998269764829248) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 1035937872303685684) (lf 3288719399) (lf 3288719399)) (node (lf 16711950553) (lf 1103478676735262756) (lf 16711950553) (lf 16711950553)) (node (lf 3285391) (lf 8191093047033168429088) (lf 3285391) (lf 3285391))) (node (node (lf 46732801122309) (lf 1053965467167572064) (lf 46732801122309) (lf 46732801122309)) (node (lf 12752076954) (lf 128656283091016) (lf 12752076954) (lf 12752076954)) (node (lf 1585320401457348688) (lf 1103503968053215306) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391789) (lf 1071957877524906022) (lf 3391789) (lf 3391789))) (node (node (lf 88521223397517) (lf 9150638988642703196188) (lf 88521223397517) (lf 88521223397517)) (node (lf 47833655337027) (lf 9150566961834990714964) (lf 47833655337027) (lf 47833655337027)) (node (lf 109412288176133265261609002) (lf 7305793433487435923464) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342687) (lf 999917877820375110) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221568645) (lf 9060122664) (lf 13221568645) (lf 13221568645)) (node (lf 94569074278532) (lf 8265042159511796252716) (lf 94569074278532) (lf 94569074278532)) (node (lf 1513254010252492816) (lf 1103496267310956556) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147495) (lf 882806691967041556) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 1106006) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 128649974693940) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066907) (lf 1103489671985922086) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 7305766425083811184672) (lf 3293453) (lf 3293453))) (node (node (lf 1237139) (lf 981870486713860124) (lf 1237139) (lf 1237139)) (node (lf 17114325167) (lf 1008916274405441608) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976714698912) (lf 7231790284410349322248) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244351) (lf 936849888971980842) (lf 3244351) (lf 3244351))) (node (node (lf 4228128799) (lf 136347495333928) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 1144034160575987798) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693613) (lf 6051198665889813790732) (lf 7315693613) (lf 7315693613)) (lf 3441003))) (node (node (node (lf 1630343) (lf 139647037456424) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 9150539918246993887276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 1103469879702585366) (lf 14698586323) (lf 14698586323)) (node (lf 16711884985) (lf 972867689532129302) (lf 16711884985) (lf 16711884985))) (node (node (lf 3288604689) (lf 16643981323) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 1144050653250650164) (lf 11879686289) (lf 11879686289)) (node (lf 14832853149) (lf 1103490772168654896) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 972874287541518372) (lf 3326231) (lf 3326231))) (node (node (lf 12416458889) (lf 1144000075715215388) (lf 12416458889) (lf 12416458889)) (node (lf 869299194036617376) (lf 15033172054) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13134604253569890156580) (lf 7305631303900850290696) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342663) (lf 8191246178216592326704) (lf 3342663) (lf 3342663))) (node (node (lf 14966579351) (lf 14630469672) (lf 14966579351) (lf 14966579351)) (node (lf 119311039013061) (lf 1144034160576069722) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943823) (lf 7453178237092054122508) (lf 16040943823) (lf 16040943823)) (lf 3408249)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 12953329809) (lf 1008926169741606952) (lf 12953329809) (lf 12953329809)) (node (lf 1053962173196812426) (lf 1103466580228128776) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1007733) (lf 7453340366678639755276) (lf 1007733) (lf 1007733))) (node (node (lf 80999653353768227677749252) (lf 136348502523956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 1144008871808630828) (lf 97318390292645) (lf 97318390292645)) (node (lf 47834326425623) (lf 1103475377931894816) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310257855) (lf 7453205266386399789082) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3422740499) (lf 139646433148939) (lf 3422740499) (lf 3422740499)) (node (lf 135252279607446) (lf 9150593972437638709312) (lf 135252279607446) (lf 135252279607446)) (node (lf 140202833862863) (lf 1103490773510832196) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211559) (lf 8781650068370359042084) (lf 3211559) (lf 3211559))) (node (node (lf 8043492070650799079562) (lf 8265123215508996046876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 128658296356966) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941383) (lf 972874285662470152) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539285) (lf 1071978769453793374) (lf 3539285) (lf 3539285)))) (node (node (node (lf 872488965) (lf 85770967367708) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 954857684640104492) (lf 15235113123) (lf 15235113123)) (node (lf 16040730831) (lf 1103512759717183496) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 7674566191972782178324) (lf 2023651) (lf 2023651))) (node (node (lf 385031) (lf 954873077803057163) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 14630469684) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 1103489671851704356) (lf 52232909840411) (lf 52232909840411)) (node (lf 3416479) (lf 7305658338692754096160) (lf 3416479) (lf 3416479))) (node (node (lf 14295408787) (lf 1144037459110920203) (lf 14295408787) (lf 14295408787)) (node (lf 1432179870104141854) (lf 8634031099575349706824) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 123710025212121) (lf 1103512764549021776) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522861) (lf 972885282792177702) (lf 3522861) (lf 3522861))) (node (node (lf 121506572230797) (lf 954857684640038952) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687883331) (lf 9371954912317672259668) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307900137643) (lf 8781532959386884407304) (lf 130307900137643) (lf 130307900137643)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 116557292929064) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 116559775957036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448521) (lf 1103469879568367636) (lf 14027448521) (lf 14027448521)) (node (lf 7986798679) (lf 7674728321559367811092) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433759) (lf 14630871130) (lf 1433759) (lf 1433759)) (node (lf 26941189365801) (lf 119853479051316) (lf 26941189365801) (lf 26941189365801)) (node (lf 999920078253867162) (lf 134704671277094) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244303) (lf 8781532972581023940640) (lf 3244303) (lf 3244303))) (node (node (lf 14563860629) (lf 1116978477548240924) (lf 14563860629) (lf 14563860629)) (node (lf 1581121) (lf 1053952271081832520) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 8191020976244990836744) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 882806693846089776) (lf 3375425) (lf 3375425))) (node (node (lf 6375596059) (lf 954868679756480552) (lf 6375596059) (lf 6375596059)) (node (lf 1477224663142154308) (lf 1144037459110920278) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1957999) (lf 828743704692031500) (lf 1957999) (lf 1957999)) (lf 3211631))) (node (node (node (lf 9740205138888510980100) (lf 954857684640038923) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772000427) (lf 94564711579692) (lf 15772000427) (lf 15772000427)) (node (lf 14698569875) (lf 1103478675795738646) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 8191102048734865047574) (lf 1007707) (lf 1007707))) (node (node (lf 10805715085) (lf 116557292945492) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 9371846814931498893376) (lf 3557187603) (lf 3557187603)) (node (lf 1826911) (lf 1103503966308384816) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 909828290805055524) (lf 3277083) (lf 3277083))) (node (node (lf 828750302433935496) (lf 109961632350236) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 5033730115) (lf 17046683734) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365639) (lf 828752500516749320) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162443) (lf 936856486981271620) (lf 3162443) (lf 3162443))) (node (node (lf 53330676293663) (lf 16643981352) (lf 53330676293663) (lf 53330676293663)) (node (lf 119310502109321) (lf 9371999951612480929882) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911023) (lf 828752500785184780) (lf 16040911023) (lf 16040911023)) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 10625756950164884652048) (lf 116554944118824) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564270217) (lf 9371999954911015813216) (lf 14564270217) (lf 14564270217)) (node (lf 9372022478413690945710) (lf 7305658327697637818380) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 900799099506311300) (lf 1116987273641295883) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131685) (lf 981879283478380588) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308438262509879316) (lf 1103496267982045206) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007277) (lf 936849887629803542) (lf 2007277) (lf 2007277))) (node (node (lf 14026940553) (lf 1117009265149542484) (lf 14026940553) (lf 14026940553)) (node (lf 12819308711) (lf 12885721152) (lf 12819308711) (lf 12819308711)) (node (lf 53332690001951) (lf 134703731900490) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440925) (lf 7674701308757696561188) (lf 3440925) (lf 3440925))) (node (node (lf 972878685320413320) (lf 119857237147676) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 15235326147) (lf 136354072559706) (lf 15235326147) (lf 15235326147)) (node (lf 16040911075) (lf 7305658325498614562824) (lf 16040911075) (lf 16040911075)) (node (lf 3178833) (lf 936857586492899398) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204359) (lf 105562176487435) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 1144037459110920232) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 1103478674856214536) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 972886380558991372) (lf 974899) (lf 974899))) (node (node (lf 95118293049477) (lf 900825483422728203) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 105559827677236) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104422856248672278) (lf 1103490771094913056) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140203706269886) (lf 891813891624452122) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10403111059) (lf 1053962166686400523) (lf 10403111059) (lf 10403111059)) (node (lf 2039993) (lf 9372062987713613070400) (lf 2039993) (lf 2039993)) (node (lf 1008928926708908190) (lf 1103512763743715396) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457321) (lf 855785095410728998) (lf 3457321) (lf 3457321))) (node (node (lf 18143888187405) (lf 1008892085149630492) (lf 18143888187405) (lf 18143888187405)) (node (lf 116561655931074) (lf 139654620758136) (lf 116561655931074) (lf 116561655931074)) (node (lf 1892553) (lf 118759604944904) (lf 1892553) (lf 1892553)) (node (lf 3359067) (lf 7674755369545411149892) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 1035913685262712860) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 1116987273641361452) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040714439) (lf 1103472078054785036) (lf 16040714439) (lf 16040714439)) (node (lf 958565) (lf 7305658332095684329492) (lf 958565) (lf 958565))) (node (node (lf 1187979) (lf 1035937874786959432) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 16643981364) (lf 11879702699) (lf 11879702699)) (node (lf 104576584825607806998102042) (lf 1103503965503078436) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227913) (lf 7231916398394055458848) (lf 3227913) (lf 3227913))) (node (node (lf 954848892909928580) (lf 1144040758250029158) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575583) (lf 1035937872303800392) (lf 12953575583) (lf 12953575583)) (node (lf 123710025113761) (lf 7231754255613330292744) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326257) (lf 972891879862042662) (lf 3326257) (lf 3326257))) (node (node (lf 990879889489084564) (lf 1144008871808172072) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821735768159698950) (lf 9150639019429028773972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071986469458690218) (lf 972891877848776712) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3424613))) (node (node (node (lf 73735) (lf 6711214091) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 126455380754476) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101206673) (lf 1103486372243030036) (lf 15101206673) (lf 15101206673)) (node (lf 2023655) (lf 8191246162823429537812) (lf 2023655) (lf 2023655))) (node (node (lf 1140957193) (lf 819211) (lf 1140957193) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 123152013983796) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241869909) (lf 1103489672254357546) (lf 6241869909) (lf 6241869909)) (node (lf 3227925) (lf 7674593222366639472676) (lf 3227925) (lf 3227925))) (node (node (lf 14563860617) (lf 774704904525938716) (lf 14563860617) (lf 14563860617)) (node (lf 175926222913568) (lf 123159530176596) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 8191029983444245594120) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 7305766433879904206896) (lf 3195205) (lf 3195205))) (node (node (lf 10805829783) (lf 13422362664) (lf 10805829783) (lf 10805829783)) (node (lf 13490512069) (lf 1144050653250650198) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291535) (lf 7674512144379207122956) (lf 69826438291535) (lf 69826438291535)) (lf 3342703)))) (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 15100813471) (lf 119852807929896) (lf 15100813471) (lf 15100813471)) (node (lf 12175328513094792527882) (lf 1144042956669141092) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1958065) (lf 828759097855049740) (lf 1958065) (lf 1958065))) (node (node (lf 352267) (lf 116557292929076) (lf 352267) (lf 352267)) (node (lf 59926672416781) (lf 9371927868729675431980) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307415701) (lf 1103469879971020826) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089087) (lf 7674737329858134196246) (lf 2089087) (lf 2089087))) (node (node (lf 7674638256168252833928) (lf 123154362794070) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16577405095) (lf 8634031095177303195712) (lf 16577405095) (lf 16577405095)) (node (lf 69825364451359) (lf 16443441336) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178785) (lf 8191237164420267802660) (lf 3178785) (lf 3178785))) (node (node (lf 10404368998033136959498) (lf 128653330300956) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161633475) (lf 128657893703776) (lf 14161633475) (lf 14161633475)) (node (lf 16040911047) (lf 7231889363602151653384) (lf 16040911047) (lf 16040911047)) (node (lf 3293521) (lf 936859785516154954) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1335435) (lf 85770966990876) (lf 1335435) (lf 1335435)) (node (lf 3422871587) (lf 1144040757645852712) (lf 3422871587) (lf 3422871587)) (node (lf 7449731147) (lf 891787500862357512) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 8781559983183671934988) (lf 811091) (lf 811091))) (node (node (lf 774704907479523466) (lf 981890277923356683) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1062946280693858444) (lf 981894675969933364) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564368585) (lf 1103512761327796256) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 7674737332057157451802) (lf 3195139) (lf 3195139))) (node (node (lf 46732801122323) (lf 123154362826848) (lf 46732801122323) (lf 46732801122323)) (node (lf 1556634) (lf 123158724870216) (lf 1556634) (lf 1556634)) (node (lf 1144036915530023070) (lf 1103512763877933126) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309867) (lf 936849888703545382) (lf 3309867) (lf 3309867))) (node (node (lf 10478164980977407000588) (lf 1116978477548732444) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 116561454579844) (lf 1117009263874195540) (lf 116561454579844) (lf 116561454579844)) (node (lf 61030211084363) (lf 7305766411889671651336) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490139) (lf 999917877686157380) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 1116978478823964700) (lf 9463472261) (lf 9463472261)) (node (lf 11544076450) (lf 8633941012189639344172) (lf 11544076450) (lf 11544076450)) (node (lf 53331750412361) (lf 1103489670241091596) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007253) (lf 7305703368091958116372) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 1144024264971190283) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 1144030862041055284) (lf 11745452199) (lf 11745452199)) (node (lf 121510733439131) (lf 101166210785318) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178765) (lf 936849888300892192) (lf 3178765) (lf 3178765))) (node (node (lf 1252047977422446598) (lf 85765396955164) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1564847) (lf 981894676641169480) (lf 1564847) (lf 1564847)) (node (lf 123709622460577) (lf 5534689829625983565832) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506485) (lf 882806693443436586) (lf 3506485) (lf 3506485))) (node (node (lf 1302559) (lf 119852807651368) (lf 1302559) (lf 1302559)) (node (lf 1035941177416278150) (lf 1035947767908483158) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941613) (lf 5534689831825006821388) (lf 1941613) (lf 1941613)) (lf 3457383))) (node (node (node (lf 1122439) (lf 136348502523944) (lf 1122439) (lf 1122439)) (node (lf 1333091880732491784) (lf 954857684774584364) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6107603027) (lf 1103496267847827476) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 828750302432985110) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214731785) (lf 15704342539) (lf 2214731785) (lf 2214731785)) (node (lf 11879702701) (lf 139646433263668) (lf 11879702701) (lf 11879702701)) (node (lf 6241820701) (lf 1103512761998884906) (lf 6241820701) (lf 6241820701)) (node (lf 3227927) (lf 828759099465662500) (lf 3227927) (lf 3227927))) (node (node (lf 12416360585) (lf 981870486713958428) (lf 12416360585) (lf 12416360585)) (node (lf 106115624272048) (lf 136353669906516) (lf 106115624272048) (lf 106115624272048)) (node (lf 59930162274341) (lf 972862191034384392) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227975) (lf 8191237171017337569328) (lf 3227975) (lf 3227975))) (node (node (lf 12819095707) (lf 1117002666804314152) (lf 12819095707) (lf 12819095707)) (node (lf 14564270279) (lf 9371954915616207143002) (lf 14564270279) (lf 14564270279)) (node (lf 13503584176538181550126) (lf 7305586270103599759372) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506547)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 106113677893777) (lf 128649974693928) (lf 106113677893777) (lf 106113677893777)) (node (lf 981897982089117834) (lf 1103458883646619656) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906513073) (lf 891813890684928012) (lf 15906513073) (lf 15906513073))) (node (node (lf 1400971) (lf 119855827861556) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786292748) (lf 9150593961442522431532) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 9003002017000365523092) (lf 134704671178778) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902398014) (lf 999917874599149590) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422724115) (lf 136347495612423) (lf 3422724115) (lf 3422724115)) (node (lf 104465954029718) (lf 981890278594658368) (lf 104465954029718) (lf 104465954029718)) (node (lf 123710025195727) (lf 1103496270666399806) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326241) (lf 972891879727824932) (lf 3326241) (lf 3326241))) (node (node (lf 14698127515) (lf 8634031075386093895708) (lf 14698127515) (lf 14698127515)) (node (lf 46734143692867) (lf 15704342628) (lf 46734143692867) (lf 46734143692867)) (node (lf 15503777959) (lf 7231916385199915925512) (lf 15503777959) (lf 15503777959)) (node (lf 3424597) (lf 1071971072872398928) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597603) (lf 10469212167) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 864785690750517292) (lf 15235063971) (lf 15235063971)) (node (lf 14027448523) (lf 1103496267042521096) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 972859992816402452) (lf 2023669) (lf 2023669))) (node (node (lf 647185) (lf 1144019867529101376) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 1117002666804314164) (lf 4228259887) (lf 4228259887)) (node (lf 16711885001) (lf 134702523777060) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 8781388857392947822624) (lf 3318163) (lf 3318163))) (node (node (lf 10182836931262867980292) (lf 1117015861950873696) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564735) (lf 136352864600136) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348640) (lf 1103512764146368586) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3440941) (lf 8191210143922015158310) (lf 3440941) (lf 3440941))) (node (node (lf 121506840682651) (lf 9372062967922403770396) (lf 121506840682651) (lf 121506840682651)) (node (lf 56629748359235) (lf 9371927890719907987540) (lf 56629748359235) (lf 56629748359235)) (node (lf 109412288176133265261412394) (lf 7674728314962298044424) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375457) (lf 999917878491463760) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 3489988619) (lf 10000375941) (lf 10000375941)) (node (lf 11544076420) (lf 900814490185564204) (lf 11544076420) (lf 11544076420)) (node (lf 1513262256791076880) (lf 134704671064076) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147479) (lf 891813891221798932) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302663) (lf 704523) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 136347495612468) (lf 16040452263) (lf 16040452263)) (node (lf 122610245001371) (lf 1103490771497566246) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 7305793446681575456800) (lf 3326221) (lf 3326221))) (node (node (lf 1302679) (lf 1008892084880736284) (lf 1302679) (lf 1302679)) (node (lf 17114325151) (lf 8486511190180933402696) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976446263456) (lf 7305577260705321746440) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277119) (lf 999900283755282474) (lf 3277119) (lf 3277119))) (node (node (lf 6375612447) (lf 139646432870440) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 123152013983830) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941739) (lf 6124985642184786214924) (lf 1941739) (lf 1941739)) (lf 3457387))) (node (node (node (lf 1122313) (lf 139646432772107) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 9371900847131911159852) (lf 11745468587) (lf 11745468587)) (node (lf 14295916739) (lf 1103472078725873686) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521802424) (lf 828753600967917590) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5436088337) (lf 16644137080) (lf 5436088337) (lf 5436088337)) (node (lf 12953460881) (lf 109964048269376) (lf 12953460881) (lf 12953460881)) (node (lf 15101305045) (lf 1103492971191943216) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 8191147092427720228900) (lf 3162395) (lf 3162395))) (node (node (lf 14563942537) (lf 105563585773596) (lf 14563942537) (lf 14563942537)) (node (lf 106115221553312) (lf 819286) (lf 106115221553312) (lf 106115221553312)) (node (lf 107598678076771388835266596) (lf 7674566185375712411656) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408201) (lf 972891880533131312) (lf 3408201) (lf 3408201))) (node (node (lf 14966841503) (lf 15033172008) (lf 14966841503) (lf 14966841503)) (node (lf 14027399365) (lf 8634112174264247173210) (lf 14027399365) (lf 14027399365)) (node (lf 16040943791) (lf 828750301761896460) (lf 16040943791) (lf 16040943791)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 15100813457) (lf 1117012562409111592) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 1103469878763061256) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 958563) (lf 7674701295563557027852) (lf 958563) (lf 958563))) (node (node (lf 9887580933094851559428) (lf 136347495333899) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390292621) (lf 9150638997438796218412) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 1103478676466827296) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203773386943) (lf 828753601236353050) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5570224147) (lf 1008926169741606923) (lf 5570224147) (lf 5570224147)) (node (lf 1107989974287171734) (lf 9371954901322555981888) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 140202833862815) (lf 1103492972534120516) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 828755801064947750) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 981870487385358364) (lf 1286173) (lf 1286173)) (node (lf 55531042021381) (lf 136354877866086) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143297191) (lf 882806691161735176) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359063) (lf 7305793463174249873470) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 1008892084880637959) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 94563771777068) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 1103463281961631756) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 8191075026037589147668) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 109960223178824) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 15033172020) (lf 7449468971) (lf 7449468971)) (node (lf 104576584825608357357961290) (lf 1103490771363348516) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3449251) (lf 8191102054232423186464) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670547) (lf 126452897726564) (lf 117108525670547) (lf 117108525670547)) (node (lf 11732696719620923834398) (lf 9150539933640156676168) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025212113) (lf 134705074339934) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178801) (lf 8191237165519779430438) (lf 3178801) (lf 3178801))) (node (node (lf 88521223348365) (lf 94563771711528) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687948871) (lf 1053958868151599188) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411962059) (lf 7674737322161552801800) (lf 131407411962059) (lf 131407411962059)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 9060401192) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794660253702) (lf 11543429164) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15101206735) (lf 1103472078591655956) (lf 15101206735) (lf 15101206735)) (node (lf 17114800375) (lf 972885281584218132) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695903) (lf 15033491552) (lf 1695903) (lf 1695903)) (node (lf 35737416622125) (lf 1035947767908483124) (lf 35737416622125) (lf 35737416622125)) (node (lf 999920078253801626) (lf 1103503965637296166) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260687) (lf 7674737335355692335136) (lf 3260687) (lf 3260687))) (node (node (lf 10805764233) (lf 1144000075715117084) (lf 10805764233) (lf 10805764233)) (node (lf 35738356162593) (lf 1117002666804543560) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 7231799291609604079624) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 891813893100847152) (lf 3408193) (lf 3408193))) (node (node (lf 4228112407) (lf 105559827677224) (lf 4228112407) (lf 4228112407)) (node (lf 1477220814650114056) (lf 126450683117654) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 69826438324327) (lf 7010429357724455305228) (lf 69826438324327) (lf 69826438324327)) (lf 3244399))) (node (node (node (lf 79791760605864921497911300) (lf 94563771711499) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15772016811) (lf 1053936877918928940) (lf 15772016811) (lf 15772016811)) (node (lf 981901281160872082) (lf 134702523662358) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007725) (lf 7305703369191469744150) (lf 1007725) (lf 1007725))) (node (node (lf 11879456909) (lf 116554004594699) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703204) (lf 116561118134336) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332690034775) (lf 1103512762401538096) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 936849888569327652) (lf 3293467) (lf 3293467))) (node (node (lf 972865490509791368) (lf 900805694092541980) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 5033746499) (lf 123159932829786) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 7305649318299359805448) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195211) (lf 118760410644548) (lf 3195211) (lf 3195211))) (node (node (lf 35736342732817) (lf 17046683688) (lf 35736342732817) (lf 35736342732817)) (node (lf 13490495625) (lf 9372063002007264231514) (lf 13490495625) (lf 13490495625)) (node (lf 17114718415) (lf 7674584201973245181964) (lf 17114718415) (lf 17114718415)) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 10625756967207516225552) (lf 1035944469373550632) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7969930299079227113608) (lf 9372063005305799114848) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1958125) (lf 7674593209172499939340) (lf 1958125) (lf 1958125))) (node (node (lf 1138699) (lf 109960223064116) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 8486484153190006341676) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726246480931749908) (lf 134704671146006) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007261) (lf 118759605059606) (lf 2007261) (lf 2007261))) (node (node (lf 11879587985) (lf 1144030862645379156) (lf 11879587985) (lf 11879587985)) (node (lf 12819308695) (lf 128655746220096) (lf 12819308695) (lf 12819308695)) (node (lf 69825498701903) (lf 114361558278224) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473693) (lf 8191210142822503530532) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 139652607492186) (lf 13624729795) (lf 13624729795)) (node (lf 15504007367) (lf 7674593206973476683784) (lf 15504007367) (lf 15504007367)) (node (lf 3211601) (lf 118760544862278) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335431) (lf 1105931) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 126450683117608) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 134702523547656) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 8191246158425383026700) (lf 1007715) (lf 1007715))) (node (node (lf 6346382602072256233604) (lf 12886007872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907620) (lf 1116998268757737524) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12618104419007622332438) (lf 1103496268653133856) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1148553160883421374) (lf 909828290133966874) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14161240211) (lf 1117012562409111563) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 116561655005256) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621479582) (lf 1103496271203270726) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162411) (lf 882806693175001126) (lf 3162411) (lf 3162411))) (node (node (lf 51129505521677) (lf 9150593952646429409308) (lf 51129505521677) (lf 51129505521677)) (node (lf 954873085387358340) (lf 981901273039814740) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2040009) (lf 999900281473581064) (lf 2040009) (lf 2040009)) (node (lf 3391835) (lf 972891881875308612) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 1053928083772227612) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275589) (lf 1144008871808237612) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040845519) (lf 1103473177566429196) (lf 16040845519) (lf 16040845519)) (node (lf 958549) (lf 7674593213570546450452) (lf 958549) (lf 958549))) (node (node (lf 1187975) (lf 1053952273028038728) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 17046683700) (lf 11879702695) (lf 11879702695)) (node (lf 122610379350219) (lf 1103512761596231716) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 7305703374689027883040) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 1117021358502264843) (lf 1237015) (lf 1237015)) (node (lf 17114341567) (lf 1053952271081717832) (lf 17114341567) (lf 17114341567)) (node (lf 123709890961617) (lf 7305541231908302716936) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391797) (lf 999917875672891430) (lf 3391797) (lf 3391797))) (node (node (lf 990879889489084556) (lf 105557411659816) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 927851487757353094) (lf 9371999948313946046548) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1071986469458493610) (lf 8781587002582412951560) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3457381))) (node (node (node (lf 188423) (lf 9328951336) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 128654404042796) (lf 22542605918217) (lf 22542605918217)) (node (lf 1008921229322158224) (lf 1103489670777962516) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 972891878654083092) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 1138788) (lf 2214731789) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 1117015860944044084) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241869853) (lf 1103490771766001706) (lf 6241869853) (lf 6241869853)) (node (lf 3277077) (lf 972868789983297572) (lf 3277077) (lf 3277077))) (node (node (lf 14564139159) (lf 9150359765465805717532) (lf 14564139159) (lf 14564139159)) (node (lf 106115691389105) (lf 14227898452) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442819) (lf 828747002958528520) (lf 15772442819) (lf 15772442819)) (node (lf 3227973) (lf 7305793455477668479024) (lf 3227973) (lf 3227973))) (node (node (lf 12819112095) (lf 109957874253864) (lf 12819112095) (lf 12819112095)) (node (lf 110514274869385) (lf 1008926170010091610) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438291503) (lf 972858892767887372) (lf 69826438291503) (lf 69826438291503)) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 123151745466408) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 1144050653250650212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040730801) (lf 7231916387398939181068) (lf 16040730801) (lf 16040730801))) (node (node (lf 614411) (lf 116553870114827) (lf 614411) (lf 614411)) (node (lf 59926403915789) (lf 1008900881242652716) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330671253) (lf 1103472078994309146) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438225983) (lf 972886381230080022) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1204243) (lf 123151745466379) (lf 1204243) (lf 1204243)) (node (lf 12819161239) (lf 9150539929242110165056) (lf 12819161239) (lf 12819161239)) (node (lf 69825364418591) (lf 134705074077790) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211553) (lf 7674737337554715590692) (lf 3211553) (lf 3211553))) (node (node (lf 10671595675) (lf 136349911810076) (lf 10671595675) (lf 10671595675)) (node (lf 15235375299) (lf 136354475212896) (lf 15235375299) (lf 15235375299)) (node (lf 16040911015) (lf 7305676339897124077576) (lf 16040911015) (lf 16040911015)) (node (lf 3342673) (lf 1071967774337515594) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 774704906874748956) (lf 1597579) (lf 1597579)) (node (lf 6644097059) (lf 1117021358502264872) (lf 6644097059) (lf 6644097059)) (node (lf 6375989319) (lf 1103490769484300296) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 8191291194421656813580) (lf 811059) (lf 811059))) (node (node (lf 774704907278172292) (lf 1008911878707740736) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1433647) (lf 1008916274136809524) (lf 1433647) (lf 1433647)) (node (lf 16711885013) (lf 1103473179177041956) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 7010501426313609642016) (lf 3227907) (lf 3227907))) (node (node (lf 29139004465157) (lf 123152013983755) (lf 29139004465157) (lf 29139004465157)) (node (lf 12752076954) (lf 13422592072) (lf 12752076954) (lf 12752076954)) (node (lf 1843297) (lf 1103496271471706186) (lf 1843297) (lf 1843297)) (node (lf 3326251) (lf 118759605190694) (lf 3326251) (lf 3326251))) (node (node (lf 10478164982626875768844) (lf 1144000075715608604) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 116561655931012) (lf 8265123246295321624660) (lf 116561655931012) (lf 116561655931012)) (node (lf 61030076604459) (lf 7674701293364533772296) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539291) (lf 972891882009526342) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000343173) (lf 1144000076319801372) (lf 10000343173) (lf 10000343173)) (node (lf 94569074278532) (lf 109962706092076) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750363153) (lf 1103490769752735756) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 7674638249566820237332) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 14228185172) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 119852807929908) (lf 12819226795) (lf 12819226795)) (node (lf 121510733373595) (lf 134702523793446) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 999900283084193824) (lf 3195149) (lf 3195149))) (node (node (lf 10256777031044682629126) (lf 900805692213231644) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564831) (lf 8634058121173113978952) (lf 1564831) (lf 1564831)) (node (lf 1013431976714764496) (lf 5903624711100845686792) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522869) (lf 891813892698193962) (lf 3522869) (lf 3522869))) (node (node (lf 2214846491) (lf 123151745187880) (lf 2214846491) (lf 2214846491)) (node (lf 1035941177349128326) (lf 1053962166686400598) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742821) (lf 5682263784414951669772) (lf 7315742821) (lf 7315742821)) (lf 3359083))) (node (node (node (lf 1237127) (lf 136347495235595) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 8043735273822407524396) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 134704671129620) (lf 6107619411) (lf 6107619411)) (node (lf 25233924212) (lf 7305631311597431685142) (lf 25233924212) (lf 25233924212))) (node (node (lf 3288473609) (lf 16643981319) (lf 3288473609) (lf 3288473609)) (node (lf 12953460911) (lf 1117021358502264884) (lf 12953460911) (lf 12953460911)) (node (lf 15101305051) (lf 134702523875376) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 7231916400593078714404) (lf 3277079) (lf 3277079))) (node (node (lf 14563844233) (lf 1008892084880834588) (lf 14563844233) (lf 14563844233)) (node (lf 106115624272032) (lf 139652204838996) (lf 106115624272032) (lf 106115624272032)) (node (lf 13134604257418382426180) (lf 828750301493461000) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3260743) (lf 7674737344151785357360) (lf 3260743) (lf 3260743))) (node (node (lf 14966579355) (lf 14227767336) (lf 14966579355) (lf 14966579355)) (node (lf 119310502125705) (lf 1053962166686482522) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943847) (lf 828747003226963980) (lf 16040943847) (lf 16040943847)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 123705863938193) (lf 136347495612456) (lf 123705863938193) (lf 123705863938193)) (node (lf 1053955576127045770) (lf 1103463281693196296) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1712305) (lf 909828289194442764) (lf 1712305) (lf 1712305))) (node (node (lf 1663115) (lf 123154362794036) (lf 1663115) (lf 1663115)) (node (lf 11068532857727317475340) (lf 9371954890327439704108) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002018649834291348) (lf 1103472079396962336) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310388959) (lf 828750302701420570) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5570207763) (lf 136348502523990) (lf 5570207763) (lf 5570207763)) (node (lf 135252682408102) (lf 8634058116775067467840) (lf 135252682408102) (lf 135252682408102)) (node (lf 140202833862875) (lf 134704671473726) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195173) (lf 8781587017975575740452) (lf 3195173) (lf 3195173))) (node (node (lf 14698143899) (lf 981870486714236956) (lf 14698143899) (lf 14698143899)) (node (lf 55530236715075) (lf 16643981412) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407143526599) (lf 7305703361494888349704) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473749) (lf 122060287705182) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7158066364012550996100) (lf 10469212171) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 900814488306352172) (lf 11476983971) (lf 11476983971)) (node (lf 14027448519) (lf 134704671031304) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 828747003763834900) (lf 2007267) (lf 2007267))) (node (node (lf 253963) (lf 1144019866924613643) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 14227767348) (lf 7449485359) (lf 7449485359)) (node (lf 1117015867454554312) (lf 101166076616740) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326211) (lf 828753601639006240) (lf 3326211) (lf 3326211))) (node (node (lf 10182981046450943836164) (lf 1117015860944044043) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823350956079) (lf 139651399532616) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401457250336) (lf 134704671621200) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457325) (lf 7305793449980110340134) (lf 3457325) (lf 3457325))) (node (node (lf 86322065875085) (lf 864785690750451752) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 1008922871475208276) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288167125515646877738) (lf 972885280778911752) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 109960223064104) (lf 11074117765) (lf 11074117765)) (node (lf 56628003282983) (lf 8486403088396713525292) (lf 56628003282983) (lf 56628003282983)) (node (lf 12396644407632502259728) (lf 1103503963892465676) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800679) (lf 936849887495585812) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433735) (lf 14630838362) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 139646433148980) (lf 16040583343) (lf 16040583343)) (node (lf 120410684874907) (lf 1103492970520854566) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 7674728328156437577760) (lf 3162383) (lf 3162383))) (node (node (lf 10805764245) (lf 85768618180636) (lf 10805764245) (lf 10805764245)) (node (lf 17114325167) (lf 8634085142770878251080) (lf 17114325167) (lf 17114325167)) (node (lf 1013430876934635680) (lf 7674512142180183867400) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309887) (lf 7674737340853250474026) (lf 3309887) (lf 3309887))) (node (node (lf 2080595991) (lf 900825483422728232) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 1053965465221333078) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726061) (lf 6272559594774731063308) (lf 15906726061) (lf 15906726061)) (lf 3506539))) (node (node (node (lf 40134926016521) (lf 94561490010123) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611234467) (lf 981879282807259180) (lf 11611234467) (lf 11611234467)) (node (lf 14295916691) (lf 1103473178237517846) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 7305658333195195957270) (lf 1040507) (lf 1040507))) (node (node (lf 5436219409) (lf 17046683659) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 8486403099391829803072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101304989) (lf 1103496269726875696) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 882806693040783396) (lf 3195163) (lf 3195163))) (node (node (lf 14564139169) (lf 8633941003393546321948) (lf 14564139169) (lf 14564139169)) (node (lf 1597507) (lf 15704342614) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382180388) (lf 972865489569316872) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3457353) (lf 891817192172601406) (lf 3457353) (lf 3457353))) (node (node (lf 1318945) (lf 819240) (lf 1318945) (lf 1318945)) (node (lf 114912455598217) (lf 9150621008329054142554) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718439) (lf 7305631306099873546252) (lf 17114718439) (lf 17114718439)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 85770966892555) (lf 1204357) (lf 1204357)) (node (lf 15101075617) (lf 123152013983784) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 1103472077786349576) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 7305793435686459179020) (lf 1007735) (lf 1007735))) (node (node (lf 9887652990688889487364) (lf 136348770959412) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 9371999926323713490988) (lf 95119232770189) (lf 95119232770189)) (node (lf 65427317907479) (lf 134702523744288) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204243271902) (lf 7453250302382673575962) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 3422773267) (lf 119856096378970) (lf 3422773267) (lf 3422773267)) (node (lf 135252682260630) (lf 1053947873035321408) (lf 135252682260630) (lf 135252682260630)) (node (lf 140202699612367) (lf 1103496271069052996) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260711) (lf 828759099599880230) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236565) (lf 8486484144393913319452) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953868501719538221060) (lf 139653412798566) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805189808295) (lf 891813890416492552) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408215) (lf 7674737351848366751806) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483101701) (lf 1008892087498440732) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 981879282806980652) (lf 29140078370853) (lf 29140078370853)) (node (lf 14966972619) (lf 1103464381473275916) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 7674584206371291693076) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 1008916274136809483) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 819252) (lf 4228243495) (lf 4228243495)) (node (lf 104576584825608357357961242) (lf 1103492970386636836) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 828755800662294560) (lf 3383707) (lf 3383707))) (node (node (lf 14295474325) (lf 136347495727115) (lf 14295474325) (lf 14295474325)) (node (lf 11732696719620923834398) (lf 981894675970048072) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025212065) (lf 134706148081774) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211569) (lf 7674737338654227218470) (lf 3211569) (lf 3211569))) (node (node (lf 121506840682637) (lf 981879282806915112) (lf 121506840682637) (lf 121506840682637)) (node (lf 98530627489893313900199942) (lf 1117009263874310228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411765419) (lf 972886380290555912) (lf 131407411765419) (lf 131407411765419)) (lf 3539297))) (node (node (node (lf 13221798021) (lf 119855827861544) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 119858310889516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101206729) (lf 1103473178103300116) (lf 15101206729) (lf 15101206729)) (node (lf 2040055) (lf 8191237155624174780436) (lf 2040055) (lf 2040055))) (node (node (lf 1695919) (lf 15033171979) (lf 1695919) (lf 1695919)) (node (lf 35737416622121) (lf 1053962166686400564) (lf 35737416622121) (lf 35737416622121)) (node (lf 990912328639266970) (lf 1103512761730449446) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293455) (lf 972886381901168672) (lf 3293455) (lf 3293455))) (node (node (lf 12416458903) (lf 774704901304713244) (lf 12416458903) (lf 12416458903)) (node (lf 175926223028272) (lf 9150639012831959007304) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 7305586267904576503816) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 936849889374634032) (lf 3440961) (lf 3440961))) (node (node (lf 6375596055) (lf 1035933474257109032) (lf 6375596055) (lf 6375596055)) (node (lf 1477224663142154248) (lf 128649974808662) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 61030076833839) (lf 7231790286609372577804) (lf 61030076833839) (lf 61030076833839)) (lf 3260783))) (node (node (node (lf 9740205152083120300038) (lf 981879285827190828) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 15771984035) (lf 1116987273641639980) (lf 15771984035) (lf 15771984035)) (node (lf 1744981) (lf 1103486372377247766) (lf 1744981) (lf 1744981)) (node (lf 1007709) (lf 972874286601994262) (lf 1007709) (lf 1007709))) (node (node (lf 14026940557) (lf 1035944471588290644) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703188) (lf 12885606464) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825498701915) (lf 134702926594110) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326235) (lf 118759605174308) (lf 3326235) (lf 3326235))) (node (node (lf 972878685320429716) (lf 8633977032190565351452) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 13356277955) (lf 14630551642) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 7674584199774221926408) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 999906881764573252) (lf 3244363) (lf 3244363))) (node (node (lf 53330676293661) (lf 116554004594728) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564335817) (lf 1053965465221365856) (lf 14564335817) (lf 14564335817)) (node (lf 17114718383) (lf 972867688861040652) (lf 17114718383) (lf 17114718383)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p33882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0c173511b86ba080a88cc3d708a5445e2c78262a22b417c36046b580ca023c35a90f4a2271bdc3b54419812e1062877c07107d643ba872c37d21c92f3e5fd8be90a062f3a835d06b0185412e15c904aa223042c886510f8f0a115a3bec8010ef9443604a82c501c11b5e03280c30dae1ffc360807d000e4372885c2f301c1107604b841ca21301c416380e0a20f0f64228510183b2022c88050eb80ca43aa882c4390a59440e223852ca20304640a74419886a1062878d0f1083943fe01d809ea1fb15fc2f650fb863e057c18b46df81861b7c87cc7b10fc617b2395c6c50e5543d6210806506fa43d287bc06521eb0f5c1e050f3818640dc36b46db8db6030a878c02901c11b6e36d86c500f943be2ca83cca1db153423350eb801201ea874c3e908cd1b8637080c2a1cf01940a550e58b5e103a871c5311fa543863628788a1bf1b5c06150dd84aa096a3f5c8070fd618ca86dc52f08ad43661bf90d7891a0e9a86ac06504ce00fc03c50d385e20dc23a0c6c50e814346076826905661c82175c35d05d5433e2988456a0ab1a3c2f6472180ca41dc3d8872104b2004c0039054a0ef019436486f120ed41ae835825ca19b1a3c19f47558fc21d52865c28305ed432637686f8a0b70064061905b0d591cb63d8872c8ecf1fbc3b350c784660aa23b9c7590ee5420e84180c2a18b015c861c29f218308cc12546d98db2030a82ec0c320ba06227e9c0c308ae3f4c36b50bf81fa0bda85ed08d040542ee03280e5013601ec85cc6c50da142de271846f09fa12fa85ac4fd180509c60468270a147190c85150b385c20d92858c06501da074410181490dda1c42857c78f0eb21b521e3c073086e0dfc1e350ad8e5a1ec436950ab81fa0a8417b5087812203f41509086a1531fd43af466b8cd6429e34187f3100e2012392c7e70e491bee06186fb00f542968068534a147194433550a1902a1e9e40387a68feb1fdc3fa509f8dbe030a84ec32106dd426e22f8556a13314b421c8556a12f1e8c3de881a8f27201c3c9509584320dc234ac6590a061a52336c66d0d05204640988112075424e21d80e08e3303e438c47298186416c39447278ffe1c9a848c22b0afe097a38ec7ef0e39423638886c58fde1b12836c06904d242320a7c067018641b40a7508f812e106239fc09101551b3e367873f05cd423601e8078a11720043675049a0920b9a35fc6bf0d29422632186bf2075421e02b80a6a10b2004394506ba0d61c7283ec06920f9420e36b87ff0d9941a6074828b05cd1c66048804d014d1ae6026804f03911ad63b980c30d721b82355c7190e421aac35a86c10ee241a2840c6db018541a6834807c8edb1fbc3b6507f8e421ec43b8507d8456096a83dc37d093a0f1283cc1190d6541de03c800502913f760288fdca0eb1b3c39fc8010e7d41ce04b9071886a0382837d06d01851ace35980c28ddb1fbc376506d8dda41ae3f786da8d671acc36e42e981861b7c17487438d6a1d0a834c00907811ba63ff86e8a0cf019c01f80ed20cb01e4823c0c30df7411c36046ef8fc21bea359c6b30dde0522054c091015141468288718a0c7075c0a450618ffe1c6237bc8010ded417e3ff8768a0bb1bdc82dc8010db141663868204a0af032417b471f8dde1f8438f5055829201e4829c6e920a31ffc36046e390021b8a7f3c0971fcd413e35a8720a09b20543e8c8070fa1095639080c30d6a1b7a126c24d00420952825c22b04b14126061873d208f1ffc36b50458ca21a4c7e0cfc10cd1410e039837f07954106011803504950fde02983f68d7f204435f880390061a0a81fc5f70d4108e611c8640a07b194c334503b8ca240923a3c8070e8d1af63fa86bd0ebe0d7a81cc2d906bd40de355878508a540d632d83b9094540ce32f90318c960c9433a502f8cbe192c1918674a05b1754345502b8f26201c3db502983fe0d82813c1f7027e0712812c6770d291d263a483610d7a1d7a3cac7f70f291e963d288130e01408e32e86a0a043204c3d2501f820e0bda80ec4a30f221e76409879ca027404c320501b8fee1d2280cc371202f0bd417780e0a02b181c3455013806200cc2b55011859a0a02807c533201b1fd43fb87b8a017191c2358482a013007c01983a6a00f08cc1985005865a0cc404a8233059e0a02801c34706593f461c38fd0a003025c21e838708393ffe17387190ffe1cf27fec0c9019a14927fdc2b505d20cf439e87518ffe1d427fcc073078d3fde3b78ff58fc21bba7f9c3c91fe3161c2c886409fdf034c06c80369fdb1a0c3e287f710113fae11a86409fd301cc21e83c69fcf10fc20e4fe5888e03827f1c4391fc307a42924fdf884211527eec06d080602127edc64b0cba19d27ecc0db04453f5e036810301093f5603683fd01093f4e3ff87849fa3025c21e84149f9f152c3454527812e0e047e745238a4e037429143f780da04141fb80849f9f10d420a46bb8d060d7c40288070eb919b640486bd0e92201435d87f30cd93f3625e8fcb8d061e9440988029f93190c33585711f8f1fcc3e1c8070f853f1614986830e6e1f9c4054fc389c612fa22cc45908c203827e0c7f11f7f204c4084fbd8c7a18e419284b30ce919be093819a88ef190c337447588ea11dc01b4fbb8c8619b6336862505f93ee6271867b09fa11bc25e46698c8619a27dbc3b907b5) (ReplayFast.packedGroup 6 0x47f602c80a8a3f7016c12851f9a1161daa88ac3c1222a01f28fbc44303c619bc26982170a49448e0f48109224547d6033849d101a3fde7fb814aa3e7010c03380e723e2201437486cca3e3069404d51ef856a0d7419d51ed8ac2170a8f5c2b523d30d7484f87570675476607491d8a3cf03a402390baa3cb13dc0e551e380820f541e091e1a22a01ea7b5c3d51ed519be269866ea33f026c8cf82049fab040c0298fd4a3bf07740a451dd87520eb41fc84f10925476e07591d9808e027a8ebc05123ab101404251d3807e01f28aac56922a9474625c85248b3710e429545978b2e166c32051cf8ad619028e6c4f90d150e2e1c583890c81417604682bb20b9472e828825a837f06fc05451c98bfa1a7a8e3c2c9020e0da417b51c5a00e09428e1c22721aa470682882589f1f109c2118f8f1f0616341f283c8a37f10943de51b180760f648d851bd8d9646ee3c78456a373184c34551b780aa1cfa82cc6e920b146d62ea85f10b8d46ce27187e8a26f01bc89b51b1a31e01ea30ac6150d1546be15e90808da71cb436987e4a35b006c05451ab80aa02a28d4c5d90555469e16481f522493f960fa8fe4a34b0de41df51a38be603828d0c205013a467e845870e9fcb0b5c7f2519d88860f328cdc6e50da146663718136a32f17542e4519586fe464e2218ff8a32300ec03c518f8d86422c04e50d980ba43628c6c3eb1ff1462e21b8ff8a3130f947fc51878b1a0f3a8c2c71f04bd460e0a591819fea1ac28bfc43708cd45f6308868aa2f70dfc7fc51798c961a2a8bbc49d029545d63de9058a193052c864818aa2e71ec42f5517186fe0f3a8b7c027049545b62bc83cea2d7015c05442539fd6094a8b4c6c500f9459e1bc83c0a2cb10dc1e75163837a02a28b0c04d0151457e1bf83e5075545767f68574a2b703ec39f514387a2119a894c7a30c65449e08c81cf0d9a1bd40c4512181fe1cfa88cc37f0755441e2eb82a8a2031a0c3b08360a1ff06fc3454383870a0e0c32050f783b61ef2873c07921cb414c83150df884e114a86ec19d0151434640487bb0a65433e0848466a0ff41fc1e050558866415285dc0892241424603490dca0d701a483546bf8cee1afa7f9c0731fe5422607b91188d6b10a435a46ab80d61aaa833c1d120cd41ee0789106a08b109486742eb856a0baa7e1c08f21c9204e15f9100901f01ac848480d885641ea405c6772111201e04490ba900b07448a1480180e644a23ffc073224d1fde0e890e68fdf074486847e7884643da3f2c08921fd1f8e33b904480fb019403e407980ca01e203dc06500f501fe032807e8b7319e42dc45b58cf216d22dbc6790b6d16ce33c85b28b6319e42d844c58cf61312260c67b098112f633d84bc8ae719142b945758c8a15d20c4c08b031109660348258813f022404f4273811a09ca0c5c08b03150636045818c878301ac1e0409b8112026a206c08f08190efe03583be878b01ac1e243c380d60f0a12fc06904bd096e034825a84bb01a412e414b80ce052a0a6c0670299052603381488817023c205409d81120272050c08901410c06324830085ff192417f43038c920c0a243c647090d1216323848485fb192417e440f811e103a348c6770d21130e33d84c2897f19ec25f47e18cf63f0a241c64709051a4e33b86928aef19142bb456f8c8a15ba2b8c6450ae11e863fb87a08f8b1fdc3e247d9900e2012399c8070e651c0e40387028d5f1fbc35746e58fde1b923dec7ff21bd1aa63ff86a88ef71ffc3ec47638ffe1dea3b0c7630ec11d3e3b1874e8e771d8c39d470b8ec61c2a3ddc7bd0f751eb63de87ac8f471ef43d147998f7a1e623bcc7bd0ef11c263de87088fab1f9c3ea47cd8fce1f323bbc7e70eed1f1e3f387c68d6f204c35b47cf90261f3a3acc7590fc91ece3ac87b28f1f1d643c747b18f621f8a389c7e10e251ab640086ac8ecb20043b2471790021c5a341c80f0d0520264068682900b201434147ed90161a0a3f4c8090d0518ce3f686328d6f1fa431940198d6e0062358c6b100311abe35780188d5b1ab400c46a98d52006285ec0ed00ca42f28acc1d905760cea825c0692095418e08c806720c5455e0e79156a1df10dc87750b78cf642da34ac6770d29404604a9010882b025c20a40af812202ba20bc097082d106e04b841a84c701c41314281812a0a02249c64d09250f2603983c8814f024405340ad812202b224bc64d092d12463268490892b193424a408580da021233ac64b0ce919be049866e8337024c0cd43cb80e60f2a1e6c07307993fa61c38fe89faf01447eb4fdd820a3f7285ed0bd00f1455e0458113033e06228aac567006d454e14b91518e961cde3f38736a0db03bc83642e5856a03cc1ae82e49fc715147f140ab81220a0c055514f8f0a11521e7c073079d45360f4852ca2971bb43a951498a8607a429551478be21a923abc7b10ead45162818a768f071d643c146f58ffe1bd28a1c1110291450601983aca27f024c0f79124a27b048c01b513b84863f2289cc23105aa445e0389116a26f07940705135806a0eb2899c23104a144c60a98128a06f0324066852c8ed340dc3b4512f85a21812896c06d00a2021236ec4390c31030e36e80c2a257058c18f512987e20212893c10b086e0382892c10b224710e40705121a106027a88fc53108a91b9e3f086e6a23b)) (q (ReplayFast.packedGroup 6 0xc9447f4f198486230218ec31d00e601c4036801b004e37247a38fb307ae3e6c13382511e313c861bc91e29dcb01c40368d871dca09ac790431d864a0c723b2d31105f91d063a082e6873f1d941cf4f9b8b4e215a49ec06d1b910c7618e8f9711ff036406a86750cba14aa461c25f0e3e052a18ec673063a036406a80710a563cc418e88c301aa0364295867300e63e4c3058f890afe3e6a461c673063a036406a84b5095e14ac014801b0b46230c47f893d07560e6c7bf539b86be1d8440e539989e606540e25397877221729cac4f9074d4e4e14d82f6a72313cc345538f80e201bc1a8831ea71b01c40368d811e3e09ac771538b84d2099c776431d8ce61974038806f06a20c729c4c3b907363de29c3c07300da367c1348f5ca70b006c0138250a70711ac81a85330f3a1ed29c0c07100de0d2418a537f81b2031c233537d899e10529bdc6c70ede0f5c87583bea3df074c8f746ab8d56096a9bcc22726ef0b0412d537588a245a68b48788a6e73fbc1e45371888a0f229b7c59525a94db606680cb0d3a18129b5c38108294da608383690446150c0c053678cc61a829b2c2b701d242029b1c40d0bd21ec43c05361897606329afc08d011636441948d6aa6bb075c08c814aa6b7019c0ef909ea6b30e3c320535789aa3f429aac2b904bd43260eb8119033e43229a9c0f901094d4612d934fa69e1c8a397c2730e5e4d3e3ac85e8a6174c2c2f44217842e11da9a6c6410b7b11042de838f082d4d2e20484dca693082c99b53478fda1f542d8534580e2098c01680e0a6871fcc3e1856ea68315742af8b9283571e940d5533f8c0e408a99ec5f70cc21a7a99dc39b267315742b752ff8c46189497f533789ee154a99ac66326670d24351528189d24a028dbc689038e46dc0e2533189c613fc25e5141803e4502997c5d304820b8414c532d895649a27c5cf811b520f547c5532b9b023c9c1ea8f28a6533c7479585af1e654c9e2578674a397472c03e53258c8613ac335503f866a227e330903e909b227c098884ca6470a2c7044577848215da990c097012613cc26e531f86fa416a954d2a90a694c762598674a637460440246338c664c663cc84829c73176c3494e379c7238dc0d08ddaa60f13bc9835317a5ca0bfa98ac091003a025401692faa627024404a92f105494c463e3874aa5f3024404a82f125f14c3e09f81c8a60b02440499304a61b04ac0e4530b8f62427a939d2730d054c262ae8570a60f025c049851709b94c1627b8219038d490e274864310121fa43cc9242a60711b42425301812e024c27892fca5ff121417f874f0f354bf623984de8b0b161432052fb84a20aaa97cc5d905514bde3f687c70add4bd63ea85b2a5e70aac978c01d005a0942919d2330b654b963a792e4a5df13fc25f52ed807601ec85c87e4842308441b752eb8122024c27b92e98426071a936d26d09054b9e2f88618a5cb1ff433452e3859a08dc13152e1a0a6052296fc2c725a94b7611d8640a5b7190411d8330a5b33ee427e87a70f6e14d296bc08d0562427a96ac23104c54b4e03482270d514b46083836b05ed4b3e047842b0f794b3607780f11de14b2e07e829d0e7d4b262d58280a58f041c962c1e701c14b0e08392c183d2038295fc44507994af62ea85c2a5770d843ae875f0e8e1fd47dd481190221fc295cc55d1f913f1e7e38668a56f15742ba52b5a54e0384049833091c722e41cd88e2a3c347841df50a1a14212fa959c4150b954ac608480fb1bc94abe01d809ca15b12ec205409b8456026c8568270a55b075c08c8188a557438422952a98f762022953c095059e0382952c1110232373a951c5d90e7d4a8635686c2a53f1d741b0472b8e5609c294ec287253708ac138529980be094294bc05f006d4a562b192938cca1902948c2b104520a14139528f81be03341318021010949d621e9274a0df0744837814ca51b406c3af528b86820caa8d3d1a706e9484619a9210a34f469c2ab528983ee14d2943c55b0ae14a162358484a50311ac94052838f76206a940c695090a1e5440b527f896613dc2a8527d89ea1a2a93dc3350d2949e628a8416a4ef11cc2485275870e0f22939c70b035949c632583af8bb21a2a1d2c3a500460eba937c05f075d49b63cc8808a4d713fc2718534a4d313c42398492a4cf173c91052658c5e15ba931c50b098949862398494a4bf06540e445b590061f3c2da525d8a0614d292dc7ed0faa16da92cc7cf0e61495e27d903aa4ab09ec1985247a48e1212929c21906dd494619a832ca49f13cc925524d8f26140c3db8532a497065426d524989fe1302923c799248b1fec33452438fea12143118668a43313ac90c524188e61362885c2ed221548262729208a47f17fc2fe80e1041611942a9523d8bfe038291dc669042f42a41b0420b842e082c07052398956153a91bc13f092548d609881aca4671f543f65231866a0d82917c27b0b8948b6341861f0cd148ae13d832aa4530d1c912522785e21862912c5f10d41488e1198280a443023c046920aa43f1fd43e9521d83ee0dc290dc69b065948660458089242f07fc0d55215a16e484e90787a8a42307dc1b7520f8fea19a2906c43908ca0382905c55d0b6d482623684c2a40f01a43b8876d209e4816840800f04b5480e047842d0f79480604880fb01c147fe1bf83e31ff1) (ReplayFast.packedGroup 6 0x1c47a086170fde3dc27c4c26723853db60398fb2927b24c42508d4d00e601b449e8dbf1dce01b41e88dc507a63c8c6db48119022428a791c48f02d2155a773c06d1b4924f62508931127a14f40368c3722f93a660368c369ccb00a400d864d0755123e014801b091e0e9a72fc1690aa124c62508d4d00da24c472f854102e2369a72fcd4d094224c472f8e6502e212ac1e9806d1b3a3a0e1e88f9a9cd31ef48a74e659a9a24c40368ee691c7065419648cf91c6233a72fc9311cca3532727c663271d38ce2729302926312846a6893107aa0f641c980731c9e15047194e4f80e605c47b94931894235341e88073126215040b884ab1f36478c7bd4e479daa0f5c76b4e3382e23e22498c3d1095624c270ac6171ed924c67cd81711efd1286250831d1a9a0f4470a8e331a9a391c250893100e201b47278d811b3a0f4c6d186171b26218413293851af5393e25081711a9924c61e880290036435c498493384ce3bf2498c3d507ae01cc038886102e23dcc79386171d3112867238e331a9a12841eb8e5e8943391c719831d126a036406a806f00da37246b18e4f1cd224c4486852b0942198c334807300e21fcc3e189330bee1682734c3b91219393e1e880d9018e01b46db83d32771391e7348d4d1c9e391c039807100de05c40b591e31ee63ca47418ecb0c2e1fbc7ae4e699a9a393c732c07300da05c46cf4e4f80e601b46df8e4707a2036406380731f420f647274e479c66391c6a64e5f80e2009c8fd8e6910c1393631282fe9c8f0f44014801b074e123471d807300da009c6df8e45a3f64f0c7884e3b80e601c47a04d4d87a201cc014801b1a9a38ec73083a9273d38ee03680731a9a39940378f231c66353403680731aaa01c472286171c8e39326a6cd4d1c660f4472f937f1c75391e13488609c770f5c71d80711c8e4f0e13388609cbf0f446a683d507ae397c9e18e5b0d6e399a9e1c06f00da3c8e2a0854502f9397e7358e5f0d6f00a400d822f89560e9a116c22f045a1ada6adc57f058242043b683c5002a053a6a6c06d1aa235346a781771ab135360368d5b00de0f440fb817d1a9a15042558d571f364e7a6a6c06f00da35346ad8c171c660f4406c80d5063a24342958525126a12dc1dc84a108e613c449884950cc219a43f987c30c8224ce1c985590ac224b449985cf0add38ce1e880d9018e01b429780ab1c663c8c2338d56a7831dbc3b68ff5210200340a54f238a5e3c8a9dfc68d0a554ee62338dc49eef15742e785709e470f4406c80c71c66119c79147798ef21fea791c0ab00da371403680ab1dcf05c46d14e339c663b9c0b88f769dcf38cc05583d1004e3b9c23b87fb0ffa1eec3b085370a6613ac8fd80d9018e01c473484671e454e363be871aa70f156c2b74f2381da01c40378e931e8a3c540e8803f217a3c8c1af9369857e1c82791c0711e8a01bc3f78e929dcf38cc055831d00e2009c8fd886d1cd339a4133826b1e8a185c7914e699dce3c5413486171de5393e2338fae9c7f1d1c1814e3381560f4406c80c700e638cc2338e609c673ddc05583d126fe38cc71dd3851c7d38ce0388e4700de38cc18e82671c76393c410886d08ee18343fd8e690f7610c416090670a6d38ee73380711c8e01bc71981770fde38ea8d6c029003619341d58c669eef02ac1e880d9018e3ddc2338e569eef3ddc0b580ab07a2036406391ac9eef01bc0368f77030546b62338f909eef0f4418e84b7091a01cc1e880ab26fe3dce7c28f4387aa3dea74cc2691eb51b9e9c5938c81570f4418e807300da4ee43738d9f23c63e1c0558e551c2b123425b40ab8dce01cc9dc806d1b3e3e1c7c4806f1d06113c1e8831d01aa04ac01e81111d321b0436186c90dd2422c371874323be3ddc7a18e15015605ec9b4819d1e9f04dc23f84b6815701cc0388f29018e006c7ae9387056602ac1734f4380da01cc6cf803d02560354037809d0fca06740d281a31d963a9419493691e9e0a1c7ae4e9980da01cc6cf80711e5243549c28ef88dcf4ee4039806f0dce3a6474846e787a24f0437393ad273d389e06391ac8dcf0f4418e844f277211349df84b708fe05dc0638073003600f40888e991dc207448cd8e2721ba01c40398f43007a035c09b86e50dce1c44363820321aa41b41ad8f1321563dca8cdc1a523353a6622683d1063a4ee49e093bf096e036406a852508e613c49d684949be337c474c81a31bed37c60d2819f1be14efe1ec83d100e64efa9e0c44d07b24ee41e8807302e24efe9d68fa09b87099c42c4dad8ca21a42226d3b900da01cc6e0882700de357c226844f01b203540318dbf02e205dc6aa8d730222074429586b300e201cc0368d8505820afc6e1869d1b594ef618e84b6a777122425b53b987a60f5c18e80d901aa01b49da8db71b3a36e49dc852508e613c40b88494a757036401493aaa77301b41e983d71b6e0f4425b53b786fa102a9dac3d127594ece326868aa7631fcc9d7c74705f94eb6014801b0751466e04e919b026d4eae2ea84168ce3478c6cf431d80de0c74339867100e20c6a9d4c793274f1edc9d2c4e90a69445600b800722294e8e0fb817a8aef174c2bb53a188d640d29cfc073273e0f5c1ec8e58a73f01cc0368d5507a6354a9cec4e30d7d478e1eb83d91ef13e6e014801b075523fe039806d1b920f5c7d9431d863a))) (q (q (ReplayFast.packedGroup 6 0x361c79b4d1380e60afc68983290c1a357a689c0731a263e746c3cd592371361640f807300e23cfc04d82bf05723e7c1948f56813701bc0398e8d00e23cfc076803d0036009c6be90d51e1e092c14182a10536388c04d8f569afb074408880ed007a018c36086c30d8e1ba43de86e30e261fdc09b820508fe14bc28093bc8e570e5c00c848f01da031c039807100de006c0ce81a5033e361479f8e8d1c463ab40e880a7050635f4843829d1e1e3d5c86a822705721caa6bec06f00e63a340388f3f1ede35f413487209b0b123c0d2819d00e6031c037801b1b0a02a46f64d85833a123c0d28073018e01c400d8d85015238126c2c48f033a00641ec81a500e60f447138e1f189e38946ac91b90fde38426bec07305660afc15c8f6506523d2a6bac4ab096620e441d884908d6195425187a3248935ce055883e9ae3123c095806f00da05ea1cbc39703a201bc03981d51d22123c036812b278615040be439787a20364063839708cd358637688049abf0b0415c8f58872f006424783970e221b1403980711abe335472e8f409abf03b4036812b00de43546a38e5d02f9351e039801b004e094465e492d803645ba1cbc52f003203b410280d5033a0094039848f072e37c40cd84ef034a24b471285411cc124b60398c4f0d150e5e0ce8e26803301cc036848f1b3e00646df892d1ae6351c1cb8dbd0a8e01b40398c2f22f90e5e297806d00e601bc6af81d10222052c3768711018e006c07a83969a8f01b4039806f1abe123c6cf8019125a35cc0e8811102961bb438883d126fe36f407a80ab040a06740d28d611a8d02ae29880aa9ac301b4039806f1abe0744088814b0de21d0c063801b014e0a0c6b88d611b1d35c6036807300de357c0e8811102961bac84280711b0a0ae494d4d61818e006c053828300e201cc0368d851aaa0a746be8d9704ca0acc07982e6985b06946164d55818e006c14f80a69863023411586ac985b039c04e492d80e601b40bb8dbe803301b403980191b7d127e014801b09ea0e9a00cc0190956127a414c1a52341127e036807307a200a400d83a7119e36ca24cc04301ce466a1cbc205033a06940548d4680330f4406c80c708ce01b40398d9f1b7e19cc03680731b7a123c6cf806f1abe36fc0bb8d731ac214c42128499093e03d408880711b0a30c461689351aaa012433487f1045a20a4031892d072e11543c780189ac301cc0368dbf091e04ac1e880d901aa370418e80ab0a4a12dc49a847309e2195424a83931aab19a43bc83dc891f0f4406c80c7091e119c72c93b500e601b46aa8d9f1b3a0f4c6d14d55a76a39646aa4d5780e601b46b88d7507a635ca6aace451aad354e1e98d869a9f35241e98d44894336541e98d98891f39649da84a100e601b42478d611a9e35cc0b48d549a9f01b46a78d5302d235c26a7c06d1cce15340b88d4e9ccf0f4c0368d5702d235d26b0c48f1cb24ed4250807300da367c6ce8d6f07a615346d1448f9cb24ed4250807300da123c6138d9f1b3a0f4c72e8da2891f128424784fb03ee4ed472c8d611cc2399a6b0c54702e2355a6aec06f00da35741e98d60919f0f444674e679cb21284733868a9aaf01b49cf8d569ccf01b40b88c169cc31a2430885529cb701bc0368c191aba0f4c72e8d609cb3396c25080731cce396473085471d1e340c3454e8f8a8e01cc0b88c690d15398606c8e59018e450a72cce5907b2396c25080731f0a05c47304e679cb20f6472d8e671c8a01cc3088e609ccf39641ec93b500e618447b94e638516027a72cce5b276a12840398f7902e2396272dc3d109424ed41ea83d71cb605c41eb83d5276a123c039807100de3dcc7408f27278e185c7ad4e5ba35a396c72fd37f1cbb151c8be4e518f1e1152724c1b3015139160b884a09c770f4435b93c29c6b1d3c1814d598052006c42ec48b074d128671a83d10052009400d84a109ee13d41d3814510b924f632a866889434f0c250485d80e601b46ac8e6307aa3972250c48f09f601cc0138ee71cce39240b4885d094238ec7d78edf0a62391242ec4fb1c9205a4038806f004e24f41eb8f451d2647ec24e8f1504ce2172724c1690aa938d624784fb1d3238d47738e671c9212842a78169127939267738e4900e638ec27d806f004e3ebc7b88e8f084a09a415991fb1e22153c0b48edf0a6220a48334e4980e201bc1eb8f451d264f1c7ba4e35891e13ec0378f612786392472f8e349c93123c9e5849d1d323db47b093c31c924ee49e28e509c9313ec0388e5f1c914f2e2478f61278613ec0398e5f1cc54f26077826905661ef40a786c1000a01e27b0cf6d00e63a64247807100de3e1c7438f2f1ec24f1e24e93c584d221727b6c06d1b4a3db49e1c3d126fd3db62478f6d277313ec72f4e6780e63db473183d71ccd3db60368d589dcf01cc7738f8707ae3e4274cc3d100e646e47328e990c2e3c8c1eb83d51f4d3c8e6938d4d87b2346a49ec06f00da35dc6e28d630a6224c624e890c894301cc0368dbe891f0f446a684a1126224f479183d707aa3db42478fad0a7a3e9a7b6c931127a3db47915303845642427b6c3d107aa453c8be8f6ca29f39946904f6d87aa0f5c1e8802900360ea47d34f239a9a1284498893d1eda01cc1e88f871f5e0f647918fa0a1af0ae483e4f6d926201bc0398e8f094224f47b685451dbe) (ReplayFast.packedGroup 6 0xf5c226803d0222018c1d9851120da1b9e8dc8ef08a23018c36086e910090ece04483b2876b0f441ea8073275a391a1d9c227076a43541d992a0876b089c133808901ca435436086e920c24b4c0a583b5017a096a24fc48f0032026c0df839507aa05dc1e880730052006c24f885d1c8d127e0df83d11ab206fc04d867309c20f4424f84f9096d127e0df809b00320f541eb867300e23ce40e880ed091e031c031801b0152388404481a5107e212423b87fb0f7614cc217849d2792356c7b4860d1f550e561eb83d502ee0f4406c80d5005200941ca84ef093e13dc29d819b082a3b5c7d48eab1f4a127425d90c8872b12ac1e883d507ae11341ca91b90a211b4e42d882d0262214a288c02900360eac7b4444d9cca347a1cac4ab07ae0f541e8839500e209a47cd8f38872b12ac0bb938501de00f403c86c120c21ba408880711d060f5c1ea8f391dae3c2415987f7044e0ee412d41bf80320f4403881bf07aa0f5c8a78395089a3d147d3849f23723dd4077826905664e148e18f14889b123c095806f00da05f49da83950a8a06fc00c83d500e23cec7d68617278e3daa1cac01901360e54226849d064a245a226c019072a11341e881bf07aa453c24783d70222026c095807100de01b418e817d03ee14dc3df876127863d147d386d3116614448dc8f7520da1b0437491df06c11b4e0388f4506d63dd4134886c8a230354063802900364e54111444d926a24c418e439587a203640638467003206fc1eb83d51f4e123c09583d101b203541ca849d1f6a14949348f9a872b123c0df801907ae00f4088812b00de01b4486847702fa1fec0fb87bb0a6e14e409b84e909d6466437541bf891e04ac037806d02fa006424783d100da06fc6e283d3084636dc395844d093e1b4c1ca81dd0a2236c21cac11100da018c0a486b30dd6022400186e3072a352a369c06d186e03dc8dc8d9a8a23026c184938f07a201b400c81bf1b8a0f4c6db848f0256036406a81df11fe3e6c934852c889b026c00c81bf00da3714247811108460c8436986e701aa031c11185110e5607dc61b80711b12018c35981df03ae113418e8d6d115e24d40da91b9112e21846cd826525751cae038806d1b120acc1608d9b0c1a372a373c06d01aa031c19082230a2201c46c48063057e077435986d3889e2372288c0890116352c0d98d6c837f006424783d101b2031c233811101aa031c0368025003614bc2a28dc903be10bc24e81370de6084c3d9883b0a2212e40cd8d6d034602a46a5409b80da026c1e886d31b4600641e993ad1b39026e04d80ed01de039400c83d707aa0f443738f5f1eb638340df8ec28dcf185c00c83d707a201cc7738f731a12361a04dc01907ae01c404d86e71e5a43549c28efc8dcf123c01e809b00f2185c9c286e6845f08bc233409ba76a026a369cd7107a2036406390ed00da123c095806f030104de0ef9176813700641ea80711e4e0f5c7bd86c90e861b043bd906101ae01cc03680270c16185c7c58f5b086215fc15b826905ce41f42f4828325923d3200cc3d101b2031c0398019013604dc36993b523c643b47c246d3891e01bc09b806d0256060209bd3b5026d0e5e36186e3072b031c014801b01520e9c0ce8838837f3994063801b037e45f209bc09b003201cc1ca8177026d0e56308807307a205dc6948fcf26fd04de7d083d91f5d026e00c848f00e601c404d8ecb1d760e547638137072e0a846e18eb0872f031c00d873e826f01cc01e8df701ca0e5c09b86d1013904de1cb807300de39bc088803d07a21b9409b847f1f36185c76a83d91db90e5e0398df701ca01bc737811100e23aec06b80c71be21b4c76981dd057e477c39086f104ce1d5c758833b06b60bdc141829b072e3b02369c0d7018e01cc1b383291d82432c1cbc07100e63aec11582b901ca1b4c1384395891e01cc037809b1cde04440388ebb003241b415986c10e4e1ba48ef8ed3072a0e5c6fb8df106524a747604397891e006404d8073072a06740388ebb20da1b243a182b304d203bc063801b223a029a1cac07300de39bc08880711d7641b436086c30dc6422c077803d07a2018c09b847f1f363b541ca809d186237dc76090c51d62209c969409b891e006401e83d100e601c403783970e56026c68980bd03a239dc7468e7d07b241b41348e890d821b0c83086e31f3611fc09b801304b1344e00c848f07a201cc038806f1a263cfc7468f6f20da09a41598faf104235f2689c019091e03b401e83d100e601c403783d90156081438886c50dca357c8368e771a263cda6afc07300de3d9c73e8d139f36044441cc47f026d026e04d80ab00320f6441c872b091e03b41e880631a2607441028d610e2102ae29780aa9a2701cc03780290036320c74493952371026e41c872b072e0064247807300de018c74681111abe026c1ad90b0813701cc6898ead1ae60f4406b80c705ee176403880731e7e349c306868b1f6206ec1608e230112026a6b9c0731f5d344e0378073255a3a3241cc72b072e123c095807300de01b4031817d1a2620e47468ead255a357e6b086f89073006424780ed00c635cc29784ab096635d441c883b109207542358655040a19a438887f10dda1e7440284a69a27207c00c848f01da0f440318d8507b2357c6898d730a5e35d40ea842522e9357e039807119aa)) (q (ReplayFast.packedGroup 6 0x78c1114e078cf2173c7034e11890a383e31882fe9c0f157492d4e058c8e04c49394e038cee37f6328866a9bef429c23b4df1995214c469e45b58cf216d26f6c6770cf22bc26e5c0f126e9372621693629b8f017c8ee4dc381ce467a6e0c1d920b90ece07383b29b7b1a1497d4dbb81e24dea6dac08926c936ce07682049b63077c8fa4daf884e422235ac0f10d6924c608389308a23175c2884dab808a398a618c0691861076e0ed93609b33173c99d4d9781fe4a8a6cac21324fd364616492c69b1f010c8f84d8d88de498a6c4c4e32491361e07591b09b0b0aec1384d8381ea4112175c0f305d535fe2148fc2901f0af4407480d80d62032403c03b100d35762798d5c904b13c4412482780be209a3dfc4210f7d1b9e0f786e6891f03f42474c2d808630b26bec5cf256d35d62749284900b019c4024801820620023f2c0e50fc912862c484a09ae701349a9466f83de19ba6b8cd571ac61cfa6b6d08f082e11cc1c084949ad709144974d69a11e105c1c6924a9ac70084011828101be105a6b0c6890d3e1a9431e832909b5357e2bf86aa9abb065426e4d5b832a0cc26acc6891a89355e06580cd050200d420b496592ca222a6aac44705a203826a9c44323fd353e09f84949a97091414b4d4982560c0a6a2c4a90a9d344e10c9336904b0654412496591ca17642e68089011a21e42ea824511da0a5c92c922092bf1f142b8494d86924d9a4a5c2410ba64a1a49ac031003e0942498c36b0445243690f866891ff414c03d48cf81fe02b2172c28505c91aae88a86aa915f111c0fa869d0a51225e115935490c3016c0a2485d89ca13b44c2485b89ea124a429c3310536401241fcab1167204c44be483987362792414c0f922c1209e14d90c0904b11cc26d47f98aca00da1dac65107691efe1bd840a8e5716349b84725846e4042373c43f09aa14a2371c6e30dce257c12189648dcf08fc12089708dc7252c4ab824512991b3e27b83ae8a2309ec15344a18c7618dc31f8239093f0b1c131448f853a029e02c80a6889b194c2ad93430cd1026e2bf93768033113404d8019091e01bc038849f1cf24e14739822707ae3a4c30b8e7f056609a483684a10d81127e037806d1ac5113604d849f00324f0c9da844c893f026c00c83d1093e14441ea8e5d00de399464046b784d20acc83246b18d8201e2288c09b00320f449d68e5a894341849cb825a893f0f4400c809b0d6e11360378d5d07aa0f5c74543b789ca11b424143b59f821a421d9c04310510e5e3678e6284db1af423b409ba76a026a117c205037f394438a40ab8a82474204dc22f037e026c247801907a20364063826d0156119c0bb8827072e04442a084ab119e0744038806d1b0636546dc82b301e61274217814e872f0f440368c1d1cbd0e56326864b096d02ae00c822f072a01b413684a1056606fc04d81771aae03cc0e8848f0222018c0558db506f201241da83b707660e5c1018c310d5a06740d28d91044e353c6aa8d7e876f01b4046808b104a36446b5832906e10ed61ca82b301e601b41ae8daf26be01b46da804906f207441ca811100c60e5c8458c310d5a36441138d7f185a43146a743978dd60e5c36c40ab803208bc1ca806d04da128415981bf013605dc6ab80f303a2123c08880c700360f4c05583b706ba36ac1da8205033a06940548d4e876f0acc07981d100da018c103871107661bb4046808b23be36346b483291b550ed60e8811100da018c1d9808d011636341948d6887671c4438686ed0f7a0e5e1db814a84db0064036822f091e026c0df86170c1a0e5c218839502ee355c0e88111003609b46da80f5076602340448d8d259635121d9c2c100c61aca136c01900da08bc04d81bf0c2e18341cb83950ce605dc6ab82d907a60ecc1368858876701b400d808d011236449658d4884db123c00c822f00c609b447843979b8e0f4c6dd426d858215fc218811106f201246b087dd0bda428c3fc872504da089c3588ff5026e477c408439580e201b46a98d82845f0e5c1ca801907aa06fc04d817707a201c41d9822f1d710ece1ca8617072a06fc71d83b2845f03640638029003608ba1d9c39700320f5424781bf013605dc0888ec50ce641b413482b30d821ba43bd886d026e477c4088ed91da221cc34e8edb086243f21cbc39500320f5424781bf07a203640638063072e144423380ed022200a400d852f0a8212ac1d983a703a204441da86ed0e2208140d286171c1d0ece29781d101da031c00d93ad07660ed609b8e14872f0744076839500320f5424781bf02220f44038937f0a8212ac1cb83b5026e4eb479e43b58a5e03b4063801b07671bb438890dd04090e5e0df85410a5e07442478111003201c47418e031e7a069482c8136872b00641eb83d5091e00f40df809b02ee0f442268395093e0ed407683b30dc60e5c03c91b9270a3b921cbc3d707aa01c41cb8f388dc703b41e883d507ae11340318511270a1b8c1cb91b91ed11b8e86a86e6872f0f4401e8111072d14460e880ed022241b413482b30d821b1437490610fee0ee41db920487674e1408883b301da0f5c06c80d500e2381c6fe826721aa1b043749061026e1fdc8ef8e2f0772387429593790d3a38c21d9c67301da0f441ea83d7089a00f408881a50766144403c86c30dc63d3a288d1b91dc90ece07683d107aa) (q (ReplayFast.packedGroup 6 0x2e542e98a668b6b1744531455989961c94137901108123a245db90590c8e2e848bb8e071c5e16d44d685590abe176c27981951d5a3022837c19525d141665db84cb1d1235c41378409216241bc82c907d135541be2798195039204ac7085059881209bc3238fcf9c0e2622756c5a10c7a136a5dbc4cb1d12381458484cb1c0a3a2413784091f9e2edc5d04e899aae3a2420b803505020b1416886190b4e119c747c4ef22f13a2606f82f71cfd2ede0ce826f08123a2474784ef176d3a3e137840922f2191c7038b969d1314bc13784090c8e381c8444e05881209bc0ce9059026241ba5dbd0fd176d132e26584e11f8638147448e8f0d160d4c31c84db06523ab4778cef1130213ac5b24ef189d213b44c34e059f86132c2709179081238148d691a116d62db457e89810d0213ac5b28b6f06562d9c19a855d1de2428a8d0c4e122f21a0427484ed130e26344c8898f12ea19441958989066a15743348ef18fe61ff43e887610b620d7c2ed82d90c320a9c154846522d538167e184cb081209bc27091791c0a2dac5b68b6f16ce3bc47a04e0589c245e4276898d1322263c3288989121a3d02265c4cb1c0a45e426783309c0b429c702519f83fe4402702ce0516d6381455b8b6d0c9219e45b78b670b9e37f27d2c7c90f961d3c3cc91a1060138168538e049d5b025c2778ead082e00a4070910b08ca0aa490085529c0b3f0c7028fa5131944f621a854e9f4b2b0c0988e1117413e2e0988e109c0b3f0c70286792336467c4c74e058cf2132c32380971f1613bc1988187032e46e40988e1122ee1a0c702870b013206a41548fa503ee44f2708d2ff1c2146e633c8647158a2b1c6fe91b18b9e2afa89ec553086a442a7c5cf8b157a2e3c098913d17213e2e2658f8b235b0bc473f82a70552105c02b803504a10d8e385876103fe0cc41958187066a485c1b1809905b20aa28d0c631090d466633c919ea1fb173c5c44f8b89963f0c7c58ba1131a2c1c87e8ac29f17132c7e18f8b131e2c248bb86790c8e07fc562868302621d843858e1f035e061c04c832f05520cd48d051778b9e2e5a7c5c67909963f0c7c59115a336467a7c5cf8b154604c48cc4f8b9f1643f688a82d922ee43f27c5c647158e3e2c55f51a185b20d8a8cfc6471bed466e2e78988a33319e458285cf248545de11e82a6a2df2afc56091618bba3dd28a7c3610bb60cd435251438fa61fd481e513d8ca2384288ac13125fe397287ec13125fe3dca876c4ef0d1539760ff8e5c9cff10d473f50dd88f6066426d50cba2f2133c78744cb89964326178834106420db2858c4091f9d401621a8416899709bc7e18409200a132c7e790b11c4241f45b54b23889a2c8a858cfcf20ba2d9a265c64b0cba45e434f84cb2699429e1a8906d8cc61a8a707ce0f090d40161378409200a2d9c7108b6aa01b19243355005a0b23f0c204906d22f213bc267826f200a38844c68b071c422ddc5c6900d174540161379005163e2f7c6068bff1356403623581ff0a0640349d35005960a09bc84489a5200a26644d78503102a19649289024a11304c45c48b75173207fc28193a91ae941b682c826f1f861024836907d9c4226340988ba120df4bfc33487f30e8e383c806506da0b209bc7e1840920bb41740988988a0bb41745cb506797be399c4d5505da5fe19a43f98b7508d6403282cc40904de3f3a822c50325513f3e7e78ac2a0230e1c21e8416a01b1e4c2428131131a40163e88f4113113f3e7108abe9f8713cc731c1951cc53f060cd83309f6b173c3ec4fb1869e0caa7d6c32b1f5707b40cd4fa58036009c97d4f9f8cf215742e78f9d9fda15c27cdc17706353e2e2e78e029eeb19e42ae85cf268d3dce76086689ee318bc2db4f6f8cb2142c35f4f6d827644c27b5c62320493da629a900d0cd13d9e04b849109260e0489e4f658a062f2a7b0cbe325b22fca7acc7d30f8a4ce27abc6430c8a2baa7a7c01911913d36321864911353d2e32a866a9e8b19545f14f418b9e482a79fc63105f9082610480e09e7b19842d04f3ba4263aea79cc3372175206632b85dd0b723ce43ea833510313ce62dc87d70f5a3b6c9044f3786323c560f581250335384633487f30e8e1e4c7084e65866a39943344f11a76211da787c34106593c266088bf90cee3b52778c65112193b9e19a90289dcb1f643f487f320363b7672686689db7061c1964ed983fe06ba76bc13106053b567e58eba9da719cc6b74ed1869e0c62763c64b0cbe1902762c4ff0a062e9a761c6491c0e2c82760ce3f0fe53aee23693309d7311b4998865124253ac624184a307a614ca756ce8323913aae19a88109d3317741da4e9389fe2042747c3551d113a3607b90f29cbb39741b24e6788d6399a745c02304a13a263518e838c6a1a2a73fc4410c3139f680684769cf305a418d45b98abe17742dc4e778d2a4a0c9d24e73826235d2737c39b2015399e0988e609ccb42a48144e6389b618e43454e618caa491a72fc74f05fd3976907875e9cb73f0434a4e5995e21a545694e518faa206640c86929c8f1a0c717874f0c5e0bfa722c6430c8e2b2a71dc1e301c12ede33c86491c0e1fa47178bb7134a406c317813105fd38c6033906e9c5f19e492d4e2786420c52443c019110d389690f84769c4719447e44e218c8a381a70fc1ff0351387632e86a29c2b) (ReplayFast.packedGroup 6 0x1f4c32384cb08121a2c270908f083603740198ebb09ee3f041378fce9d77192c34584e10812168c4d98d610c8e46649098ebb22c22e2a909c5cf0cf2191c7e55199a2c22e026b0cb7f17122e4c27f8819102a41f24d9cd61170d04d613887d3099646644d98134a4171f143af49b38812423c21a89b30d0213945c289f316fe194412192b89367482c5c291770cf2191c40489b31d11482e865919b0dcb084c99b4135899604d4286c4e5157504d68cc87d3099610245628abb08da428c3f987930f4e121424184bd2412044c024850d03121be43728134a333132c8cc920589ca2e1a8cccba523e246626b0d1f10cf2191c6b08809136709bc3d689b2a3e3173c5cc51b18ba2202240cc7a70fa2482440c85b8a0fb177432b8690a0df11b48b74bd58a162f52833c26f25153cee1208fc897db0a04945427184e2132c204908f0836037c01a82811e76419c8378e790b6a19e43238beca0df39e42da90cb1709419e73c8abb0b6a19e43238ed515793cee84780df083600d41408e790b6a19e43238409170e2fb64019021136726cc9044271899609c479d8beca0bb0cd41954f3b881239e479d8b8f22ee19e43238ed517093cee73c8f3b1f7743f48654f3b8ca23cec5bf85cf21952fb613884cb08122fb45624e7989ca13a45be4bed957a194479d8aba84e3132c1388ac68fb713942748bec84e31024847841f174a2e445cc82830b9e13a433c86471c421fa47ba901b0fea0af481e85ed0fb6421413882291f751f4e265841b0fa60e3c1c68e791d5b3b1c5d04e798812132c3e984ed033a423c561841b006603747e0826f0cce41f4833481984de26ca3e9c4cb083600cc84780dd0fa613b40ce84091f8209bc7108e791d12168c6b08b7f10322e4a744ce21172d39e6204819d211e106c01980dd1f8209bc33384ed1c42067482e4d619c422e624d9c18706611f4e55f85cf0cf213b44d944cba14e1f4c5b584cb0bb247c43e98d61130135a66f0849d1bd1358673c8d6109961f4c5b38d690bb22db4744920f15f93a262ae89ef048a173417091b10f9615c273ccd610fa6132c2e68d6916ce2dbc3288e05848a4ae26b4c5d914b535863e98ab69aaf1a246ad8d69088235824afd3ab0bb2025c352832b088217fc6ab80e08fa7429c26585d923e21f4c4c685d90b9a13b43238b95158604c47448a668fa738144af84cb0bb247c473c84090fa63ab44c48245132219444c4855d0b9a3f223e9c9890b9a262c83787d30f8a252c4a84ead8b46263a73cc95f1c0a132c2e68e791d5a091409884ed0cf2191c7234ead89da19e432384090fda1f542d88f8b1d5939e62ec813109da191c73c4e05a40a132c2ec91f112be482c9d586890d0a17345358961026213b433c864721ba102470388090fd209bc38487f50662061c0d48d6303ee38148518551096629a2902d2050995482e204920b2409483e94583410cbe0c8c88a49c584862712905c6470bb2299453589610bba13b47ba52058bb2298a4afc4cb0bb247c455f840912d613b44af4d638cca025c787928b09ae358c96e9295006d47d62818690a3e31a245db8d5a9ddf184c77751dd832e0d5426d863d0d4547460fb9230a387156c3298fc89ee31d1c3e88f7105fd46c63b0873b0e9e0d948d88298a3730cd481c51b1834a0c0a758c7bb0f461e6432c8eb0a35b140c35f4eb188d6140c75851a18cca0c6a73bc5031ced45be323926c890319a43f987c30e8e35f42408302a22b1c9418b5089a02e4872711c65d0d3d3026322866a8997429c2654559826213b470844cb9812132c2ac908916de2adc52d8b6b09c2388c8bc8b6c9c472d9c122855d0d02388a844cd5b09da25ac6ad84ed13222634270908922f2263a844c4ed131219442768961048a15743408fc8981330248448b6aa197192470150899812132c8448ab716de192420485b50cf21fb43ea85b116d2168c5b65089a1122dba858c2451f3d42262da86791f87190c6fe4c098ab2356c6048fc3131941be4c885b113153f0e2ac8d5b18123f0c323867923361fb43ea8409131e26442d885a313153f0e6ad8679222930262658c091f862b0a82cc38d26b13f0e098864714ce26b45ca8e899746091433b8e479c6a1a0a604cc0909963e2c74481310c8e19e42da87ed0faa1a0c3a784091cf216c47238ead972e168c5c94e798cf216d4341874f1cf13a2632386790b6a1fb43ea840914d629a42d885a314c939e65cc8e47848a0c0a702ca6103fe29222dac5cf0b6916c62af85dd0b61257e8d8867912bd302633c91b1157e26ce204895f8c8e2b1c8b787e90f8a16946cc8aa88ab3132c204826f0ab226cc4af4bb79ae21c94702495f8d022dac52d8ab716ce15747a0824512be1f4a4d9c55909c245e42768bb71366398c4c64bb79cc6263a4d9c40904de132c6b8855909c213a42768bb71e821f4c6b884e109d213b44d98725181238160ca81c709b6072431e81571cf130263fa901b09da25841228fba976f26248378b88936725ac8378abc8ab315645b5826f081238845b3455984de10242ac8bb71f86381460490cb136530267e18c089c0b3f0c5db898d04de102470284f3233619e471086471bfa26ba702c68b0c72136c0ca8c099c4226225dbc559099609bc70290b1176e432c5d04bb784de102433c81310c8e381c2da8e46935b))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc278882509b6061c5c6828d164625da146c4f108e6136c0c3828d160d2c8e4c6828d89d60a345d14a4d963e29342e98b229c3f13ac70f48838ba61132146c65103fe432c33487f30ffa1c0c3b0921706ca0a34441812e8b6316c47448fce9ec311bc25e4ee589fe3d92744c1350b6229962d384af14c9353e1928316921b091412189c08b6304d42d8890d083313d420c9238921b16c420d8381071a04d46a7890c93472e142718b8e921b16c4847841b00660374486840913463f041378e888acb19942b286409d8703f430c4bd9848a090c4e149a78a1613fc5ec49a393462fac27389a69347138c27589a2921b16c484781351d8624342d8841b07020e3409a8ee51a9e15742e7841b0066423c06e8643081225bc7dd4ee5921a2afa6a7c4f91a9d2fb6392832a95b30cc419682cf050125be5f6896f09ce2b625f6c4e309d625b2486c5b117da2432717c6431dc92e7e5c884e3170d243685385b1211e04d476185b108360e041c7838d211e037409a8409173e38bc27c84950256173c33c864d1c9a24342ec8f610c9e1902486c90d09c62e1c52f8651152309147b9490d972219444868f73048a4a545484e2f8aba173c01986431f7646641378fc0973f16c45cf81351c5e106c1c0838d09f212540958679081248c472690fd1ee219a43f987470f4e0bfc8f88b7f0c624cc27b8c65117313d8627c849502563dc47b9826f047a3d8415552319712487e2718b7e9c5f106c1c0838d0066423c06e86430cf204d42048fc104de46648cd8e2f0c423ce28ccc4e1233219447b8514f8ca243728a1c245137d437632a8bd29ab318c46ac495389c6254a7b8c681092a04ac3348f710fe53d8624a81b706612e7e32185b1026a10240ce8b9f0b9e1574847841b01ba3d840198fbb9f8209bc7174f398c8619aa726c6430fd2406c24a812b1c9a40325cfc5b1026a423c20d84411e7217647618b9f23921a9473f864f066a0b6435e8b049d8713d49234b9f833a03740198fc104de3d842ec84091cfe0b645cf86511f7639745824b9f973e3b0a7b0c4e109ce13ac9238b7c9e7306746b1c41b006a423c06f8281006603747e04b9f980607fc7b045b18b6204d479c8409173e2e5c8338e209ab3406c3e28301248a15d25cfc64d09e21a2c41292211ab212ac53245b19e7204d423984f109b6065c326868b0b622afc2ae895f0bb217345638a390ca219a43f987c30ae209044e44a6589e211cc2489269070201741d445b1826a11cc27884db032e1934345895f2756176486e8d630b9a4d045cf921f0b622e4c8a78a649ab3117c6ac45b18b9a10248a185b0a43f2e7c9a08b9914d6453e1228fc892bf0d1c4af4f75963613ac4bc4b9f8ca2194c5cf4f39826a11cc27884db104a3ce47ba924924413dd609a88251e72263c79c8b09026a11cc27884db249248c479c8ac508122e3c2e786490cf2487c0ff87d91eea1d748a75231972e3ce69188135104a492c9288f38a4b708fc50f525188e613c426d924924a2484c2ae86811e222582928d2130aba1a042758a611e2309147e486251e213ce609a847309e2136c412924922c104be0ff86510cd21fcc3fd87fd0e061eec3b08e1f242e14d429c9029025e109428480eb1e71492e91885b50c8619e46fb5249a48e105c01a8029004612ac7b35247886a48e2922c39302561252921c34d065548c62ec8135244f13c49d95221931e13ac5c7521fa2ee19e432487d90eba20243dd81ff0a6a2e942818be11eea1a3c1b0521d895a124a909cb8909d626228cccb9109d626428b0cabd09d625aa800c4f108e6017c02d84949fdb13fc3d488171b122da681d84cb830e494209ac13516d6132c5b48fcf88360e341c78ec69ac335845b14fa98b9e2d9a7d1c321062d2da65b484cb17db423c20d80df086a110401a8bed1e1b17649134b69a14e2da275cce7f17af0b6435ec6bd0cd12da609a8afd026a2db45eb8f0d09963ae409a8b689b73090c65a4b6988321024847841b071a2dbc328890d16d236e4270855303ee19a43fe876106ca0b6473f86852529243632885cf121a16c2786c13516cd3c262e78fc726713ae6265813517ae3ae45b34ed588de2eb275ccb631ac236e63248f9f048627ba6b0c4e316c92f5e09a8ab69717174c3ec4135a14e04d24dbc39b136e4ce24f5c39b1b3226de98c87c89367091412189b6903306ec15547d389ca2dfa138cfed267104d626581350bb2423c20d80df006a0a0421a868904e2154c06e803304263f02138c135099617342048271174619dc73c8647171a3b545c14271899604d420d908f04e2168c2ec80df006a0a042e684090fa6358473c89b3103219e473c86471daa2e2a4d9c64723311f4e73c8409136509c626581351cf217642e6840904e22e8c7848eb9171904d64f58fcf0c9604d43e9868b09ee26324f5c4cb026a3f3c800908f0836033421a803500460e0412885a7010a2e8c5c18ac3172a41744f5850b09fe2f5a4f5cf0d1f523e8c6dc824307ae27aa82ec39b16653f3e3e981351f9e132c20c86e513193c2633b905d0c8e2a245f78bf90ba637f2336d05d0c8e2fec5788a9f182219ec2e982450cd93ae63238eb91e113f3e265813508122e8c5c18fcf1719417627284e917d13f3e75c8ba09d770e6c24148198bba195c40c881520ba1a4a09ac1350c96) (ReplayFast.packedGroup 6 0x11cc41292390d364b6a50ec5cd0d1515d63e28574852b387c5fc8a8b16322a7427c8a1d05c20a543e29308851b173c146466d97c24e5470f8bf11ada2b3433685cf1bed2b365da864314ea2f1c8588acc97e32f84321939516de13a45f88a9f051a4eac5784bf197c24e545b784e9032a0cc413784f30c8619e42e787e91c0e1e5420484df1aba11a427d92fa97c3304470f9395258e303c6008bbf0c8e302c54c85d109d21f6440a93b317e24e9c5f053b3832a0cb419a869517c14a863928e889823387c5c78e1f153a19149ca92c7276a30445508a8b274e29fa608ce1f153a19149ca92c7276613a440190210d061d3c3ec8815276a4ee46088aef17f213fc93f818725414ee63228e1f276613a48588ac4a76b065456c8021065a0cd470f9395276613cc5d2915b02564a045bc504d8e661d7254ec5d30b9e2a722d9d04d0b654ece70f8b6ca76319142e993aaa75b061c13786a7a362200c3d687cf097e1a9c2d94df789d219146fb53ab848a3f3a9d4c40d273f1d8c3664f599eb24dea353c4fb0bb61a9a9cad29b271f06546a753778e6e09bc1494e1f9c3e2e2470f937717192fb619a90a097772fb418b47db8fb62eea850c65908de142c8509024a6ef4ddc70f92ef0ebe0cd45c8938f157a35849cf8a6116e6091432c850b204a20543e193951af94e7e9bb8e1f16f94e3e5c885cf0c8a2df47b78b72a41f38749ac8524a1e3025c87849c5848a271270fd20f1c3d450e1219142976b13a42718bb4938b27145235385864e084270fd377270a487c9778b991dca16d45ba8abf0cb2192470f86bea70b4bbc9bb9385271d4e5e12282e105254e162da84e30c8a35b49cb84ff274e29743228d6d0b6a1f6440a938520fa42c49cf53a789c6200c81087d9102a1a5426590b6a73f168c560539789c619146b687ed0f8e200c810864b158e2dec5d18a6b048a42dc6be81870726197c4af92dca71f4bbc9bb8b01271e2e1a9cac39312bd4e3e5b88a5f0ebe0cd44f9869505c24e6a311c4ff09c60cac1988335030e1afc31187e0a70b2ddc70f8694a6ff0e4c2ba4297848a0a5a8a2c4ff2289454e12291529ca339449bdc55d0b654dde97784f3032a48e431e8ad906620084392915b176e38bc29580cd064a1cfc18d8157038d4b6e96d8ad8a6eb04d426e4bb789e606545db84dca47313cc0ca924f09be38bc91c51ad97822eac32c91ac84e319e413853658e761f2a9b1ca47250228f29b0c4e909c62b221dbc39b076d4d7e33d867917dd4bd63f6855d25e94d6681184471c394d5621f8524a5fb13e40ca92fc93cf08fc4f3535387362aa22dac5b513594b7656c833100624b729a6c38b079d4b7601a847d25b93e7e3228f9ea68f448489181c6a36319e48d852158caa48529a0c6431c054cee21f908ea663408425f524da49a402a98cc67b0cf22e0a986d15b25ff01640e452fb890a358c95452ef86a21d7a974c50b16e54b662748ab6a593033429552c78cee19e460852b7887e105a951ce0315c54a8654e832d066a409431282fd047e28ba73cc4fb0d45358673c8d60a2b707148ad81c8874f008401a83a6a53b4a2c39286631d114a6e6a7818f06a2429c9b385fd0a4935b633c8d6c9f9f3f3c3a782fd0c56189433552859706174452f527f88da4bba45cc0191171454e8a982fca4e713a42728beaa4db0b841af526389c62eca928c093005a2b62925d08f249310fc2208e22a48f19ec33c8adea47310fc295522d8c8637da8f8c4e315750cbe0498095065d44561a886631ee20cac0af9114a3332a2c85b8a7ea0f3024c04881c8a0df0d1c1b750278cf619e45fc4fcf8ffa48b27ddc2c505013e8e16886a09ee30d443318bed063d3d961c0841692bf13e44af4f0d8cf6200c81084f909fa42dc9548187204d3ae603390789d5b13e409f84ad092d1a4e9cd86929d130d047d14e65847e0bf2726c50b1b5938be0fa832c9c3f0cd43af4d718a060ed2548c18709851d7e32f8a90852b1cd43af835f06ca0cd40fb832b039609bc04c829492bf12bc4af4d6d8cee19ec5fd430189e635c40e442978c921fa43f6901b0e6e0c0414b80992619358e09581f70389353e1a8832c9a930d441954b238cf641ba548c32b0e4a353a532c4e909c62ec24bbc65520191d96717861f0c564c5a2d8d0a308373f243f9862f275d10663128764825f04d409784190b622b0c097841b071e0e342d88ead025e423c220843512ee3c342ec85b1171a29948e486a50c9e0cd475c8b0694cb16c40978b830b622e8c20490a30fea3fb24bbc12f0b6225dc20d838d071e3ab24bbc5b1025e04d44bb8d62949b19ec79c4977935a106c1c0838d09f212540958b8d12ee393433d861f15122a445f7497789c62e0a4afc13f092d04be09a84f1025e11cc92484da825f04d4532812e851b2a7c2e98c0c825f04d42d8812f15862e345d08825051a2632475cd4924d10a36278847309b6065c326868b12be13ac32684f10d1617343248e03174504be2d88ac3026a20942d884f10c9a04bc1d78ba1171a26344d6933d09e211cc26d818712ee04ac6b68495088247241c986a50c9e3994526412f8b6204d41468ba109e211cc26d8825131a2e341418b0709d6061c5d188eb025d0a362d8828d174125de27589771c3e2c1a4bbc6490e0a1c2c80d86830c560bfa146c1350b62)) (q (ReplayFast.packedGroup 6 0x2a2e0c78e2e950f4cc44014a858cb225dc3484a8389ca0c0246bcbfb09ca2f1a2d9c5b311ae4bbc540cb8509ca2db253ec94b26ca4cba53cc355031e0cb24dfd20d137d280e1cd8b34937f059c2ab48d78b6a235c32e8a690b66197481386610c8a2e743f687c7129627ea46bd2ef14d2235c97786bf0cf616d43228ba10aba353c6a483512759235e2d98b850b66235c2d9864b25ba063c14a84f722f249443fc851b137e4cfc8be83531383082c2ab49bf89660a524d6c39b16551fe627b923f0d3d1afe2368ed48c470d4c7d1832a8b670a5427b85171aba355c73143018a161afa14ac29517120a5418085b309c613a45f78b19177916ce14a830117be387c14a83011816195457485b316324d7c4d6900c8b67387c14a830118164e546068651177a2f7c23585030b662a1c5f745b386020a545de8bdf08d64e546068e1f18160654279832d066a39dc6b18e60860316cc14a83011632487a180c295060213a45b345b3a72a1fe414a8301163226fc2e88a9b14f62a148a286510c450c069ca87f90cf20a5418085b30ba229c454d8a7b150a11ac3289145150d16ce4e0900d21963d12180c295272a0654279832d066a0c042e88a71153629ec9408d631ced0c060ca832d066a4e5491c8469066213cc14a87f90c8619e440491ad0f32121409581c5060207dc2d98d5c9383190c6fe8aec937f1fe414a867916ea202e3218f4a8ff30a5470f8b968cd7194489d89ba86eb405c1ba4575884e0af40614295852a15d45c64419883215c22bac80b0aea194453e85cf0aba44ec14a89f48aeb202c53e82950b9e15742ba8a790caa44ec4e04575852a2e4453e85cf0aea19aa2b1c5630ff1202e14a8e1f171d1f6e2e788150f864c2235fc46f10123dbc3d683351db612fa335ca7d052a19ac54982450ba62f849ca89bf180919ae35f855d0b9e2f8453e82950fb6194489d8a030b9e19e4322866b09ca2a0a3edc6bf17c24e5453e82950fb51afe39d86be8fb72a5c3ed93b08d7f0a5453e8be1272a173c35f8a8110152a0e5d78a83151309142404a818b9e1574328913b121a280c24090ca9017191454b87db27551afe9ca8be114fa0a540ca832d06620cd413784f31016194435f480b952e2c745ed82450caa202a53fc50b143929f614a8abc92ef425c252466d8c8a2a72311c46f150d0a5653f866d0c4625dc14a42978ba60a5a4bbc4e30cf64ec453e89ad12ed29fe3368623052a2a0453f4a87943a19a2540c5cf09c6432a53fc66d0c460a542e784e30cf62a0453f84e30c8a353c0c39215137a090c7e74a818b9e299253fc9771501299632293aa948711b450ec7f30fe21e9c7df8b69097d1a9e2ae85cf1e7519b631184e30cf60a54322866d1486174c40487ad09c619ec56990b71bfa061c6a78af08cdb188c27182950cda28746a786a7030e485451e4a1d8b9e191450e85cf09c619147868ad68d4f13e42ae85cf0cf619146a783511a923dc43318187177604fc1378167092611a4353466d8b9e188c14a86450cda28762718e028e6b061c90a46238c460a54532864d09f22c6450e8a7f0e6a4a2c3928e890cca2a1c5448bf5048a470a543c651257209145434a7fa53a47c45718a7f15bd299631182950c8a19b439d8abb25161c947448665151629945448a9d8ba6380a545c65115162a1e8a28e99150d2a2e2e78e0494ff173c3228e028e77065478746bf8cd21fcc3f887d11f7e3d0481d840909f61372311c2950c461cd432886bf163229fc54485cf0aba1cea53fc623048a174c39a8295137f19442d846bf852a1cd432886770c461afc4df8a8914de173c274900c937f35842e98c088d7f0a540ca832d066a1afc4df84e92196173c53e8a6d8a0620424dfc6511cb629b235fc4f3032a19442e982450d7e13a44058b0d0aba44ec4ed480ba576358c7b946bf8ba613cc0ca86510c8a1afc27d93748e6b188c14a866d16324a1439a8a8914ee157432a873ba27626fa39ac66d16324a1431182950aea35b45e98655173e40322bac24509f20d446a48f710cc604fc88a826f1776072c0b38099092e352c8a983930e6a18bc2ba4623852a1914311868d0e762c6451f85d323e24a8a39dc6230d1a0a54322873b147e4d842e992a28e771a3414a819509e60cb419a873b147a28ec73b8d6326c51cee0ca833104de0cb419a84f30ba64b6434686770c8a1f643f6880b102a1f5427d8e5926963d02311c66d16324a6c57142978c8a091414b87e88b6713ec95442978f8a406c18182fd025618bc9bf8494852b0a54271867b09722f8427c8e1f153a19142d987e91006408439d84ff0c4609bc14b818723321f8412284690c5a356214bc6450cf61f6440a832d066a3dbc8128a7f0c4a0a5a39dce1f052a16cc271867b17c22a7439d81871c3e138c33d84b9153a19144019021216e4a6c5f2473b89f219146a78331154209bc341873b1a96026498745b389c619ec54e864515de291456a91b10f5a42dc9d381871a9e2bca14ac29517c2387c54e8b1917f22f442ae8a8b0a064a2c13787251d1219945fb85dd0b6641f2545ce1f17c22c6494e8bfc852b387c5f08acd032a2b845458245027e0a52566cbb517c2387c54e8645065a2b3419a8bd10a0619644d186be976b387c5da819525362ff25dacbe11c3e353c5668bfc96330654566c32d0c9a) (q (ReplayFast.packedGroup 6 0x13ec4178503103d035e00d84fb11ba035c275882d105f18f439a482d91ba006c28184fb103f198c43f884e8e6b493c41d40d78c9e237433487fd0ec20d943fd87bb0a7203dc0318361056a0784212863d09f61fcc38180d7003243ca06bd219103d006e46e8e2701b2035446986630a56229c00d86630c9e19a43fd87bb17f6213c3f8879d10fe24a42379215094a418c60886ea8037193c33486630e6a14dc3fd87bb17f619943f88fbf0c76035c063801b004e20441da8339066e176c418885f10fe2114416907d108e398444a882e90ff18f4927485f81ae031c00d80271242217c83e892310fe398444ac2e1047e0bdc1258ef4906319a43fd87bb0fe21e743f987a709c611bc90a8fb90a66129404584211d711cd632786690ff61eec5fd863d114220c44088335249e0cb439a88948a6f1ff43b087fb0f76080429b8f8f81ee0d92238c11108e2129204dc431044e026a7b9c4f9246d3dc62df84169edf0ebc14a4f5789f204fc90e481fa49e207a08ec11d02221212713c07100de0d047134f45826204ac47d84ad24d10cf63aa833c9d6315fc1da48c988d613a4039807100da3d1c7d98939102a206c3c987bb1d62120c29988c91e830e4c22584069273193c348857f0cca250a485c8dd1272140c27f890a9e7f006479dc8bd0a06232a788c4ad1e5d3c364a48503122d3bbe2748f6890ff0364014892310fe09ec9594edb80e601c47948ed5893a3cc2762c07100de18ec18d4e999b0215fc6cf4e898b9e1f0c3e892871cc7396411e826f054d39862eb922e9cb716745464bc58baa2f12180c4f3060139662e7937a9ca3173c99c4dab81d236aa6c7c0e71b1d1c9627987249c8b13c493b4e1f8c923d5a703c65f064a4c72702c2c320a91ace03386b29c07074c8f54dfd88423e3a6fbc0672781026e2bf907f013537260e88b0c9b770f64020807a8fef36ec1eb8ff50fee005400291e09b2b1a9c14a4b8b8c8a2e2a6b1c533250640926acc65d0d3e0b5c70e4d578212424a608c6f72559216e255885a981f17f491e4c0b8a364722604c36d180b0b2c9614bfb83fe13ac29a4bf98126025c26f4bf789d249325fac0f90e7d2fc68f88abc95ef2bdc2ee8af897d71bdc3614be1843247925edc46d090d2f4e59384e9165928ee27c8475147600da5e8c03703220cb25e3c13922612e7e2fa8b9f0c3114362868ab6978b17bc2e24bc3812602541984bbb96da13a45c74bb796c218625dacf4926463baa544ca8917212c7604b8b1c976714a43738e2e975f13a429c4bad89d22bf2392c1930e492ea629584dc96c3037c5b04b9f858a0b2c2e24b6981b6415a5b0c0cd05ed2c8e30685c4963b0e0401b4b19870239fc20a4b0d8222052a578c5af04e52bbe1c6841495d3269c5e8850317d51d263a482fc95c719247224adf862e2b660b3831e95af0b4c131460585ae1812412c4f308f6064c41292b709bd2096279882509b6105c0c98fee947728ec09e8191025205840e24ad3807a01ea566c5af1b9126fe4df8d7b27163b8a550c4ab0aad2a0e02c9120937f2a0c4df4a9d8872119a546c2d504c52a2e03493c893833b144e04a8989d22dba541c26b04ca360249cc939125213f448c4a3b89f211d401b813d092527065d4850b175d26fe78f938b1b25235e27b91788413083c104482589e61362392c47b09b51a9e27b868a8c13006c014806d00e60eb420345b188da13945434481848a16c2180c19509bd08ee240823b052a18241808213052a13dc2a88557151611742964609852a11cc0ca8ad9006a13dc412927909bd120611d8301052a13dc326868b06a2120431e923689030cac928829509ee188c35186a10502146c304802713810c0614a84ab04750a3622e8465256908ee11d89bf06022dac392828d090219ae2728b82890316d48658ac2851b0a3446b8a82860326fc11d85cf0cd61c94180848109ca28e48658a6a8903173c5468a3f0ca2432c8a18480860308ec4df866b0b9e19e432286a709ca4ec4563830115711a9e11d89bf0cd61c942e786790c8a28ec32886a71bfa2a244e64a3b8b9e191457182451f9e4374240466b8aba173c4df823b153a29d43358a3a953b15742e7823b1e222ada54bc4fb266d26fe53c829524a213dc7b8866306a2393c85386231776084c4df4a9386a2227a541c64515e24eac54f4a818962426a3afd0af08a916ce1a0909c847716cc2da823b0ebe1c945c292c70c8a2e945418b788e4b0a5427b819515b200848ad832d06620b3c3928035004e49445db82130a2a4d1c2ab841702b605c426f89b78c7a0c6a3afd2c70c8a2eb45e4875f15020c045d9475f978a2f245d686591202494414a84f7032a0cb456c8331066a00841378725059e456c72885dd17862edc10993470aae056c0b891a084770a5411d82190ebe063c0ca84f71b2a12cc84c475f852a086427b917924a20cb456c91b7068a009c066832706e908ee2da823b032a35b43af8b8316d62e8c5bb864515051d7e11d81950b6a2a4c3af8b6109ca2c8c1cd85a716511f6e3a78f3e8ebf08ec0ca8d6d0c8a26dc541850b0cb21d7c19a902514b62adc12287da936f11bc11d819516de48142d389b7166d2a4e5b88d6d052a13dc8bc85b516c611ac12685a7074a26b48b7850d14be2c044f9914305c23bba11dc29515b20cc411d8fbd1d8d) (ReplayFast.packedGroup 6 0x9c62e782709af311946bc49058c9a4462426c12b0d0e192c3269079109a24126d6c64b16f136661d28c2a88c31a1c2308d79843a155a6b2c77d08152fe6343863901a62fe42924c09868e4d6470e9023181241ba6afc0a30559323632691cc982309047bb438d871a134420e4419848a1062602c27706612fd61218418978b111c6024aeb888e10fc8f64ad983de38ba550c4f709e62df2542c47303323db2240c6510ba612024e9c4ff1b5925de23586590d2a140c4bb49c38956125a4a1c4ef09ee066a49cc689055124a60268bf492473f1c6cc492180ba1242480d00b08d6407245ac561178922ce48088b31169246614580e91ffd245e27c8494921717bc8f649078d0e0712480c1a5116923ee31e831691bb10c46af48cb886e0f32464c64709da1f6245ec8bd191a069462048bd8346067c62148b59bea067c6f748b383463a5a455ca2913a609144e1489b847e0904575487f807e21fa44ac03f00f52246131830d0471223621f936a870b0e141d4487f84d601e21f0c3e1078d21ce1be8429078121b601d807a90bf12ac1908184909f10d47b2484989ea2a82423c5d711ad211621e8387079d20ee0088017212120c61c092b6905f1764153482d89de145c26d441b8a2a44f426c44198836188420c441b883619a23a0c0ef0e8201f2415c42108a5208e31f84db09be0e3c95b481f887e105240dce7f0be6170a40bc41309b115762ae87c70faa398c2b847eb80be2c723dcc64525e91ed613e827505291e8e0f18093021241c23bac72d0f011b6e03286da8e8b16548b8473581ee0b9c229878f0e891a4601e8113033e03b40c58beb00f515f6186934c8a6f025416680e0894b10a41be83be8947044c0e7818a8937100408284838a822a721dec0ff086a02a40118414877717c42e24339895e3f6a18ec7930ee90c26279917882670cd473c406381de01f200dc8dd0266018c469801b114224f43f88fbf0d2a140c1da82c3110e208c3fd87bb0f3a1fcc3c98655095a2234274846b1aea3bbc29984a5094611c40e880f50a71006e00d813300c6234c19c88dd127a1ff43b080190caa01c4037817102ee0c244658873064212b445a890709d23e2c4279399063e242c49483350a6e3bbc1af81fb05be20c2184c93d0fe23efc03884830d2908b60768805007a23fa08ec5611cc1018e031822d122d018e099801b00e201bc03181710635018e09980d901aa14ac00d88dd06120064031831d096a3cea031c17700e601c4037806d00c63d344a48f0d1056226c7a784ad120213a41dd83bd06420744459820111663d3c256890108d613a432c882b10da126c34a8d63102a205c40e87930f421d841af82df023a128c29cc4230d65126e0388483866a2b621dec46b0cb201cc038806f00da12945428d651cf63a443cf84310afe03b43c98f2120150eee6bc8e3d1d7a3b84738803d025a15f2184c13311ba01bc036817b03ee08b478683bb061224021ddc94900e201bc27485350f6a3efc34a8335062908b609988dd063a12d479f41338266036406a852b11ba01cc038806f077a19dc1dd86430ca2428c3f88fbf0906140c34a8fb31e8e3a5473582bf09363ac408881dd029208b48c2448387760ef446e813301b2035429588910d22242c93488fb09d2006445e90a30ff61eec3f9879300e601bc036817d03ee14e4708844b1e8a101c1c9848308d21cd2348c01900e601c40378fb31e8e3a5473583b510223ac421883c3022207747fb43bb91ba0ef4348850307751a4600c88bd0b4e245a2bec49b0cb2140c33b84e90a6a1edc3da87931f7e08b4805869506f246048ef43bd803204cc037806d119605f40fb87a30032232c48c88dd00e601b432a893d0fe61fec3c987bb077a242c934882d120d0ef629a8eef09c6241c93489288267006c09983bd0d2215f23d1c5a712911a4648c88dd00e201bc09f884f0d22252449e87fd0ec20c8418f8ee711691a4600c85a7119515f6099891901b20354295881f1f2d0ef6099891902562374037806d120e35d43cc87930ff61edc1de818303ee207c9d243bd923224f41928948867301c4037831a826704cc00d833907770c74478433980e201bc755831e8267237428188d28037198c00d40d78c7a065490d924e803720ec713801b01ae20bc18e882b11ba193c0318949108a04cc4238901096e13a423583d109461e8c3d0881b0f72409434885350a660cdc19c8427040243ca184c4ad1e9d04ce713801b105e20ec422831d1e9e12b441d882f063a006c71380d701b2035429581330cca250c1de807100de39ec4228949113620ac46e806d12020c2419a833706720c540bb81711d7a392c100812d0d650c2673b92811e6a07dc095830902f504ce41d882f063a006c4a4889b1e9a2374423890108d613a433b882b0c9e018c3328943077615fc2be8691150a205440d87930fd61eec6ba811d05f214d4099931a908f389c00d882f063a20ec7a784ad108b036406a852b063a252446e80d70c7a01cc03888c91f663d1c480893910361eec5fd8f73109120ee00d882f063a245a417c65f003623743318f0c903f01cc0378f87093a3a1a06bc8dd11660c7432e88b50a0622aa00dce2701ae006c46e88ab0a06198c45a40d781ae207c00d482d89d2402c7a08538903f198c48540d791ba006c06b81ff11ba)))) (q (q (ReplayFast.packedGroup 6 0x2ad44158cbe956b0a84660829d017a17643c78d83198a10fc55a86371646423a55ac4b909aa323c0e7864d00f61a443608c5d0dea01540a2819d0316330c08c815b18e91dae14182f105da185c4f68041017a1a1c326876b18a631141ec829b1b7a01ec365878f1b06315c55a84471056314420a84b909aa31040e381cf0d22218461e4ab5a1be31623b5c0bd0c960a0c3b583d107b20f542d4860d198234ec6938579053633a445a82bd02a740440a98d2e8ed7010455a876b19812ad6020864d00f6201c361819d034a422c43091db18d927b60208c97194e42ac1ec8c430ed7476c84986d082a70dec56641398c9a008489a412185e61764885910d01224bca05ec935017a054c0b88cc30ed6054c05e813902d2007c179812101da03940548c428243054c05e8171024604843b58c951fce321c872889482a702f43b5801f05e6054c07680e5193e458c6254153817a04843b58935196a2ad4012802b2216346420f80750066007c325864d030642746849115075634040a983d913d934660b58d0c956b037405e812118fa048c649876b004a00ac0a88d91193e03b455a8d0121ca054a55ac64d2281054e6dd86171a11054631a8318817b185c05e863902a204a432581e303de4264343864d0aa612dc1768031017a18e40a8812903da18d418f85a504c502f60a989350ed64264012802b22164274858841f0066007c05e8cc118ba00f4889841f0c9619341d58cbb07b227b46dd40bd8c7204a4087876b21320094015910b213a42c4019801f0c9a42e488a83ab017927b6365878f21b612da05ec41f0c960b6430685a91d6202f4360889521aa36ec1eb8cd30b2a346a05ec64b0b5215e420f86350dd21d8c3bd8d19223202f421e84430b2a335c8e48cdd19a61efc1ec8b290a162cda05ec579029202f40ef81dd0bda20444f683d71a9927b63258b5d13da090c55a51198af2349466f8f210b2a34b268cd0610dd2099c8ef937921ae34641948cec9d6315e46458c811d6236ec2ca86c118ee41841339378a22b1dac01f841f22270f4486ed2ab00f542e63b5803f021e426417680250056442c84e90b10066007c0188c8521721b0437490dd07da349c09b8d39087e16946978263011e0df49698cd8a1bb107c032864b0c9a0eac68f860d0b5234ec2bc8f211a4e10f422185951a5e34e466c81df05824b3a85cc76b0066007c325864d112a43541e88cd9075616a42ca8d1f07aa349a858c0f101da329c0bb8d08a13b192c326845b08ba12da84cc76b00ea24d40878cc3007e054c0c08c87100205247fa86c71fce01ec07886171a6d3f9e3b58033003e19341e883ab0c2e34841ec8d36900302f405981dd1f12345c1828cda8ed7007c012802b00620bcc176876b010a185c30688010b4a10141318fe72216107c686810f02e6058c69b8d29190e34fc66d8ca90afe0b0407a81d111d21aca7f3c6350c720544686816d063e07b40944f9b888a0f3a3b5c76b0c2e30d23b5c64d228242647f382f105e60bb41418c2b02a600c431a860d1876109c3b585a504c642723b5c1531832043c32585a90af23e6c617837907821dac3b7908b1fea476c8318137182a306c61c81b31c2a150c61b4f9b82a618d47cd509d8636426e0bb8c36a1333f9c00f8153006618d4325864d07a20eac2d48c2b07a630bc7cdcc370b2a3e6a7f3c01f02a6306449a8c1f021e00cc325864d183a3f9c1e883ab0b5218340e88149185615e461d86f107a6413c617859518420b04113825e9fcf3f9c61b909782e2309a7f3cc1d01ea24d460f82f305da176484b860d1876109c7f3878708a53f9e61d8c170066009401586370c720a0c842908b1b1e305414e85c518460af411482730b5e30cc21f8fe701c213540a88128a12f305c60e80f51872360c29887890f161bb438981d5021e007c102819f212e324c6138125010a31f40bf813707de340a84bc153100a30640bc8c86a1271b1403d507f98d230f462e8c6d08460114075809f20f342bc2295071a5c64b7c155506f874a347a6dec035004636f282bc3a51899241602c8904a0ab19341d2503b8fca3132811c0f1112a36ec65d501d802a0efa806c20d0aa93ffe1068550975314a45d480e0938f271c4d989dc9fef040c7f7c0530109131e263888c9fb713dc1098a809dbb04c476e48e18952426a46dc8e109c6236a7ebc091012a46a25d4c0d3019e025c0498ba89f8f0aec3594fbd89d6467a7d9c429263d3e8e23784be9ee703949764f6d8a563d9627784de9e9b0254049835106653d1e0d082049e8b033c2954f41901a444c0ed4ec184863b048514f3f88d218b49bf89169cbf394478487cb0c4a397a79dc29d05920cc40f680e09e6b1a045fa4f0d84f6144415580fd01513bd697184a10b893bbe85c87e49dcf0f5c65e4ee1a6a62afa75ec16106313ae61eb8d289d6331ec6418c8101e23c82755c7c3275e18bc2b94e9789aa3f8274ac0f101de33da748c6351b22442418f4c7b990a185c63d4a419982185c659439f873e1b0a4e7c9cf15ca09045204a8f84d23262486c90d24b62a3a743c62f05f939fe0d286e29cf701441288233049a1a146b98fd7055139e634283f1100235cc1544e7180be44d412844198ba61062735c2190aa1398e13d928a9c970b041598cfc9c7b0acc12d4e2f81e236ea713c64b131d) (ReplayFast.packedGroup 6 0x101469f4029817a00a40a9829d023e05441828307026a03b430b860d02fa3e240c4c2b9058233b20bec0ed00ca332463b817d19b2337c04681d11fea15d20bec64d18ee20148318c5f192206dc09c4135823e0544182813502a60a740148c9b19320ae47c480f11481054609a811f02a2059c0c48c7302e2316c0888ca103ba05f430b860d194e42c46568427030906260be808d023e05440b38153005200fc03282d901da062463f81d30576183463d8c8b084e4204362807b1b760f441eb8c81120a320a0c4c0ed005205f4114811f02a205c40a9828303a2062463282bb011a019430b860d18da31c421386d92102421436282731b7616bc633844918d506260e880ed005205f4114808d0c6a192c08f815102ce0c7c0388153012200fc03280bd022220143758ff50d5a1b1c1bb807b07a216a430b860d04c2165401b80590312345469d8d27086206120c4cdbb07ae346a0bec6350c96047c0a88167063e05c409a8153053a00a401f8c7918c2326c40280ed1fea1b1c03d83d10b52185c2ca8ce907ae339a0a8c153053a33ac0a9811f026a00a414e8189037a345c014822902a601d409a817d0c9a02f409c81b70506321c64a815120c506f60ac830b18b631846328c5f01da0aec7c44189826a047c0a9829d005201d4095817d061632a46758cdb01da060615c8f88826b047c0a9829d012200a405e82f302d205dc0af8135041a084c6378181066106160468fc683031a1c326863903360cac20d83051d221b4c1338cda826b047c0bb8169026a31ba0a8c6eb210a361209ac11f02be05dc0a9829d00520a0c6758c870452044440081490dd6421409a893103ce361468b4135853a04d2090ceb91a6d047e0a9811f053a048409ac1b30661048608f812102c23432090c64d017a054c08f8121053a338c048802900ea0bcc1788181026a153411181e702a104d66318c7d00ea0604114808d00ca0a0c68490b1026a088c0e681e903ce343c67f842505761ca46c2413580ca150c6878425030a1b0409a41859a1e077c088808d0dd21ef4586813705760ae415e8edb1a0633fc68884451b2104860de8138823f327c076802902a60a74671822900ca047c1338ccf0c2e18340388d091a22109c09086c1112a36ec1e883d7159a3402090c2bd011a0a0c39387bd04e607340ea85af0242343c21f8d04826b193444a8dbb07a20e94680411f993e03b40148153053a338c114803f05e60b642ec828300f21b0436186cb0e4e1bd438b878f049204d40ce8185025606dc6498d85039e42f41af875d0e8e0bfc08f8188830b00fc64f80ed00f21b2c3c78075030a27b455a8d0093db19344f64acd920a340a55ac6170c1a342468883d921bd04d631b864d23fa02a468080230c2e183468485c507b204d44158d049483185c6534153805200fc0a98a4101e201ec36086e9156a312c5668c3d18aa05dc0b38c43100a30fa566c17118a92ad652080f102a62b32520c15314811dae21987bc82a700a4325864d07a2185c30685a90af21dac6298d3b02a633642ca88619a4e201e1ea906e82a703940a9476b8c960f442d4860d00520a0c07883d907ae1dac403864b0b52193486a88610b2a0e9468d4861999e336c0b8816702ee317c63b91f31931201e1418eee8ed715e462c8c4f0b2a311c0a9c26721aa41449bc40298c961764014880702a6112c3b583d107b2183443085a88ed7054c0788029100e4bc43b582ed156a2bc46268dbb0d961e3c229841f084a108c62b8d4725852bc60148d2f100d2ad60a9828301e24bb20a9c15315692b3614192ec82a7201c14d80290c9617641e885a90c2e18342bc88b510c233a469d83d5057a054c6934ab580522906520861718a529061418f72826b4adc09a480780520a0c62280e525da193416c83d114820f6455a402985422bc4014880707a20f644828cba900f00a4578880705420a7432685d9159a0294306915f186232ea566c02900e62bc440382a1053a32c404680910ed6019405e864d05da176409c8c5d007a2b340108059197630c42228bc51cb648046628caf00f6073421282b9208d30c665886370b8a331c8088427197e0dec6204acd85e602a2014c60d005104e602a814480532bc41508cbd07ae201c14e8cb10ed60bcc1768029089232fc1be81388df71bec22941398c9a0e9409c91fd0b4a06cc0de8263191e3174657803d022601ec61886c2889301643268acc80530a8414e8cb1198e0af42ec86370b8a2bc465e83d70846112c403808d01221dac1768cbb00820de46208cbf089200a406c84168893112421f92c2988320ac2d786fb8f0e1df42064449998a1bec65c8d91025e112237dc06503c21bea578c2a105b22902403c2a105b203c4520476b85da0bc43b580ed01ca325c8558c428ed7192c2ec86170ed6201c1e8860d0b522bc41508cbb198224147734af187a219344308ab5874a32ea430c3d10c6e0a0c14d90550b8a347c6728d2507ae0af468d903b0b2a40443668cd31a3a1c9c1158af0900f1dac05e864d05062ad46208d2f19463134403819d034a21846334d2f853636f43268d1980be0eb2620c64d192e32ec6228807033a069462e8b2380ba0512566c38107592ad63b582a11976193466189ed87f20e923b5c61705da0bc4141804113da1dac1508cc107b201ec36286cb0f12)) (q (ReplayFast.packedGroup 6 0xf1403b8011002a1acc6dec2c3148237726dcc0db222d36de6e9826b1185353627a84949a8f10c4213842d1bc237946f18d3b87d23fa21e1c49d0785345630b8de48afb350c0768ddd01ba30f46358dd304d637646ed860d1bd634546f085950af934560e682c30862345424e8de903de373c9528d2f81161aca68acdf71c620234682c0111bae0f142bc92e298d7350c07680db04624dbc96a8de10af2163c6f584311e424a646ef472990fe374a307c60f1bb11ac684887bd000e1ac20c0c7291a85009e2c782371bae08c46e98035005a009c7cd8de1093a37a46f384471fca1a740fa8181229231ac0864cff856a0b0c6ec8deb021610ec8844ce98292379c0e881771ba1338e96f8c5b1ba533260839136995b10841bd840c994f0acc461c60d1bb1003e0ee8067001e42040a7871d0026097a007c00d001e230a38fc25f0e3e4d72187c1d103a60c3a650c2b1050a0b9a64dc52f040d06060858de51932038c0818d43030237540658ca11bc2326c1314ca1820e37440818d4303a20234032810b1bca038c06680c907ae1fdc24e88951bd21b0436586c50f7a1e3c63b82bd1bba37ac34e90db0a55326e01a80cd079d326621084231bc621146f0415d83be07546e68dd102ba30c46a14c9581060432649c42521c532461f58de4991707d434e85bf1eda14b263fc6171bb131f6036810301c131ee1eb8de50a82379a63cc1d3056a1ef263bc08d05764202639c42318e310842138de11bc637ac2c6884498db0acc15c8dd92222375a635c43b0d3a15042954c6587d6462a62fc25920a201fa62dc2671bb60c2c6ea4c5987064a5a62bc071187a21fc03c8dd3007208c402080370706377a623c76d0f1220aa621c60d1bd516162c28dcc98632bc46ec80f704d600fc03e86c120c230c46ea82b3044e0962618caf11bb203dc135803f00fa1b2c3c786c90e861b0482f8c310af230fc6f58447088237a46f184a5093a3734620c1611bcd30fe6ec826b01ee0adc97182e7050a375a618c41f01ee43d46f184411bd6005e00b8456985304049588d4315e209ac01f8c1a984f0d9c6ed4c1b81e201f2587c0f708ad2bc61eb87dd917a350a3bdc88d1baa03dc3bd87850fba1db43d8843100d60f5c22b80170af24b8c96a8dd705a64b5c6ee81dd159b373436ec30b1bb5005e1eb84310fce43d41e186dd1bc6141400b8de88e5f0af43974ab5858a0bdc553c27b025e0e3621f838c94830c146ed49eda0c6373a4aec3e71fdd1a6e04693028b17375c1948dce89a7017c61e81cd03aa074c0e881cf1bd237746e68dcf087215040378093024a14ac292869b09a63fac2c5493184ba41ac83080030d6122f60b98dda916709941348dd31a8622347ee8de4911b1c9c402cd431003379c394c1791bb51c9e07b82c104d21c861eb88dc8e2f000c00791ca83b31c846e64017884607643ee876d07820ddc00b83790e2e377a0ecc2b701ee108c2f485ed0b561a3439383c10eda1e2422b852f0dce373c0ec81d7061f37741878dcc8e4f0ddc95b4717856e108c44692b709aa13442d58dcf1b8e07640eb8dd31bba37341878dd50afe09949a846dd80220adc07b842300d643ca369d2e31bad1ab66ed81671bcd162e1c180368b0b058c6ed45758b161612229c3e50e55106e05181ca854349b49468e6484c3038460786dd239109261248db707ae3e9a124c3d307aa3712114c5311d7d06262e98a6a82fb22cc71b4151961e25e40988aa6817b03c48b4882a805300a405e8151183a426c0148c2702a302f40a8817302f232a20a8c0bd193e05d4686411fa0220e1c2f783ce8233108c22940bd83ee00a4141811f0492054460c80bd02f6305c18291f3100a30a460a86eb053a0a848428c230452307a05ec02902a2092460c8617186a062408f8071017a18d417982ed0bb205c418c817d0b2a41c41318119006a107c1e7417d8c6a09240148151031205c418c8c190c2e30d408f8071017a0bcc2ec8c2f08460464838826123f600a40a885d9182a185c61a80f5049230641418c1f05560114194809f18360684893411983a203d43268091053a04e40db8c23033a306c046811920c61acc37682bd0e2230ec1028fe50a6230e20a8c18902de047c139818902f2092430b81f70d0e18d417982ed0bb20a0c18c833523aa0084026805304c616540be81510556072c1948405083613ec1a88575117a389c408895d12e636e44d7457598ce0f4c83f441b8d0e192c3268553096d09ce028913284930624014816504a906266868029186e05b4637816d023e0c141858283190e062468b8805053a0a843758ceb19864214114c2291b0906f62228e5b0b3a00d41e7411f8052047c6108cdb02f2333a08fc029023e06f4124825582ce309a124c029186d06f608f816502c634320a8cc4f190647cc634411f823e00a414181510492306460a91f3037a305a124c11f02a205b40bc82830313315464391f318dd05f66298c6d23e6321208fc11f02a318d418d4135880a343208fc11f053a18340c48617005205f47ea8151026905f60be81bd82e230da0a8c04d1cf104d60c486370c6a192c2d085a9026a05f4202815082fb30646118c35182e074404680f5084e054e08886b282a301a46758d291a6e321c046880f084603d40e88254826b05b40b88406823f18340148c3b1ae6) (q (ReplayFast.packedGroup 6 0xf3e1e7807c80c709a403183cf800e096205dc3d10d5a37343968ddd0fba02cc05f81df03a2075c37f8de91ba2373c6ec88bd024e350c05d8dd504d2324405c8033002230f41e785790b2e09746f587230f1e1d6422b85ed0a5e4efa05dc2d301751f763568dcd021e0522396c6ad1b9a043c8ef46ff8d5a373403380b900661cb416382c9058a37546ee8dd703ba023437f9081029a46346f2472d8d5a373405c810f006600940158011187a038463e80e3020e350c6e881d102921acc7fa808b00061b1c6e7807b024e0f447f940bb8056009400880e10d5a37340188c3d03be07440eb8de91ba2373c8fb80bb04c516763948deb0b3a098a37fc71d22da225a37ec6fd0eae1cb437c871d0456361412c82e122b11abe0a68d148b3f378c2bc88448b3310fc6f14077829a379403b87dd1a8501de0a68de5117a01dc6e841db804a00ac00880e3029a038421d8de4817716642cf8640817302e405d8dbd1bd503061eb8804817702e41578031222d02e61578025005600c40088dd505660ae46ec8dd7017202ec88582808177375415c8dd7057e377419480b9058237ac00880bb1bd21a74645847b0a5902ee6ea82b91bae0b046f585bf1bc616ac15f8ddd0652373c1598dd9002200ac15780b918fa350c0128d911ba2030408780330976076c37c86ff0d8a1e0c207800906fa378439583d10dad02e66ea82c11bd611046f184451bc20df42238de9004a316c6f282b91bae0acc6ec82bf1bba030405d80b9021e0ca46e784bb03b61be437f8783081e1efc2d58ddf10a6374c11386af007e3f546a14c5b858237ac008843b18d9310e0f083071bb931060328425029a42044f6c6c51b7523fe01a887f0795230e0ea8c9290ff0fb46f348138d1a17b238fc2c1093a15fc38f4729884e10c42168de51bc2378c04b87fe867f1a346e881d101c603146ec82d5002201d40868ddb060a377467f835d067e1d4c2c786c50da74b54394401583ba019c0a6881310fe1b04362905f0dd2052400680150fee37ac0de8de108461f9c63b85790da521fe0a68c3d1b76377c1c1807b07a20f5c6f085950795204e0ee8067029a000c0048005007e05246e986f30dda4b7c3b985790fce37842ce8deb0fef109c16190808dbb37740ee8dcd03a6057c6e8406384d2018a36bc0ed00f507c60f882eb83be07546e68c411ba107c61eb814d086201ac15e808d01861ef43708ff50d821dcc17581f10afe375496f8dd3007e01f46718dcd093a161680e813683e3023415e843100d6053437087730f7a1b041eb81f085d701ac0a686e10ee61ef436083d70af207c687587e683c7023414290488023201400882eb1bca078c6f080dd07b207c212bcdbb1bbd06061f78fe880230bac6f2801103c631c2008cde7002206020e6c3ef1bcd00461758de5029a00440458003001a373c0f581ed1b9a377447f91de804f1b2c3c78d82802300446ea82571bd6329c12b8deb05d637940a68027002237540e686d704d2230a12bc2eb1bca05340f18de10022375403481cd01ba0b0484086c51b7607c66ef837f231107966218dd8829b03c407a814c804f15e40f18de1004e350c1f881e31bc203741e6402783ca00446ea82bf04ae377436e802683cb15e40f18de101ba07948b88dde83cb0bac6f280111baa01a40e68dbb0d821ba43de808b001a373c0a481eb1b99078e1758de50022375403481cd03c637340f881eb03e607946ee8dcf1bd2374415f808b01ea16146a183d7192516160f185848ed70f4c8d241e385d6379421180111baa07340f18dd101ea1dac24e8de903ea07bc6ee8dcf254a0afc697476b85d637940f18dd1084603d43fb880483c70bac6f284230022375445e81e303d2079c6a18dcf1bd23774078849d10250f1e21789ed1bc10bae40280111baa01a40e682eb1bba079c0f881ed03ea37446e68dcf254a37a4076808b0ed621fc6f089ed0c2e0f1c6ec8ddf056609a4020906493db10cc2158deb0e7a378a43fc2eb1bba07b46e7808b03ea37a40f88dcd002237540e6842f093a2a2c63f476b87a20fd41f58ddf1bc2010447f813685d70bac63f473d870e1caa175c87f1b9a07946e880ed03d6373c04581f31bd200446ea82690022375415f8069039a182c1758deb0ed61cf243fc0111baa21fc1348c7e90ff00446ea81cd26d21f760778c7e8dbb414c03f457d8d8201fa1e1c3e911950b9607980ef029b1f746e8414b81de21fa013c1f103da27b46e640118dba20046e680270022379a013cdd103ce37740f48de903c6373c06d802704c636e42bc8deb20c61bc43d88e04804f37440f381e3046e0cca008cd43002203b40a68deb1b7208c411b8dd31bae00fc03c86c10d921ba43a180271bba0b944614027839a07b401392a5029505366a18d47029a00fc6358dd2829b004407681cd029a01e400692e0829b019400881cd01da439c8328dcf058607b46ee40119002004203bc0f318fd00460e680db1a86004496a92e31ba636dc6eb826b18b637ac04682bd1bb237346ed83050c2e15f46f28dd1193203c40f192a50d6500466a18065039a15e42c785951bd6378421880111b9a07c40f581f303ca37746e78de91ba20b0c347808b01da1b7a008c58f1bd616546f084311a8600446f481f503d215f46e840119bc212746f58579039a053437987730786) (ReplayFast.packedGroup 6 0xf220e6c57900220b1c9a28613039a41c45b041cda5c64a2a0c9c23904c5061615b908082bb108c1e99166818337846ea80c11ba605744468dea81830acc035814d083e03344468deb0882111c6f18de9011e0304175909f0f7a413c3608de7079e475c6a1415d85660b642208de3088e37a4060808f029a107c4008d43007e30c436d81d51ba104a616c8deb088e37a4035814d083e08c411b8dd31bae0ac40ae81e2802b376c0948dd9058e0aec046830f01da01c4008830b002a37346f281931c6206149528093227e1ffc6b4419382160b1c008841f0e5244240318dea82530aec137808d061e03b40388065001e0b64094826b1ba647a4118841f039a095c03d81931bbe017c0ec4257883e01c400780390082377c0eccb1d0e8a378c2148de0839b1b043a891ee83270f441ea83c71bc237a42ca919c825337645208ddd0252024c1994129861e0b9400791ef0ea61d5c362907718ae0c4c6e641279bb600561858305061a373400a8ddc821f09a417286c500fd02ee6e681dd03b102e61bf845280ef165447f82628057075496740259ba2350c01580250c1d00ae031801100560b2c8924063801e00b400e802f012e378c2148de10b1a0fac9b9402580e20092015cdd11a863764015841f002203843f78dd5067e483420f80110a5500ae16a80258fde3752007c03300c6378403b8dcf001e107c21784291bd207346f1400f824e37540078de900c637840088de7004a053417281291bca376406f854105960b142928deb1bae15fc44b938d0d5d00960318de10d5a37346f381271baa003c6f480771b9e043c012802b017207440ee8dd11bba22f42a185391a86127c6f58de30afe0df405d91231bca1f9c3b78ff519d2376a05dc5430196037c8a48fe10696064c70a40b98d5a373405c810f017637ac12b86b2817702ec3568dcd0172043c35980631bc2049c6ea857f0bb6003c6f480771b9e00cc012802b0022023404788e91bae378c21f84d5083a038481b85c11e7902ee0938dd5001e37a403b8dcf00c63784019801101be02ec046808f1bae378c16884d5083a37ac29685c10afe3cf447440bb8d5a02ec6e64127801e37a409382cd1bae0b546f5808d01720b1c6ec82e50d5a373403382d31bba077437087830d5e1ef438680df002216746e8835d03ba326c29246af80ee373c0318de1097213546bf8de28b3b049c1668dd7011a02e41638dd905ca1ab46e6806705a637740ee86e10f060b546f580df001e37a403b8dcf00c637846f38543093e3f846f184b91afd049e03b8dcf024e00c461e82630b124a4a29cc4470d3a452224fc43f1d2d076e21f81cd89aa1052094c02500560044071814d01c210e46f2400f801e37540e682d30d5a37340ef80631bc2127403b8dcf0172043c094814f011a02d2094c031025107360078dd5006207341728dd9058e04a6094857904c507366ee81cd00c6378408786ad1b9a077c24e80b9029e095c6f583190cc61a3c48d41cd80c6378408786ad1b9a04dc37987730dda003c6ea81df093a019c05c81cd029e31dc68241cd80ee373c0938c3d05ca376416388910af204a2007c0631bc2076c6f5857f0d5a373424e80771b9e02e40e6808d0162375c00783291bb9073624f8dd90d5e07320edc49f1bb21ab46e681df00c6378424e80b9021e0b2c0ed814f04af01dc6e7803304ad127e3568dcd03be018c6f0849d0172043c172849f1a8622f46e8814f011a14e46eb418d8afe22cc0c6453980ee373c0318de10d5a373408783291bba04dc8a591ee893f0b943568dcd03be018c6f0849d00ee373c05c803304d206342bf8deb039a095e046808f1bae378c22085bf033210720e6c6ad1b9a02e40ef80631bc21274087814e831b481c41d83c48157182c6f24077815601dc6ec40ab815637ac3568dcd03ae022c0318de10172043c012802b00220b2c0ed818d01c2042c29c8de4831b02ac6f586ad1b9a075c04580631bc2019c05c841f0882111c21d86e11bc637a46f2877306fa127406083be80ef063417280771baa07340318de10d5a3734012802b0022107c21180e11bca04149588d430fde37420c6c2e5015637ac03b8dd50d5a37340eb80631bc202e408780330022037c16b82d11bba375c37e81cd031a10bc21484b91bd2378c20e86030a5902ae0558dd905ca095a055c49f01be018c6f080771baa1ab46e681d7021e00441628dd704561c7c40782571bd2379c38d814d0dee3794055818c893f018c6f080771baa15fc3568dcd021e0094015801104ae038c0a680e11bca10e421a8de91e82378a12bc06304ae3782094c0631bc21ab46e6810f004a00ac00880e3029a03846f28439086a37a46d88de280ef00c403b812905ca127c6ec4129830e04a40e6459788721504292412980c637843568dcd004a00ac008841f086210bc2118deb1bd2379416a8d57224a038408281291a8611ec19f903680ef01dc2c780631bc237ac12bc431039b1ab46e6808b03ae02ee08780b90d6502d61948dd680c7018c2218de90d5a373420f81df086e37940a6810f017210f46f1808f0d65018e0198ff901763fd436381cd1a86018c6ea80b51bb20fac6f282e51b761d146ef40b58062004437f82c70b39018e0e68d4301763fd436386f1209e0f4405c806304ae376405a86fe84af0fac1f282571bc9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5405dc579119502ae017814d0012375415988011a8609a417280650d6101de6ee8437002207840e98de91ba246742a2889f0a55005600b801480c7005c01cc0631bc100be01780391bc900be0178de9029a00246ea82b305ca20046a182690d5a02ec6ee80171bc201cc21384211bd6378c04b8fe48073005c6f080391bd610b46f1806387d63fa201cc02f1bd205340048dd505660b944008d4304d21ab405d8ddd002e378403980631fc900be0a680091baa0acc17288011a8609a435680bb1bba005c6f0807300221094219842b1bca37ac6f182d720e5005e00b80bf0d5a00ba00bc0091baa005c6f280391002350c0a6826905660974391875900ee0b943058deb0d560f546ef8de71f12374c2698dd102c237340ef8de90872204c8a440778012375400b8de50072053415988011a8609a41728930807315fc01c402f802e379401780398c1637aa017c02f0af220046a1814d001237546e680171bca0acc13482e500222374218818d00321a6c24e8de71bae37a42a084390a564a9c44f402f829a00246ea82b31002350c13482e500ca00bc6f5857f086223a4358402f8156005e1d8814d0012375415988011a8609a417280110e4e03041eb84231bd6005c6eb809505a203840378dcd007220840174039801e004461e81d703be07446e78de91ba2181c34581b50992066a017c065005d005e0048dd50456005a017c7bd0af9005e4008d4307ae05340048dd5056609a41728c5e802b0fac6f040099002350c00482cd1bae0b4c6ee80151ba2376c0bb8de6801301c40a682e51002350c0328011187a00246f290731bc6023c0178de1002e10a41be826b0c16374c6ed8deb25aa0c14185830d056e15e42c48ddd1b9a19040ee90810eda0f0440683d107aa37a46f38ddf18f619cc9dd402f801237940388011086e0384017859522c9005e0048de500e2004420480171bd210e429b80e11bae182c6f585af0c1618442e3886a802f00246f2814d0c16379c6f58239056e10a404782e51002350c03290810eda005c4068acc802f0adc17288011a86019490186c10af21b4a004c14d1002350c0088c3d00ee378421181290af2163c2c985891bd60adc00b800904d6374c6ed877b060a0c2c2f685e91bba37342d5868f0c8207746f486b51bc610fc26890f080130b944008d4303b200e4004803f0fce374c3b882310e8644741274017884620046a183d705ca1b04365905f0f1e005a094c0771bc2053416c88011a86004496a8dd3007e09ac0ec86c90e8630fc1318129268905366ec81e3029a37541638076829b31fc6f28dd903c601cc008829b029a109c2108deb1bc60b2c04b80e0829b37640e682571bae0ae463f8de5029a20046a1806505760234840871d112d0aee14d82571bae08ac6ed8dd903c601cc0e68011017e1b74164836701c2183417b80971bd60a0c6f185af0e5d0a6e12b8dd7057220046a18ddb18fe37940a68dd903c60734032841f088610f42228de91bc637ac14d8c4303be373214dc5af011a4c2a12bc8011a86095c6ed82671ba631fc6f2814d1bb2078c03980650022443411b8827088610f4222836b06ce377c6f48de31bd637446ee83d9011e0b040e98c9284af31fc6f2814d1bb2078c03981cd0022376c14d910d04ae107c221843d088a374c6f48de31bd6089c04793790582413c17790908537376c63f8de5029a37640f18073039a20046a180650022375c04682b921ae1c7482782bb0536038420f8443213e37a4177cc4326b6373214dcdd7012e21a414d8de28577375c046814d1002350c03282cb059237ac6ee86dd0fed0a6e2c3858d0b9637ac2d7886a84af31fc6f28dd903c601cc4008d4300224434413843d1bbe378c0f8c0410179078e30b8de1039a20046a18de5029a0f5c21181e31bc61da487a41e383c6004404b91091baa37946f088011a8618346f582c105de099c6e981f105e224b480b41f18c1a37ac6f28613187a1a2c4008d4305820bbc1338dd3046e375c0f88de9084605340e684c71e42377a11bc2c52725078e6f081cd1002350c61e82370d12095c15d860d0c2e37ac6f281e31baa128483885930536378c21f8de903e2375c55a8640853720046a183d7029a311c87a41e38506107c4008d4305820bbc1338dd30536375c0f8822b03c50bbe4008d43029a1c8215dc2f104af07343068deb1002350c30b8de516c2095c0938dd484af20046a183d7083e0b046ed836b06ce37446ee81d30d6a378c21f8de91b061a3c87c878c846f184c61e868a83c71cbc6f485af0b3107661eb8c1a817b0f6405e41cd9a2a07643068deb039a37542bf8de10af2078c93a8de3085a023c03982c11002350c0328011029a08dc162910d05ee110c14d8de91ba6099c01f8de720ca08e60ea81df1ba205846e64237829a18346f581cd1baa15fc6f0857903c649d46f188011a86375c11b90431bbd08de216823683c707346ea860d1bd60b041f583e51bca377c0f1801100e644346eb8579108a3794213814d1002350c6f1823786f616bc20689ed0efd07660e68dd50af2183430b82ef1bd63794160857f1bc221fc0ec41e3888610f46f48de3011e078a0ecc14d00221ca41ad88011a8601940ec92750886378c6f4808f184e377434781e1067a030a0f1c3e51bbe20046a182eb1881076603980e1005e) (ReplayFast.packedGroup 6 0x5160198023028902f605e82d3136d1fbe02f915e8fbb402459147b981ca46423bdc0e7013d1dc605a8b328ed7173c5d14769932215645b7475995ca25c40ff8aa48b7b16f426c475795d22ff23a9c6511e1104ee09d8141006d17d60e785f4894313c4250400d821200322d8c1e10b611a460e786908ea313a475d47458cb247d2397c21f10bd1cb62ea881a8d6f00c435b472989da48d2393c4eb242d1c8e21493b68d370fa434d472188461daa38fc0e510d91c76178882e8e37033c5fc446189621182251c19f09450eee2ea83ba8e2f13c492046ff8baa242a37ec0ff23f91bc63238f4a8c67191c31946df887e2eca36ec6491f9d1b4e20f8dfc8d6f007c41246b58ba6352a358c5d5173d1abe2e78f588d5b139493f46ab8a42477234dc437071519c659f8b510a062d2a327c24d04a208cc49c461181f647f2307c6430c922b82303c0fb1c9102fe26a80be8beb039c7a345cb80b20e041d445b1858643322cfc1ed254d167616885bf244509260f0868f0dbd02d612480b51f4116663388f848b2711dc3f987c30fea190c3b29245049d162e18782ac8b13140c6b1457d89e63dba29cc5d9191914de852893c89a713dc8d39252898f13dc73544a19c8a213c920449f866a41b2006c43b0019114e326927c883b0d5c9b343cf8ab6160205ac0b51f5d094e80082528793099448c43c78c8a191c59c438b8a9a433a1c2c4271d190db618c831b05a6064a16bc2d726650d2e121833d8c921fb434187c70e9e0cf219fc5d3048a1f0c3a3833d9d0e15c2189c81d20490c3e12682510bb2431a186d155232d0bbe1fd83a485cb07d434e82e5038e111c0ca852c85d7074410242e589e613dc45742d786de0db45e286a085770aec4fb42cd81320a1c5da42cb87163fe215dc83913dd0ae607d80ac84230c84108429b8be2253212fc4350829097621590ac84b7071c02a81c48393016c02b81c884b3023c7d9425780ca1ada127c7e90c4e15ba11cd12f0c0a0caa091c123033508ae1c583ca83cb2ba4603411f8486047c18141e38bb246da0e6c52303ea227a0c6c5d704f60aaa0c2c5cf170505762e787b882ab192435d414d82aa3b4208ec5ef023904a62fa91a2824f189c7e4410fa29e043c32783510d41047e9888572821f453c32a86530bee2f32063c3ed0b2a49d2060c097087e4b0205fc1ef26a902f631e8318816b09241ec8dbe815717541c285c280ef302c6bc80e080c70a448a882fc807311bc53f402f83ea14aa012c5d704f6172200bd27324c62ee200ac67b0c8e16c2008c63b062d003e21281e10f79003616b92c4801303cc0c2400781ea46fa002c005000e375415982c103c9001e0028009018a20046a180111482377415a8cff1bb2049c6f24005801200140038c732561001e0028801001e002408680071bc6003401c40078d5a3734400842d0856001a007c005001a378400480cd0196004408587291bca10846f5811f1bc500363568dcd001220042118431085e379495880079bd600946f44005801a00145208dd4800b001400686ad1b9a005c00381d71b9e003c3609061209602d2007c0090d5a37340e88dd12562077c6f480e31002350c6dd807f1bbe2bc46f08d531bcd001e0078dd9000a1ab46e6800901c603344008d4300ca1ef4840906515161b0438e800700fe096c1e883b90af20f346f0400f800a003400b86ad1b9a00240838dd103a2042c6f280e3019a20046a180650f7a41943608041001e01fa002c00d0d5a373400480e31002350c03282691bb2042c0838de51ba2074400b87bd0d82005400286b2802f0234045858a802b002407180cd1002350c6dd807b001f377c1eb8de723fe3782006cddd001a003c6ea40138a86127a007c00f0116373c0478de3011a375c00480cd187a4b8c2c486650c82135c577400f8d5a37340ee800901c6032c4008d4300ca1ef484086c10eda0054009800f1bb2377c031826b1ba64dbc96a8de10af2057200ac00901c620046a180651bca4ac40858dd11c063762007c6ad1b9a07744008d4300ca002407187bd0d82033406380c5001e30f422580131bb204346ed830d002a374c61487451bc100561188c58802720040938d42801b1ab46e68ddd03ba002407180cd1002350c03293691f1209a46e98dd90216379400687bd21021acc360871d000a004c6dd807b04be377c1eb857922e23782006c009021637943568dcd01c620046a1808d001a375c0a488271fea377c3638dba8013005c6f0802f0012110c1758de8801300546f280171bc205340048dd5056620046a1826900ee1b04830825904ba001c2bc884522e2378c05e8dde80ef00546f280171bc220046a1814d0012375413482e500c601fc6ef83d122f500be00a8de5005e005c6f0814d0012375415988011a8609a417280771bbe01041ec86db0e2e023c2cf4077805e005c6f0814d0012375415988011a8609a4172806506fe01dc840808f1bc602ac2bc871701770f447f440ab802e37840478de3087a45c203bc0171bc201dc7fc8077002e378421e8de3011e0f2c2bc80aa80ef20046a1814d001237541e8810e80c701041ec8c1a802b182c00a80171bc202ec0318de31bd6005c6f08437002201cc00a80bf00ee4a9c6eb85af00123754017814d056620046a18269269e435a05fc0631bc6023c05580171bc2)) (q (ReplayFast.packedGroup 6 0x290223dc01908f504ee00c813a928b0064604400d803200322cfc0190b3d134e00c84d285af006416b430d80320c32060c0190181250600c93488ac700642b148f18032406203bc01900ed04a600c812891c3006483947eb80321faa130c01904c1234e00c8f3a918f00645d447a380321e8a1bac01906e9230600c8c0e917300645e8420980320822459c0191475229e00c8b1c851b006414648a180324a9a443c0191b2121fe00c910a90d30064900420b8032082a42bc0191fc9038600c80e088b3006422c4037803200da23ac01908e90cbe2f8827b065d214e5498b54902f17c4730827b0c7646d419880bf0d3d124606b8b2f16522f4c1108b35101615f4314841b84f6352206bce07166a035c59783c70442125420d87d90fd21fcc80d897b1dba2aa2197c32f0d3d106e2be86290be2124413d8e61065e18ec34f40d7965e2cd400c92eb01ae214c27b821304422aa43fc863514f2188c60580e11c2204ac20d86290de2205a3fcc4f70d9e40b411d46ab8ba6215a06bc01909ee145c06b86ab0ff1217e28b90a690b31a5c7304857848a2372429c4e5165520b62d18629149e1fa43e28b3112960aec9c3481794a2299455540ad919e3b0c05646a59fd21682314c5d3149d15f62e78b32892b13b44bd448590162d0a1a3c4090dfd0cbe8da832f07750bfe04c81c28443088433b8b36844319e4110834705fe1254325862915f22cec1a88e1d09f6145c5ab857d12fe12145614629892a19744e744858cfe18a40988484892b429c1a3851709f619e424a8b5f05fe2cec56186a5026204ac42b897f03ee4e62330cb3d14062d7224ac347092a132685384c91a9d125624a82ff096e304c81646278be21a7c31a902c8b27006423d8817006d12561a3849189de17c42ea8e830a3d0bfe1a3847309e20bfc24a859307520d1c23984f105fe12542488593070217c40554593868e0bfc93484af166a0d1c23984f105fe125402c84912002063433f867d0b26295455889e70db9164e1a3849108e613c417f84950726164c3138ab30ac21982313c67d0c4e4d0c81e4661868e11cc32686610c81164e1a3847309e219fc33e8592903f1a5c320449185fe0d1c93484af0921186e27d8852892319e45ad8b5f068e13c4326867f0cfa0ebc52c8a6515850bfe1a384f108e619e40958859095e12441c9881f158619fc33c862b0cfa186c17f874b20361f1c1278b5a903f006432e84732602193443486408d2f00648aa44a1803213c42398517095620b434b87170a9e3d9c31d881f0941216609586a5068e13c4326902c903f09fc1dd46a58cfe19e433e8ac30eca2d7a34bc0190a2e4c1c4ea851f8a2e1a7a242c48520562fea28dd225228e18ec19680bf0b850d1e331867b0cf2273c5a7432f8ace207a110c0190d4a147c28b867b0cf22d3c28d851d068e0cbc42f827d01c2088480c451f8cf6147c33c8b4f0d4a216431d8697200602fc95e48598cf6147c33c9229169d147e3528347065e147c29088590032405c2f885d506e2433c30c485980321a94290851f09f60d1c197867f0cf2187c5ab885916be42247b4485980320d1c19783271811215e33f867916ae14dc5a346a5868e215c801819700320d1c352832f181e0bd410d837090af19e433d9147169d18262eb868a877f19ec7e6409b893a22ca039c3790135006e7c38f2f0afe3e6200cc8b9077e01cc00c938100350efe19080188307099461040d9a05a0a5206ac6cf0e7d01ce00c821f110d01c6278926080df108c1df406d8972105200cc06d16a20062036c859169603540c1832501b201b4727894880db0064039806d08be101c1c9888703ee229c81e87f30ffa1f0c3b08361066a01bc4a0887f114101be038806f0cc60c7a06cc8571c9e251206ac01903061a3400d845f110e05a430480d901aa49a42968b38910f238430448578b4a006600c8857110e3c640c18887064a3d3c00c885700e601c42d4866511823cd47cf88c70bde2cfa059c0b300f51826258845f0c11060e5a588d311e21954036806f117212c40c181f700e20c544538335247523c65a488f096a312c45a5ce4f00352d26038806f136e3b147634b3f8ac2168259cc4f51a892bc627a854e91c313d44704aef88f62bae13f833080bb017497f4ae589f2125a570c663052a273e1a89224921b24344e74acd812638ea55ac4ef09ea11f2142c2851bf5291e5238454951702240478df289a3134421f8aee911b14c44464a7f88421144523d0af013d2906320847b88f611e401b42e986ba0ba24c1c981131e260c42e86f093db109c22b49d58d461544006854e938b0c9432f9326927300942208e609263015c128492d88ca186248cc4a317d6209a485c5d70ad209e42e248ff84f6441a46ec64909da04c472348bd88823dc2459c72123f2476a44bc0951aa9224604590f6911b108407a802b221d21fe2ad82430ae521b65ea8c0290d713fc27e8b4890d3159c2b4813a90bf0d1c1954853825e1c5a427c9c513aa09041218a4690772db4276898e9073111c30c4827807a03b403c4825811a0ac484043db95d6149218ed00b063a0f6a410c2cb0b41206e2f8869e9027195c27f902484e31914138480f856a36ac83a9068901b1a8c3dd84fb17f52016080912c8e4f02643934801888210523ffc26905750b4e1b090a92145) (q (ReplayFast.packedGroup 6 0x20e60758a7e90633d3403b41338ffa1d843fd87bb171a2c1c099898c8cff217c33f436d8c7e0db218ad28b1e1e4b8c78a831489b73d9441884da8a5714ac2cd883897e705bc5f94a4781d6291a62fcb4b00b2063262dc1ef01c10836106821d025131669a0867b170d1286250832c98af174c4dc4c478cee428c3f989f7171626e23e0c60b01690ae615c88cf0aad12162b0848485270a4c826926c87771f047bb432f84f60eec19746039fd6473a300c6030c020382621c4e914b52d5e2ec8b56988317549734c3f931e139c5c24bd184822f4222cc4590aad30f631f85c29863259c2758a948cc32efc3304c298c8a45721ddc63b0775309e5a580550319076601f81d8983706245cc4bdd806e104c18646538caa194c5ee4c0f8c422f42606c46d175530262e98a6097fb41f42ee8e8910292fe68bb8ba097ef19dc33d8bfc97ab174c524447ba64211ec26d463d9ade2f5476443918c7a18ec1c84bf3925205d40e54beb96ce174c52d4bbf97d62efc1cd8b9697d70e6c5b64bd587aa3b2a5e9c4eb16f92f463228f9c95d342d45f947578a463e5c0f2cae903ca1d5c27e8be4979b0e6c5b24bb389f20e925accd811e520f5c7964a078b8a171c04b86968d47288450386a3145919c67ae8f5b07aa364a165c591059517c62f8867110d62d62002c03d00760012103c0ed040d16662cc8bb31e86368a5e2cf951f1a16bc7a94bb9a33a4afc711462d8c5a3df25d9d1e307a63672316cda507aa3e1a2b7c6470fda1f1c1cd856f0c5a45ba5d4ced31aed247e4b084e714bd069e34090b305c208fc0d34843a602210c273891e9437139c4c3495592aa139c50d45638ac64a4a5cfc26b169d2da6722812b0726499498b424f8cd21fcc3fa87c3049d121e3168486904713cc0ca882296bf025404882aa96bb35cc6c04b5b8bb24c525abcfd710fe357c070467f8d0219fa46dd30111b52d5633c86431f692cde1348b36946b13ac91649b39366271c1208a3491070e4c4414b3f967e26124f6c0f713d9049e30f812696a713cc92f46b780661ada545c08b15150f2615983c896a319e4919424f8c8a093a5a7c06520c90d8e275836284b301ac12c425781de095a1c2c2b70709234e04888d282bb19e40ae41278cfa049a166c2d905992d360798c78800f07540034b4b8bae3c325a4c5d3272d2d1e4b584e71575208631e8820968b17642294b4397be00e45f74b4188ea3d5a555caab13dd217628f89888cff217433f84e716c52cfe2718986967b25ac2768ab68cff19fc4c14b3986ba3fea59bc2b30e81026e7678ecd1bea3b24765809b1cd921b6772886c963b04bc26e4af98fa62d9a566cacd16cd2bbe96c8abc95cb26442768b6e92a327d42758950959b13b44c4424988660922559c9ef09da254228bc4ef0a2d284e50982a68a2f18ec28b4ab18c9a0eba2dec0fb0551147e2738b7e80ef0d5c33184f506b212ac03b45178c7e145c2de851e9507015c02d81ca86af0d5c2ff936689b311ec26c413b8276216a509d16b05511a8e5fb8a1281bb033406e822286b3198c1ac86a2842713d4326813f042612ac5728557075e2a0c0e5413397f604cc81448c5918a238a4bbd28112ee39dc095814727452abe97192d5054d21b64368be6955b18fc26c4aab89d227d253cc0c9259129b61ac835708b5296632684730c81116e22d846301c1295e895831694ab05dc0b0831a8ed31da45634a53869a0d3c07049e986fe1caa4f3c52b03de137a498c2a712620aa24bec45d01c124860148b688afb15f459744939242124a4b4c1610aa5094e2398252929f07d407048c5a3a24e62429d335088e25323e7c3411e6e3c3a1b7c34106dd1a962768e6686930cd4536413d827a00da16bc34905ad094e32682528c5319dc33c8c0c8c47140c29b41a7834e0a6224ac495164d15762e7855c8be319c427f850b1681146e06b8b3689a713fc9ce44c784324c1426984c6890b1a948f640d7890a271406b44a19e2a0c7a248c5f10baa146a242c48506921242242cb35090a2bd206cc53901b1121625084848a3b18a459744a18b9a035c2298b2f0c52205c2be44858942121432180d70c461f3c462851d17ea190c11088531f7a0cd444f89e8918b0884329932513cd1f3e06b862301b229e2311c6430c9a088429c83af09c21a0c3ec87610fe640f453c885310161f3c814451d84422abc5588ab2890b128406b822116a6121406c8a5912f9036632684f901b1121606b864d04420ebc27084848943035c52a864d09ea0ebc501814112d22fd44a784a114a62a4c27a84ab0a3a19341d7822114ae231414b863d0c451286110865309423ce24b4c22115562ab44b4865509ce3ce252ac0d70c9a13d41d78141169a280c4be84e714a9188e31180768a3b14747ff43dba67a07341ed4ab1a07e3ef253cc96917ea253a52cc4eb09091f3e81f8b44835706ac26142d78cc60c8416b47c18f821f3c72c44a194a60506996814109412956110848494a7139c5954a5192f613ac5964a4181963f62351c51d0d4528ee3248fca940704fc27c82130956072c2ab8a8315c9279e557841914a5208631f8820905b0c9c4a24491913e16a206bc0d7164d0f1e2d18b3081af035c2488b2f17a60f1c110882d0442205c2be8aa90696279200cc01915dd225e00c889693ab006456649498032) (ReplayFast.packedGroup 6 0x158a333d0010265188e59f8a1b17a51886085897c879f176c1e7461b951a4b7c30c45939f3e2b0a2b1c351062d14de27987250b25145e23a881e895303dc0778da2893f14c44864497895234a2249c0351d1500660ca84f3249e096c00c444d8ba62f4220ac3930ae50e5e32285d3048a3f1219bc419153d0ae61218958849f25542758952848f140c4cb41a784f60d8a0a0d1611e7104ce16b8133160a26240a08b8903fe484c0d38b9916ea14dc10b84fb093d069e16b8133160a26240a08b89242619449a08e5d0b9a113453182e113ed0506099824f159a21740a08133049e2b3442e90a30fe23efc0d382471729069e127813305ae2c1455f898921461ff43b087f30e66326453181a713ed093e0998abf0266093c5cc898911ce01dc7c58b66849f04cc4c493410b9a2dd4352845316cd091e30d8acd10ba11cc326884320fa2e4c2b29295027505060a08b98835f13bc1d741338c4206bc099824717ea0cdc4a88bf5049e1d941c9812b00e24c6415c4337835e091c20c81330c4210544698a6109d6093c3b28393025601c419b4247826606bc8b09341158e198c1a89225158619e41234133835e0b5c2e685cf072e16d45c68b07131a04cc226c1ff0ca2428c1698e5d0fe60cd416c8703065a0ab40c38726872f18842e9868105ae06bc20a8a9111a62f5460481ff0c46297215ccf390caa27c2123c80b157104ce5d1866316ee04cc49e41af8c4213d432681af0572091c2268419072e198c28b9319245a0ebc48f4397932223e45d18679245a139c1cb8b86889b2b0c563867909250ae60d786210572105422689cf158d124e331851715722d1c405444d88321cbc3318517066f297432a8a4c8573105454841af8c4213d432681af048e4d0415c8419168a0cda1cbc4ab09ea1934239932d150a3914249812b0726158c2268e5f17350cde9a08f3513710ae63288b4715863c241c98be0848f0ebc2da41af8ca218840d78415048e12ac560424798be11cc98084f50c9a12ac54284930ac6220a0d7c62109ea14bc16b85cd0d02174c333841518f22f5425582b9035e07e462b82431d820ecc6ff41afa1461ff43b087f11f7e1fcc3a3870305a60d9419b82d9035e12ac27a932d10b6125c52e867f14bd06be0958ec1060606bc12380e9072d19fe31f8b191c9a176c2e14667882a234a310c6211de2199c33f86f10cf2173c91646f1955a263233fc96b15862af433c85cf1469199e33389cf0ed1199e3108ef113b1188633389430c4219fc57246219286188433386f1156626444c6885f0cf2173c4c14ab395662fd43b2813113dd2ace2e78aad96d61a945bb46f1956e2b0c33c85cf0de1250e31089430d022acc59e4943a1461fcc3c987472682173c5618b6b0ada2632310c621167a106428a8c728c43276428a8a9111a6188420c87650262296a310c6211391234e63d896a8a2b06345a5925524561444469801f03da066c4a189390a2a10445564a91939e306a378c6f11571276616b86512682428c2e987fd0ec232444ec8c9918ae2a4451c4c99a45646e4288456d82620c0c2b68e0e93b32bf455181311d822762648c2d712ea2584915851118fb0cd45eb45178c9a11cc28b8640988f15849494621947231e4623461f8af216a2127c643049e188430f92f6949b106448f8a4d14bd31ee20c896096d320a48fe84069583428c3f987c318be2da4934488398be391451c8883158131e62e98a3898ef04c43b24c7394b613b44b04c5fa1464d043f9891f067e2d1a23dc4f308f5286e2718a1a9487139452141ab89ce06aa124c2c30491230e07a88c287b717541ed459398d6164a2c4c6590b11234e07e88d289530f5469042d785ae12a2623c241181d0b5e5e182d6984f19346494c11986e33e41358cc2882b09ec5a58c5f184e007c0388fad24a90096012893908292ace5fa8ab32681131e32684c68953432425444c78bae49f2254c4a9098e1cbc2638ac6981f049c6078f388e5f106453544c78952131c60884810e5e31cc5308f0f0e76061c6234c738e5e12043268c7b14c23c3c639818718ee13c4623ca5f242a2972397c4f5090219344dc8c770e5d304626384a9147230444e48c7909f2311a63cd0a30fe619dc6484c118952131c51c864d21461fcc3e184f518222722623c64d21461fcc3e18c11982231e25f0c4ab1c89131e2548c9b188e131c240872f15232fac760813112c1131e63e90a30fe619dc5c58a3889532e642548a63098e298c33290a30fe61e9c3a386510cee2f845488f3910ba2964945856125412a4633286810b6a315c2b086ff157e1024732863114b23c3c5488b7e97c332644fb44a994c612a4263cca7098e0362254ca63194e428c3f987470ca219dc3218c6d19c62f8479c84a913ee2afc42e823f11d5338e2e68341244e0c8418a4ca793ee326464dc3410421326685187f30e8e194433b8acd1e722fac55f8989047e3b5a649c4f9205932468b08b8a988f2acc6234c8b9af60f5477c44c78956131a63fd353156d31f679a8b3c98f725446234c79a05a2b0a63bd02d0b6931ce9a08bf522c12f8690987d88e5f2fd451c44c7827e131c5f0872e98e348449354bcd979a2e225f0c92902da2f8262bcc5713ed31b633385a898d7024c04b84dc914f2dfc2e98a5e89b3229c26c4a7f9ffa225a4e7c663139d)))) (q (q (ReplayFast.packedGroup 6 0x17a62f48f3102163cb421380e307b2360407c81011c023adc2cb85310ebd17a60858f2d084e15d41e880e31aa63fa47938f2b07b2023c6c08175020603e40b28eb71e3e380473a8597056e019c0e890828aeb042c79680e316b23ca408180f9020201ac2118f1f1c023adc0448597211615d479982b70bd115d60818f1f00d6042c796842302023adc07c8e010112165c3668b4d1e4a1b543c787632116038c2ba8f310bd63cac39184b9115e14bc7ef45eb82063c7c0808eb701f238040448b4d1e4a038c667838d1e3a0ac42f4c6d903a216f60b28e748aeb03e4700810b1e5a040475b85970daa1e3c21180e3223d0e362df838d0aea4db22cbcc2d02de390a085c10b090f182c79944318b3a3c721d4c58506e3056c73a410b820a360407f8e010076038c1b88597265601ec2cb8f290862121c798810b1e3e0adc0828d8100ca03fc700808902123adc07186c107521ef40e78e9c8b2f3cbc2438f310a82042c78f82b7019a03241f4919d1ff2165c7f48a790af20ddc25c8f2b0d1a10b420585b1a1f21e02243c1091d6e075407f8e01020a360421980e302163c7c15b83711e4e01946da86c50aaa4cac2438c6523ce0a0c82045558e3e36021d4c6c321161b040858f1f020a360403280ff1c0200ec04481091d6e038c1d48b4d1e4a027e04f828706523c721d4c431085a3ca49ab8f2a86e33cbc1f08f290862042c78f82b7020a360403280ff1c0202240848eb701c60fcc1b886d92116121c02f83a920820a0c6c78e4309d312341d244878112360401d89bf169d0dc60848eb703aa074c7988f250a820d4453c433ba416252a14cc2e1047e1a043f987fd0e661d1c1b8829885270cec5558293047e2bba149c33b090e13a45558d611de21a040ca88e306620cd41378292890f358439d8ef086773bc4243867f177635849c788e315120cd440884fb249e0cec6ae454f832a4952274cbad1605121e33f84e124e10dc6732830305f61d8493690b303a6126427483b2868313d44e1433b954e356a13ac27505510c560cc8bdc85eb1e6424342338562230a10fc0ed22e908362a784f709c22bc410e820d043e2aa45938f8b12f5087e10e8af1074a08742aa854f09ee083409988050675083610e854f09ee1a2457885550bb6087c11e8805062a1834978824d0b7a09bc17a883f077608cc1a0820d16750d06098820d12fd0bd610e821f0aaa2bc4402831515520bd45934315874a0cea17ac5550a9e1a2410e821f100a0bd427b84e115e20c541d28b2f067716343e04315847a0c541cd822112f62374126857d0c1a09ec2de4315874a168c11e8fa51afa20149788493041a4dc43b842f5958a2bc42a784f7062a2bc45b6854f09de2e1410f82f50f3638ca18acb6d0262263a17ac23d1c69087e7038b971c0e087c5624233841a2b0a10fcaf1043a381c33083a513f6090c785421d8aaa153c27b821d0c22087c119868915e2183409982ad2282169c591889b158a390477989fb02a20b8442e421d8aaa0874806854f09ee08cc09984e10d120bd42d3840716d205cc30682ad11363bfa17ac21d0266111417a8b5f10fe038416885bc85eb169c44d88f5041a2e5c7cf8ba0846718342a784f70d122bc42aa8493049a169468c85bd046609440288f9b080d0b961bd825d273e027210dc439129d085604691ae832f215c04882e4802f0a54008c017251609f478783410baa00442df819705ea27542d941978c321e8c1b84017802e00441a084110629005e94580110b7e1704731824d0536175413e827f04de2f0c7878341064616ac1ad873b031e32340cb841f0e5a10f421f843505b20b5c6898bf71136005c10a85b104363c6c78b833b1d6916c67578f071e0a0cee2988ae7152a0e5c600421b8586086c3ef8755067616c40e98eb284370b0c2f585e90d1e15e478988e70afe3ba210ad2d1036a32d4345419791e20854070401186820844945827f0dfe239c1a08197064200420cbd28b0baa09f45e18f0f0b8617cc455819704360382455c341062b0c8418a489b915626cc44d8bd91489086e10d85b2936728a444d8a98914307d4450436f91924a7a191c65f06460dbc81748c98f261d1c464856d89da15b2186c5d504f60bc438e88ff126224d42498057046a401c186893926f90096249802493130cd45eb89308dcf1b9c097498384f63f02002c00500f50f26035808f08524202132c2270792099471e497d8daa254e3c7895292cf26cc4e38aa5047e292a4a8cc27042614e414a486d92a221b45f141c9839243024acd2591cb119263248e468b1b163495f4955884241ea4a9c3d302311616374905f093a10bc2c2495190da2ba2149c2e10525202e40589dc928739546a883d51ca524f66458ef69197232c1e692bf176d247e43482ac91cf4b8c56b832a848f13fc12345bd8b7a284a469c021015d157e2af8b509107059418d481d935e2bb40988bc08c3708c430d469584f648ac1b18335103a1a523e7ca2309d6256a18ac3150cca1f3a42eca730262259a421c0d715f5207e1218f9e9017276c1cd89d68ed319dc822472f89f2050c02e89168e4f050c1d18916879f0e6c1e746f187361a9234fc46b13d50dbe1a08ebd06dd0f3e1dc865b201624043cb84fb0f9a0f3c34f463388d6196c31946a58cae0ee428189008cff310c53045638cc6) (ReplayFast.packedGroup 6 0x1bd4956410182de3cba064cf33056e3c7a023c00b1e5e040473a816f008e06742978d811b0e3cb42a68eb703a2370c30b80c91e3d06e638f80e5231d06de30b89be8203056c797400b8202002c1ff8f2e82030404797414581ea1c7c361908b255d01fe6c080039b06075407a87890f16000c36287130e3e01fc44a82071c020b7c77190871e3d046671786cb0f1e41ea080c00b02020fb4794410180160fe4080410b8002002415a8f3310ae3c92080c16b1d6e3cb40b78d8101ea002c1e88f271c5e1b2c3c7811880173cbc005816b1d6d002e0db80011e5e05bc0ec8101028a056c73a800b23163ca49958b29093a2a74798400b9e5e05bc6c081d91e4e3cb40858f271e5a38bc365878f01da04647948fe9001506de797816f1b0208cc0ec8f27033a06e479681b71b0e38020dbc1f7000206dc0e041b983ee08cc797800102de360407681b9047207060e081e322f108e60ec8f271e5e05bc6c08041033a0004700809d0da21b1438f917f265506e666781b922f908ce7978101096d07661d2810182023cba0abcfe91e55042e1ec816f1b010406256848d1e4e0404796847f02163ca40b78fe91b023cac1ec80411c5e0dec1cf410b891a3c9c0808f2d08fe0f4c1bc816f1b0201041cf8e2e820300040808f1122fe2a747948f311e5e05bc9958b29093a0dc2080c48d1e5d0326141828b049a3b8a05cc3e11e51028607590790139001e0b08e7480033cbc00080071e52028470080b9080a15d406b81011d6e042c79684230aea038c53c852f08a21e1c84585968173028470080071e5236040858f2d084615d407192ab0e3d02ae62091488143001c000857501c603e46c080a11e4e02ac03d803d1c860fe427440ab82163cb400080071e52028479384230aea038c36086cb0f1e115c297805901f63adc07e8f1f02163cb4211806b0aea038c06680c9018a0fe405c8f2502ae3ccc1ba80ab0b963caa055c2b720be01ac2048873240602ac2bc81fb15ee210a0abc69d14f102e619a835d169a0dcc45240a181f23604794857501c6010403d86c10d961b143c7810b1e5a03ec75b80fd1e3e108c035857501c6333c41584571e5614bc05f8e9d0116073c5a68009104a3c94799838d1e39003e4a986ca800f00040668ccf000d002e4158f2a800f0fb4165919c8003033466780011e5e001c79483ed0b1a0f344108ff0800f3cc40038f2b0192032c066810b1e5a14c475b88691c0202240808d8100ca041c78f84250aea002c141828b050e3b8c78e859d24463ccc2d582b7070a36bc28491730f19002e06480cb019a042c79685311d6e21a470081011b0210942ba80e320f21f92003c10b1e5a14c475b81071e3e032406580cd10d238040808d81084a15d41be80070fca1b44366876d0ec6129427e840a800f042c796857501c6032c141828b050e3b8c78e92230b561bea000c10b1e5a3cc4212857500023ca40038e01001e3adc08081071b023c7c01d80a11e56002c41c82db1b9502860808d810076041c78f80b902163cb4212857501c611446e58787137e422c3f28283050e10c204fc1571ce9003e044806b02163cb42ba88c30172042c79684250bd236040818f1f056a0ac47928f1d001e1e1c3be908b01423cac1be825d013d028607180cb0b7e36ac771922305060ca42f580a081733ccc05c8f1f020636040838eb70aea042c7968d830f121b1438f40b9811201ac0858f2d0aea0adc4f688c30f123adc36281010aa9001e0008f2900d63cc42ba810b1e5a03f407d8f1f1d6e02e4795808f000e3ccc15b88c2800f3cac1be80fb1d6e03f478f80f91b0201ac0858f2d1e6215d42ed81d9000e3c9a0ecc425008225546e587890f0e223413587670efa0ac41d083bb1959001e795808f01f63adc07e8f1f00d6042c7968575000e08cc78e400780b203f407c810b1e5a001c8618d81137e076477140078d961e3c00340b982163cb4212857501c602e422b40078aea042c7968425000d02e607d8eb701f236040858f2d0aea038c3c4876d000603f478f80f91b02042c79680cd199e0ad415b82b11e4a3ccc78e85bf082e0ddc82c87e70d3215e411c40019e62000405c8f2b070e19fc70080fd0c2119fe798800101723cac1c385e91b02040c308cf1f056e0ac479988bd1e3917a60858f2d084a15d407191bd0bd117ae0d08e9c8bd315d438f40b982163cb42128575001e1e243c386c50efa02e478f80fd0206155470040b982163cb415a82b705623c947998f1d0bd202e479345e98f7e12ec04fc3291d39003e2ba810b1e5a001e07184508003042c7968f31084a000470080f901fa03ec78f800f1b023adc0858f2d0aea038c001c0650f121e143628007000601ea007c57502162c3c796400182163cb479884250aea038c04480011cea019c0ef8fd2800302240858f2d1e62109407180cd019603140008eb7020233246c080650bd222440078e9d1e4a360401d8f1f0aea038c38f86c32116027a005cd810076019478f808902163cb4212857501c620e422882870f0a3c74448800f1d3a0ca479240018112042c7968f31084a15d406585e90ec6001c0328001001636040818f1f0bd63cac41c840d05060a2c14385ab1dc6488c78e45eb80ca36040418fe88bd315d40858f2d01c6443a2bacf2f0aea0f442c68575019a3ccc2f491ff1e4d)) (q (ReplayFast.packedGroup 6 0xc79580551e4e030405087871e5a03d441540c19e4e000c79580071e5210a40058e430a5e150479680f5008e11446c087870f16422c3898c2d1c0220a40ce816505d639d2050c0031e56000404f8a9d1e59027e3be87bf0972035c291405587f20ffc79380071e523cb407a84051b02003e0078e2e800f07dc0018f2b0002354c79380071e5a03d402a83d107de360471780758d961e3c41540558002002c0038d5308863fe41c480751a9a015203ad19d0b4601d203fc9e70a4501d62218ff90712008c000800b000e354c25b8071122e149405481ef1c0205f402140078886150487440038016390c79780071d6e000c70081a5008634ec0018e01000e3adc0058e43034a010c03a8f2e809b019473a800582ca3602001c0071d6e001479380a11e5a03d4001843d087e3ca4798812307a607542988205033a20a403f40038006028479680071d6e3cbc0058e43018201347948fd11fd24d5c25c83ef1d3a1a446c0404d8006001c797800b199e027c6c088291252013429d81c50c12135499d404d813e360449482831052067402680a11e5a108c0358003000e3adc07a800b1c8602fc74e81c50116044c0e784f30a4a423c0fa8f251b823c742df92cb1e663c7c16182e8813f028479680051e4e000c0038eb70016390c71786c10dea027c29780bf028b455c74e409f81423cb40028f271c5e1b1c389842300d6000c0038eb701ea025c0058e430002027c07082af028a3a7426a81db0a5a423c011838f0c02398439f41458116073c0cf821e8007001c75b80a11e5a03d40028f271e6207542988123040a06744148d8107b2000a091c0051e4e3cbc38886c51c5e360409181811e51048e0028f270e221b147178d810eda3cc403c87208183001479383d107a63fa479440a1800e3adc7978d3b00e9001e79781231e5e3cb40508f2f000e108c7978145000a3c9c05d8d811c5e1b0437486c501e2019400081371e62150c05f80c11d3a0abc04581d7210105160058e430222001a05dc1751e5d028679483ed1fd1004e1e98423026e1274379877323490016797800b1c86028470081571e5202ec796804301d606940d18eb71d3a05d46c08b59000a1b040b08e750b0a004c79840bb9e5e055c21a83f30289028679783f90b95010e79780bb1e5a03ac0058e430086028479483ef1fd23cac210809d0d9a1b543b1878f08aa05fc0ba8d531d6e14c4798417f8a5e0fbc7f48f2b1e5a3c9c3df84b902fe3cc429881751d6d05fe8ce8443039a1492050cf2d0016390c021842302fe3c9c1e980a082ff02ec00083fb1fdd02ee0058e430086360405d81b882af0f8c7f440bb9e5a36046c38f2701d6333c1e88b5901760dfc36992af0daa1e3c22a852f208616442c385a3096e1224320414580ea0e2c75b4123886a0ffc1c541019cea002c1f0817f1e52126c76a40d59b9239d203acf29086a000466780d500ea3604200849b08ce3cc40808e01009a1cfc367882880eb035479484350016390c000807501da048c36086c70e2605140ce81a51c0202a41de86fd119e008c26a932b082e3cc42c28e7503d6238413d9242828b10d4000814507fe119a0a2c52f0a8208140ea8f30824703b40058e43007a01d4413807b26560e0429384d71b8e06da06ac1f70016390c74e8113033e073c06a8d81007a03b40a287110e1e1b1437b807b0316048c995414583ee03546c080ed0016390c01e8e9d039e067c21a8001040a14bc23383d100f61b140a240d59d3a10d400580010802119c2a380d51c0201340e280a8828b002c72186f922ad048e25c8526823303cc88d41018a5e040475b854d1e5d0406044842f00d6002c721800103aa039c0d29175040a0abc38888e10dda07ac73a849d161903560058e430a5e3cbc2a68eb70bea1c3c37b915680f312742de8f2e80ab000402a895d1e5a01541bf83e51fd23cac7fc84431e62023c3958f33083e410c2bc8d8101e2002c721803d00ca14bc3f782491fbe3c943c487870d8a422c03c89bf01aa380402c83aa81ab002c7218a47185a0a0c8e38eb6813f002c72181f303d207bc73a8eb71d3a067c17540559e5e3c9c2978f2d00aa150c7988425023205d46c040559e5e3c9c2978f2d1d6e01546c080471e5612c47f4405587de3fa42de8f2d1e56108407a852f0016390c0e883b31c0220a40ce81bf05d5011e71790e112a9002e79780d5013e002c86c8f268017002c0b78d810202380401d80e50112019429780551e5a15342a385411d6e3cc40ea81451e5610ac1bd81571d3a070410380470efe1e0c36286d503621b82023cf2b008e333c20584b9024607b4792835d0c2a3c7a0e0c0e50076075403287110e1e1c34362908b259e06c63dc877b05b6068630b8f1e82af0684172414581aa027c7f44055813e03540b78d8100aa10840ab41018002011c8d540d582de360479480d51e5a2d6421180551e4e03c4023800b0a5e00048fe8e01237a1c7a06ac09f008e0354793848d0fb90356005854d1d6e1504798816f1b0203b479483d5008201ec1d486c0813f12c40054055801614bc08c4047999e002c0238e010002015406a4047801606740238f270202360404f8eb703823cb40d881448383011c7938f2f091a0fcc1d241b189ee155c99b8d5316b1027e080819d03623a7404f81c11b02039436692ae8383) (q (ReplayFast.packedGroup 6 0x367c8e4924909f63e0c9c181f1120105160a289d082f712d44f285a302f612d44f285a313de0e6c35289f882af197c14985a3096a0c8c0ab417b944e281415d86a482af27944ed880b13ba277c1e786a513c5052627c847325fa493c0ca8381256e4954986414583fe04c46ba879b0ec21c2c3a7836506c23b6440783028233074c08c41158c76045209bc655124504962728bda8247236c1494117807e2e7a08ac63706d9044e63584d8821713bc26d4101926a066a073c2931f162d92072c48b0749035633c8fb481930bb413a402d8ce6364a00ec02d003a4c4c12540c1a206441430c40bb9586177457940b99b163d241358eea81673d8c781826b1b5102a62a5853f041a1862050c84f14562a6c11f8aec813f226c65a40918dc624340ff896680f72c9460381ff136901e61548329038d01d61008f8f175d01be11e8c0e80ab176c1dd404d83fe085c23b8335101a1fea023c50b1629010e09889a4807b0294154402b9d3236a2005c9cb048228f2002c4f70265000e19e859280033cbc00283d10016360400080031e560fa41f18f2d009a3c9a002c02b1e5a00040028eb70d363cba015c0031e5600ac793800b1b020f6471780470d821b0c2978763013e035c3df886b1e6100ae79780012086001475b8161234100060028eb70002058479740018002002e00280bb1d6d001e223869d0c09000673a8f2900063cac0058e431b0200f4021800100561292000c0430016390c6c0803d1cea04440018f2b1e520df4214806b011e0f445ac860b1e66000479881df026e460c37586f3044a1df43b9840d078a16ac99485df029e03bc0728f1f1c020a747dd4001800a3adc00080068087360473a80031e563ca421480051d6e12747988f2f03d2150c0218b5907723f8c2cd84b90d1a182c04887230b623cca021c00b1c8600f40018f2b1e5210a40218f2d01e24372026ce2f01e201d2021c0051d6e00041ff800680571dbc3b98ff50d9602cc58640078a8a2a72002c00500863804015800700ca2d72003c007000a3cb429880f500063cac21581d5011e39a400280431c020134793802b000e3cb429880f500063cac21581d500aa39d403c806f13d23ccc15b82bd1e3e3c74247819d045d01be0028f2900de02e45ac406f80063cac1be86c50eda001479680f50016390c03780c915a6360203cc005000e3cb429880f500063cac3c48fde80ab002c7218111000a001c796853101ea000c795842b03aa11543c486ed029101360158005008638040038f2d0a62000c795804716b900ae00380051e5a14c40018f2b00563ca40268f27008e36041f78f2e809b00ac79483d1000a010c70080071e5a14c40ea800b1c8600041f38d8100aa0282015c3d100563c9c1fc8f2e8057000c795837d000e0014796853101ea10ac02384511b021e24064876d00dd001600381d500063cac0058e43000a3c9c02480911e5e00ac1e8840107d2360479480ed00f61b141e4402b9e5e024400381d500063cac0058e4301aa01e470080e7185a0ecc36886cd09fa1bb40158dc9009901e67978091000a001c0ea80031e56002c72180a91e5203041e481010dda01e499541018122002c72180051e4e012400381d500063cac06083c90eda1b1408540d580063cac0028f2706f6002c72180070856040470080a91e52359406a410b80f612940648d808153000466780a882030dec616939f081502a68c580231b2e45fc35380a881ab02440018f2b000e10ac0ea808f00d6030436c407982ca01e406a40c980f2001a05cc1651e5d024630b860b019100160fb800b000a0fdc0bd4005800a0f4466783f701723a7404884b91e2a2ecc8be4091800a0fdc6c080b91d3a03b4032809100063cac003842b03aa023c1f08f2902160ee4080821f213e140c3d8860b0bda3cca085c3f701723a7408080031e560df41fb8d8101da0194003842b03aa023c1e486d90dc21db43be87b3078a103c28985dd090d04060f5809300020abc070843b1e660adc0d040b99b0203b40058e4300ca02440018f2b000e10ac0ea808f0976246425186ef0dea030c386820305be0682002c0911e5e042c74e8093017207ac00280031e56001c21581d50016390c0008065007a03b403d86c10d8e417c3b1802b0e260abc10280e1087610dc7998f2906fa129443984fd0bbe103a05cc0070016390c73a81011b0200f4076807b0d82161405c41019e5e0fcc0fb81011651042e797800700063cac0058e43022612ec34884a31b021be437681651cea04dc05c40a1807a1b5c8468db28123002c721819d034a1bf47004055833a47f2003cf2f1e62001c02a80910216010c0508b5882173cc402a8001090502866b98e0081233cc402a80010906002c7218f310246360401e80ed00f61b0437a86c50142001c79480431c0201640488e7503a2042c0f7814481233cc405080431c02016404880551652001c79480031e5610a41be800b1c86048c6c0803d01da01ec360905f0782196c362806b011e00046678ccd19a207cc08581cf03a63a74792812510ae0c4479983830af600dc11286a9022a045c8948470821702440018f2b085201ac04780010f7a0abc08580e11e3e111c799821525963c72091c0a100aa00047f740438016390c0d280428183039c0768b5d1c01028600080a10872015406084668143) (ReplayFast.packedGroup 6 0x65c38289090f2a04c46ba891a835f23cc4b28e8e833323cc32584c9075d065e4b2922681971ca4451408780f2032c04388f3027248643808fbf032d063e13d85d7031d065e2eb864b04f60ebc08e88e90cae063e92a922b099e0cd471c85c68273007c41b40cb810e175c4798e8f11bd02de2dc80b68163168c479408780f223b4479864b010e06bc46f4087803e08bc33b8087106e023c04692190e0e1c2c3ea818e810f173c472407980c622a2019c4f5109212ac1a0885b0dfa149c2a8866f1515007e479806300f2085405882950c96197c09c8033003e032c82c80868197023c04480cb064a385a065c0cb12ca06ec8bc40cb8116023c0cc801f0c96197c82c8033042a02c414a8139010f170423e8ec6803f259409c80b1052a022c0478089003e0644043863f064a3a9c6f785bf2242032a043c191178d00ce0588295027209fc32f864b010e065c45980330a2d065e0cb805912bd065e27c813901620a540478089064a385c2dd9178827302c410a83250662352432f864b011e02240468f511c12416436f81b31eaa065c775825f027222046b58abc832f02340448e0900ae448409c893b032e24720ccc3251d4d063e2db861d0d0504e61148f528197186435890be816f168c47440b1816202240478139011a382c5458329031e083405b920f0a4502de9388139011e02240588e2b011a382c54583291c3a386c0da88f7016e032c6fc4139841a04e413d8198827302c409c4199a67604ba09cc089011a0c9470440cb811e02243478e2d087638a429888de816f02c4044808f1516023470583291c36063c10680870a5238ac938887f11ee06d47098df906ba22b427f88b0816304e40cc865d0d1a028c141864b016202dc043808b011e02349c785d924e2032c197924b21fe3a7c74d829d1d4209841aa8b391d51066609c808b011e176418488f711ca237c46c8d890f561f54933925511d9065e285890e827306ec938407992ca235a031c23300c612cc8174063927e259403189470466499c3eb819708a6240a031c89d12ca01e4442813900c6212c119808b011e022434590ed09ea249c48192090f4a1ca209cc089011a193444e8903127e065c39c86b480f3018c42582330112023426385d7120609ec03c90ed0662312444e8199027204c463040799096022c0478089124e48243d7870b00f1065e031884b0116022438480798e522272031c23500c608cc27b8219068a0d0c2ec82f100f20a340519337032e186211ac885046a251c44e893f0112023493392590d6908d64378885046624fc03184f70482022c046902d049a32c41948c8e80c72274119821921a608cc84a82d90432021c045808f01120234442886f047e0a4403187310c624084196832b11c6063c16289270c422a5c2624233846608d447988d9205e12bc25a824b11aa021c193902f095e08e44a287a70f6e0a4c045825d121231c4850425d89fa11bc0438327205e12d425782390f5e251438587a90f420a4c04580890e52168c4749035106623345f69384849708e43d4879511262224447846f0ea2226211cc08b011e48247dc88fc846b08cc49b891d046a25948bc4235810e20b449d890f09c240bc045808f1b1a1ea43ca84b5095e22fc5b28e6f125d08ce47988df0c9608cc4b29391106d08ce4b2922711162344045808902621ca438287951aea2352117c4eb106d08563258965272108362799270840728e42a78aba83db48540c392548283153c0bd8b0080df050403781ed040610644b9420392a2080a0a0c6510cee174c1068481028108362e98203090201bc0a48bf126810526239923880e3052403842038526174c532806f158e0a4c336406f883201bc10189510525080e2e9922d0cf62aec1068aa30ba6080c23b806f245a19e456184f30ffa1d843fd87bb0c4e13ec299844b18820b641af8335092101be2e9916100dd083620c894d0bb60a6c56184770fe61f448338e588407106455e41ed83da08f4100c19d026507b620c85d3181e13ac55e41eb931e2c240ff8b8e83d3431c15641d9806a175c2b481d883c7175c128823503b309e40ec41db980a00da0ecc5c5100217220ebc9e112b628cc51186771f79073e2ad844c839b318c34541c58736047a0dfc243047e298a005c1bf00162b420dfc243037d070615680510c9d06fe11f8a7a837343f45c641b78cc6353c1a88d49214e07bc53f86a0836324cc6d140cb8bb2032c6ac82ed0bfe186429e85a71539068e33989be83431a0c614874f1d0d067e2ec824c83171a2440c41819eee2b0a0bfc2930fd905ee27f8a4282af0cec93640a98a9202a208fc13104860c0c08f82f50e9905162e78fc280df01bc099411b8cf62372078c9ef0cbe40c40a28a1f144a12d432c867710c611ac14989e51cde0e6c2d187970f2228843bb87cd0f3a0ee42ad86331f6e0f742c185812742129c21380f10582143c08d86b2828b0a4c2d184b513ca05ec0a2815710ea282c516846b0ea20e6c32d855b07721e5c480831d0f8e1ddc3e685010a0a113c2b983dd0b06160401f82c1169d055e4f2865f052627bc1e789f8828b0a4c0ab817b096a279419285a30cbe289c5158867140a0ee41ab8bb9028a255c0bf8ecb030213ec2988e230c163e120c0ca0513ca289c1dc865b057624020bfc4b513ca0ee432d81750412))))) (q (q (q (ReplayFast.packedGroup 6 0x65a0d1cca919b6345c66180ed057e068a04fc64b049a027a083c1070445068e11382672382474a06bc29502a5023e63a822d18b9009604785a30049023e5988aa9011e0a144f2881f165d023e5978285011e2b0c4f282210afa0d2a047c51b004a023c105828d25f20c348bc408f811e078c57a408f93ca035c146857915ea0094105902f22f20bc438e808f25c6068a06bc9e501ae40cc01240d7804a2cbc32b828d01ae082c3258aa904860a449c8828685230a4414d820b165a018c4bd429b9652140c5964291896600920f1c0250926195c146820b0522211c1848b2d1656078c02b922b11fe0cd416c939b10250a464bd8025165e082c8bc893505222aa411084f1164e232440a818e852349547d5922a851b0a141108b2f13ca073c51b8285165e08844f2851d06950a1e012865f064a4c7429185f11e010a16270820b22f20092105caa9165e146c1058af5004a175459982850bba0f1a142c5d516660a14527824513ca0b8414386250d260cd4195826f12b22d22143c2e10b9a0a8417e83350e964ddc1954285804a1a24938420b864600920c0c0a3014a48ac52992551272064434b4025966a00940c08643044211dc3f9857d0fb1060659a802504162cbc23b87f30f860a140c08ac3047a394463f821302650a1659a8287165d082e59a802508ee1fcc32182210afa1f6414980d914a1009659a820b004a190c23b87f504420a143f4851d023a16a2143cf3513c90a1652784e115621252012cb35004a082c23b87f11f7e293c28d8b2d245604742a783351662204c59540258416293c3678637005214442a78024841711dc3f98b2f067e2aa20a7c4cb09a503560ef849d029d01361058293139e11dc3f987470f260a1c02680d5050a2b0c098856d0ec90a16105828708ee1fcc1498b5481ab082c13a8287139e0a4c06a8679050a0ae456140d5841609d414389cf08ee1fcc14986430fb2173c4c6404d850e273c23b87f304ea082c1498643009a03544ca4287939e11dc3f9827504160a4c321829104ea082c331828d050d013616b820b0cc601345b240e7957a039c4d24291935619e48cd87d8851b0b5c105866301ce1564026c04d15f90a1e16b8abd12e2013455242858cfa19e436e8ac284f3153c1974275a72a082e13c84770fe609d41ab83590cc6302c27b8b570d9e2d6c014820b01c22a0c051830e84eb0a143e1885f139e16d413a864326321f6213ac50d0cd61f4c13a8f76850b217c3218beb050a1f6433d8b62850b143457c833f14b509e6099824d1e9a17641ab866318160d6442f887f01c224b42fb813325aa0d44250427595f213948a1425f8962101a12ec67b150d02265da8089050a383212bd00f08ed092e73e8534849305e444142478b1a186211fc987048e26420e9c67b236502c612280b08233074c15a81190e26030a11cc3570cc60384130885316c108d632187e9268219e46f683370c51085e23b87fd0ec21fcc3a382d7049a04cc9c781951786238c2798335046a292451c88c5042e04ac0fb83030142204427d8019163908d6126813311c60cd423b87fd0ec21fcc1198b0524da27da119c7c3067e31fc2bb89c8845f11dc3f9864318b21f620a9c24d0265007e00f8152843f007c10f4117803e045a114c01f0491086600f82568013007c0044215803e2d3a106c01f0fed06ee00f88c2836b007c82d41af803e1b6a0d5c01f25a5066600f86a8832f007c37040c3803e030a0a7c01f029d04e600f9048821f111c34e802e81971fe414a40b79d4a3a8c1ea8d66808f011c59040b18ba60cf2046c3250119023e6b981c0811b0ce4346808d07a20e942d18bb916e22d8c9c48b80811b2e1c06b81b70cc60d446a485a525c63f6c250408b82620c0c08792e4805b00b46cd4089976a0b341448eec810f10e462d407984f60c5492a4063a45609ec19a8363062500ce28385e50769007e031801f00661fcc3348655122210644494063803e00cc3f986690caa21f4031841b003e00cc3f990a30cd2195448d4033911600cc3998089011a239435a88788067018c01985d7244e018c019801f0bae235446c81ed08a6237a019c8d10066023c04587a724121c0c031808911b2222c394854f106d00ce47287330066022404688790d6a4cbc42a406391da239400f8e2524cd00ce45482d7003f01e4019801f10ee04e4019801f0332220490c87050f2a23cc4e2887b1ce621f200fc01f00c6091411f8864803f007c031c855011202c44748a7d1131007e019824d11e604e4019801f011e02244e283250b46169c65b8efb1bf649d42e58719127a22ec3558b2e806706640198087036d00ce043801f0116023c04480b712562144019890924121ebc38580ca8067018c05b893b003e2144043892b09ce022c0478089123611bc26181ab0f5e07dc38581ad025600ca05bc06311be065c05b81af03761ebc385808b011206d4394888a8377022c0478d8d11a906d6479864b0c1213d446840b7835e021c047808d016e1f5c3d681b5032e139c71088e4836b022c04789251b1a244a05bc8f3011e023405b88ec835f007c03188410333381c47940638272018c043808b011e02240cc892b116e07fc0d5846f12350666045808f00f2486438090211b12065e46c8087810e065c0cc88a2832f021c0cc8063116e04e40d7893b2432) (ReplayFast.packedGroup 6 0x34920a3c1d5005233c407782b7022e023c65d400982ee328c0ea802919e2019468d860b085e349400486ed02ce320424e8171161a319a033c12100d6009c00780671912059c69e40679a7a00a467d864b028e09a42d48cdd0b2a019c695414782ee32ac0e8802919f6182c6a082b701de009482a8d2300820f5410a8d2b085a3fa46994121801e0ffc007860b1a7a0484694842f02b2345c0f0802919f20ad401380ef07a201940078d3f0b4a08a40a3857f0082336c0d792e3014e068a0acc121001e0f44035802700ca00a40ac860b1a7a33e46948d3f086603bc15b8307190e12740ef819723490566007814787ea3482090c3eb001d01ae007806b07fe3432035c02919de009c007864d004a0e9468083d51a0643bc3ff800080cf193401283d5074a348a013cc371872051c60c81df001e009c1e883e907e630bc615849d085e46943b78ff5161a425c60b40279832192c32684b700ce30bc24e802680cf193432583a518561984012844b076211dc3bc83de804f30bc217806b00523094325864d08be15341d28c1d185607541bc860b187600243b6861f0789003e0338029024206ec74a8027190a321c1f683f91906003c6404027837604841e8815907f2059c0b08d011a1e342464f80271c5d056601481bb1d2a04841e88d371a1a34f4212815f02b237c4637845721c22b4a0ddc0671832051e12a8c368243019c01486850c321a1c325864d0b1a048460c8c3712d212da090c0250d0e192c3268121096e154c0b08c8507ae320a09ccd1b1a3e0f5c6154137805233dc61281f119e9019e01486850c3204dc89c80671b5a051c2ed864d009a04e43f18b7a827318d419a831e80cf00a43428619026e124c0c1824d050644e40338d39187233ec6958cdd05660f5c21182690e69019e03381df093a04e20c1c445230d04e60148d2719e630bc66a8183084a0acc1348138826f00a434286190bb6192c32681bb026e03d42c792e3037a0a9c0f1889b009a02841da849d19e609ac61741e3998a127465e41378c9627ec0a381370c9616a4326804d00521a1430c85db03c627d46b889fc83c700a434286190962087209bc0290d0a18642ed864b0c9a17bc2fb85f90b4a17ec2c78025026e219c5148a0513a228ac6b88559143e25044ab41378c96193409b8a0910e228bc34f829309da25044ad41378c6a193418f83350fc6282c09b8a30837700a434286190c9619340dd85ef0bee16942c7802501ea284450b89ff142a28641cd8752837727c4014864b0b52019c342861901ea4b8c0de82a703460fe40058c1f198233146598cb1197a32ec74a81df084a20943b68720834700a4608418380523a5407b8c2481fb075410340f581ea03f460f8269195d03f6135818281eb00a46128cb304ce332a053c0290d0a08c40534073985630bc60f8073184103ae32592eb026623d2056c0ad1856012c60f40a792620932047c4931ff100a6306808f0c9616a404786350d0a00a40758485014d03ae0148617058e1654075810305ee0b5c190809e81d703ac04780250c9a30d461783d31b3103ae04780eb1fd2192c2d480290dfe029e053808f004a192c3268a5b14d2298c533813714b903ae04780250c9a185c07583a51e4503ae30b808f004a19341eb8806814f0a0c12680a6815b010401f8cba814f03ac141808f0d0e192c32680a71faa35cc626866102662fcc62a40a7850603ac30b80a7011e192c30685a90c6e18d460a8c1f113602b42d082c705ae42fa056c2830c96226c326804d0142428c3f9808f120a30ac15d8233037e2afa053c08f004a19340538c5307b2415a053c08f0c9618342d4864d014e33040568595120a336468f8267057502b604780250c9a2182053c0fd011e009431b863507ae0f640568f230b42029c16390bf1a060d9c10840ad81fa023c325864d0d0a2414690873f015a12dc01191930dc903ae30b80f501320a0c0dd81a301d634220ddc28301ea0b14343864b0c9a343496885570526304c661828f245a226a075c0eb011e192c306828301ea026432684b70a5e068c04f8cb51a22011421384550f0e422c100809c8347023c325864d058a1a1c968817103960e94099889b0cc232ea07ac08f0c9a0e9407a808f0c6e192c32686850cc206ec09981a31fd21724047864b0c9a198414185b5009a18e423b87f3046618a4916830115f106ee047802507aa0a0c343864b0c9a198409981bb0512330c5f98c1e83771a1c6758bf31845068e65e828919cd03d665d828919c9023e5e1808f03c616ca06bcc87195234dc66d8d171a5231bc07a82bf0846007a047c1e30d0e248404782c701ae12c422c40d7811e0b1c30b864b03c60f4434280290b4a183412682f7217e3bd407181030346035c44d41a3992e32d460f8cc1188a331c185830500ca1c7c63a8cb90d8a0744106408f8c96078c1e8864d0416068c02681bb00520bdc44d8103011e330a0ddc0290499068e014820b0c2e192c0f183d105b2093417b810308c229e430681a3066a06ec4b3826d113506ee60f8065192e32bc6628cc1198e0b040dd41a3849a18d456f81a28417078c1e88635059200a41268adf14ae068e0d18c3683c7082c0f182c9058e088631a90fa84170da41b586351d7a34320f1c029203d023e325824d1136027c60f8c9702e2059c04741978ee6)) (q (ReplayFast.packedGroup 6 0x1c0b9800f088e1934026802900a600740758f4480a7003c01d812b007e0024003808302c6111c31a8857063e09cc16a80e103de241c099403f8012001c014864b02f233e42d48d731cf615e42c78c551986099466d403b8012009e0138006801f0024003800f004f05e401d400f801e001c343812b039635cc004800702f20f44007819d0052009c67c8ca91a7a34dc07b81d5084a37c410291bb0e29009e2018006801f001c01384030012001c0bc8009001e193402685db005200ec67c8ca91a7a34dc07b84251be22d9455e8131107a26a408c87e2807731bc0b68006804f003c326804d0012001c3438025004e00fc69e8d37007637c46908b65157a014c80483ab164600d46378113026208fa01fc179000d00ee3268d371be22d941cd80e6804f001c082843b08cd003e00480070d0e05e42a84009801204d400340098c1600242c68d0280133424012905507a63402003c007065a0024007802708be1c6c21c8a6d005d009e003800900521a1c34286390c32009c26f803a804f002401486850c32016434e802700ca0882013c029001e0164342861900121a7404b8447007e14842ff80e100ca009c31a810d08922b7c2034059812e00a43428619001e002402c810f08c2215a02cc059001200a434280650c6a14ac0f9831e80b3003c2308009007e146401486850c32003c0138097000e18e4094810b04bd00fe00480290d0a186401dc447001e1a1c01d8523229a2a0201dc00900521a1430c80070d3a0cb2003c009000e135421f81ef001e00a434280bf0182117c620908e800f00240f78065004e003c1e880290d0a01fc039803b000e03d4056803f0c323a54203889700fa1b2c3c78067050601640868009088e19348a4804d02ee027a02cc073007e003c03f803b00ca001c07a80ad07a200a474a807d0d961e3c0338283001207bc3428619112e0b442308059188229e202cc281052a234a01fc00f00fe00240f78635007d001e007807f007600240f78635000e00fe21c846308be182c2cf86a10b35001e8628027001e002401486850c32101c2238897021a02ac004800f004e101c0b080290d0a186431a80650b4a001c18f403b8c9a39c403280f5072601fc137800f0b4a0024014864d0d0a0fd430c85db088e00ec043804d225d00ee0148685001e0fd430c85db00e6019407a802707a2002427d803b19e6335465e82b3007e1d04141806a807700a400783f5188216ac00481ef00fe1a1430c889700e63a5402c806501ea003c1e88009011e00ec1be8092807700ec01f8c44812710a403e86c10ec640dc25c840e811f019407a800f07a200a467a8cd7197e3144159803f05161d0202cc029001e0fd4620800903de01fc3428619112e0fe434380590c0e155c53c407380fe00240f78093004e003c1e886370d0a30bc619842906fa01cc2d585c30252038c23186fb186901ce032826f001e169400480290c9a1a14039839307ea18642ed8447225e01340438e7101e9021e3258a2f0d5e28a2039c00f0c96009c03285a507a200243268c2b010e03d40398c3b088e44bc02689fa810f003c0138c2f00523094862824d182a0a0c07491d912fa30d41ff8c3680ff002400786370b4a1a142e4807f000e0caa03fc00903de024c00780290d0a18642318087083a003c01486850c32117c2cd800880cb003c032845f08c6002401486370c6a1a1404785a525c6171405382a70e36030c06d81f50d4201fa061c2390b3501fe007806508be002421c86870c72098c01a900500fd023e3058065804e003c1e8800909f600a432686850c32169489c85db151a4b8c1538021006a01ac60f8cc1196632f49668cb1196a0194211830b060a31d465c81dd104a1b141d6902280d7192c326889b009a01aa013c027001e0fb461b4027801e0fac013406b876a0282033c00f07a200a40338cf1166e334a033c0291d2a003c1e88137166e335c4158cd8804f003c01483e507da169474a86850c320f440c181bd108a124c05680f500fa1b2c3c7800f07a234dc4158d30801f009c61b80090c9a192c0358c2f004a415461583d3001e30d2013c009004e019c03591951a4101ae00480290d0a0e542a0824680cf009c00480290c9619340358067001e33e2033c02700ce01ae0148685048d019e326864b004a2efc0268009004e01ac22186870c723fa42a0807e804f009400484fb0c9619341d28497004e0f641ea8bbf1a4e150414982571799009e012864d074a125c004864b0272003e2a084b6801319340138121004a002400783a5092d003e03380090242009c007806b8c9a0e9469090ef0ffe336a033c009005233e2004c1210c9a0e94007806b024205dc03380270012051c0478025005232741ea8ca50c9619342d482bb0b2a2a3a047c60b004a0f54325864d177e030c0ea80ed08ba11942978065011e34b415b843302e2045c10f8c69197a06740d2916b189d023e32580250c9a2efc020808f086610ac69a80c70ffe337a047c1d50432023c15b82b119be0564676408f83aa14bc032821f033a023c09940c383aa03b429780650052192c679860b19fa10cc0b380c30e2603f42d4826d0af208a20b3c02919fa392c15e8ccb19c205662ca92e2828f04841ca40098c96193425b8009028e10cc2158d250e7a34720a3c1771946002422e81470c16) (q (ReplayFast.packedGroup 6 0x176c4858b450066007474992e880672f0c037866700f1004e02c85d90066020c03a803308ee1fcc3e180e7047a3ddc0098b6a80eb00cc02c809308ee1fcc073823d0f863ddc01980751586004e02c85d9002501d623b87f30f8608f47bb812700b21764464898d002748ac92a80a7002500ce23b87f30f86039c11e8f7700e21e4c3a3804d00b203a40198b0b15462c0c58380eb028225d2019c0e7047a11dc3f987c301d201347bb87930e8e016401988f9158e2e8c07582fd132218940c0922b18fa23fa019c0e701d20a4c076865101ce08f423b87f30f8603a47bb80590bb21ff43b087fb0f761e4c3a380f101d60bf4755898d106a261c17d82f9073a0e64915811d00ea0cd44c586bd0fc60d8401982b703f606d2078cabd1586069c4b540ed847a016423b87f30f863ddc14180ed157a2b0c0bd820281db11dc3f987fd0ec21d1c17e8e3f0c6204ac462801d0072287427f8b7281d301c423b87f30f86039c11e8f7700b2176457e8b6508ee1ff40268b6f16d648ac13d833506c63a4c4c0854f0039039e23b87f30f26013402c8fd701ce0094074801d076e03c41498ab716de03b486540f180b2024c09940e782663f6c07480591fae007407380ed8b9e01640998477009a014c0dc8ba309fe290c5b540e980b2027c0994071a1920162037d38f029101660a9823b00b203a406b804d00de0a4c53a8beb2681016609f8a03052a01c44e784770fea1fcc00e806f0c8603b402c868100722972076c1d314c103a623f864301d211dc3f98133047a049c0768c79167a1f62076c4770fe61e4c3a3841912c203ae2b684ed18ed03a612680eb000a13cc074801c81d7023411d40e988ee11fc149804d097208bc0c4817b1811039e026801d045e2be428684e51e6a27ba071c1e7110e247a06dc2a90652070a06bc4f7011901ce03982508197153c92a8181003a061c47f90390eba1d6c3d38fbf1ed61f8204fc5d9013d02d605a84070049001e0039014818f001c80940c3800e064a060c007188d02fe0038602815b001c82c40ab800e08aa053c00721d9027e00393908127001c367408f800e2522046c0072059022e00390fe810f001c6ca4083800e1a9a03fc0070ac901f6003929480e7001c7f5406b800e1a2a033c0070c81019601080230ad5018e9cc801c80b32b1c19f8a6a809f2a6c9368a2a80531664012401d9576001c0148b7f011a007470389c50526013c40f805917d22a84816405996fe00a40468b871c0e271414985a7004a168c5b18b71135a1a945c0405383020632014c01d170a190c0148b8704ea14e402984770fea273c453935f0fd2280c9184053957600a45c2801d170e09d429c841914bd00a65c2805900c600a423b87f30f86014c7bb4063970a00a402c85d10d1a08bc14185ab003a0a541098af880b3297c01480590b9e2dfa02cc007003a17643538b850d1a01645f3921f045d01660148b850cee00744a88293028900a6003805900522e14346801d00c62ec46ca85cd0cd608ba031c007003a01640148b8508ee1fcc33b86430baa1a9c14988a70fb10166014806300b2001c065801c80c72fbc02cc00719260072014c0070052007427c902d170500a60038b8508ee00a400e86cf00b22c5c57e8141162501665c181d90bb22e14328827b131248aa029c24113e500fe00387f8803b00fc5c28e07003900fe4c28abb007e04cc11e808b16c500fe00e803f08ee1fcc099823d15761d1c3e18e3f05fa04ac3178415068100fe56d899d003a13d400381330a3e08f436e83af114d00ee00383ae803b007401d8adb011a2e1c4b78abd138a168c2d38ac915ba2b3c378802480772dfc01d801d011a2e1c33b89c50b46169c1498025016200fc2e685cf009e014c32c8059132627045b28a6f00c62ec202cc01d011a2e1c1cd811f13361a944cf4053974e07144cb404f81e2283201fc34b0ade280200ec01d007700ec580401d96fa2e1400e8009170e11dc3f88fbf007e26740378963245649ec4cb403f88ee1ff43b087fb0f7613ac0ff9029066a48ac92e8bcb00de29da00ec03f0012013c34084eb0039013e6b684770fe6183c3ec8b87009e173c4d081ff179e092a027c4770ff61eec4ce81ff24ba2f2a01fc60f12de00fc561924708ee1fcc3ec85cf15b500fe4b681ff08ee273c3fe8b870ec20b4c1b28335245628fc17089cc80770c8c014c2d7170900764ce8bf5049d003e3118009045e054c3118009026608f423b87f11f7e1fcc3e187f5001e00740dc802700723fb44e985ad16ed009e5cc8f77174500760a9801d0265003e099800f003b48ac92a8013869e0402007c18516fd0026026835120da4d9c3318ad90bfa04cc4188525000e13c41d78252800f001c004810508063f7400380290d0e1a146b98085055a013c009817902e6009c6618c55001e32a2009c68500520ab400386871a1a32d40e68c4b02ea327c007c1cb1cfd002600480290d0a1862004c007001200fc0b18179001e100c1f883fd1a52009c6438d371a4234f40888012801f001c0048685001e09340288251005207a40b180f925e209cc31a8857063d003e01f8007080a003c01d884d025600fc00480070052192c3428cc308060fc41fe8d371a52348444d82ad054e03e40b9816305a232a464381d10222004c69e885701ae163c557400f8012) (ReplayFast.packedGroup 6 0x10f452a80b4810300148648013022603642e7829300bf055407340478bb2020c0538005026e04bc02a800d801a090c02340558bb2029c0418983126a1452006c0270005001e00385d900aa0ab40b9800d015223fc06c8013069a4c4c00281e702d205dc1048b53061e007402f808108b6009409981668103186422280b480ab02a41a8800d262600140c081b3014a004c06c8331052609dc02a801b803613ec23d812680ab0a4c002813304e1003698980a903ce43242ec8a41044603740848054800f003405481e72192176498980071482088c06e805581f6038c15488ff047a09bc00985d9000a015430c40078152079c107816d000e0cd406c80e901e2035c4bb806e803717642d2814517fa013c40f8078800f02a40ba80d9019202041f885a5028a001c04581b306624b8c00d408b8bb2162a003c5d9000e022c0e040c982660e947be400d8152079c864810904464c4c0b6800d02ea032410d88e11aba04fa064c5d9019100360f390c90152042411185d9001a032616780c9105e00f40d991c4801b079c05481092192088c989800d08b6086c070841f01b204248bf802502660e947ad8f791f023dfc3168d9d056e05840b580ef1d02394c08880d482db4c4c2ec83530cc60982054c5d9015200ea0b3ce510f921e641db80f0826304c40564163903e011a0acc35b0026387c00285cf01b2054e080806f028e035c3b480e882a3090c03c4005800a2e5a0a4c00503ad051e00281ea8177001405d407b800a01ea0a2c00517390506002889a827f00143ab4139800a1f3a09bc005187d04d60028c3082670014330412f800a2fda093c00503c904860028f74823f001441d411d800a054208cc0050d7d044e00292c6821f0014813410d800a269a085c00513450406002922081fb001447a40f9800a245207bc00515a903d60028b1a81e300145b640ed800a29a2075c005158903a60028b7881cf001458440d7800a2e3a063c00511dd02b6002898e811b00145654079800a28ca03ac00514e501c60028b2480df00145d24061800a2f9202ec005180d01660028bc8809f0014579404d800a25e2023c00513f500e60028a08804f00145fc40198cc60d448368ad9113e0cb401d866f0992031c0cd4013800a2e82008c2730491003e392801c801311cc00e4005807200140048c270099002601c800501ae00142ea84770fe61e9c01c8bc3000a004402c80090026003c037804f25c609fc13e802709e6065447181c9066a0d3c02384fb0a6e137400c805d0d7210448e3886900c205a44df402780e2003c002803900b211dc3f987a700de00444368047066a0cb40c3802707463ab2038c00f000a00e402c84770fe61e9c037804f04fe2f0c008886d008e0cd419681871682009a023c4770ffa1d840078811008d013e23b87fd0ec21fcc3d3800f000a004402c803900260cc419581870322065419a801d009e176c2e285c7140e18fc2048727241229c49368afc80df2f0c2a7827b0302495400e8fb111fe061c0c8887f0be624e442c85c70c7e1c9c2049231241213045e084ff16c901660048c6c809f11dc3fe8761001e1f8c023c04f164100e600280390836054a01cc00502a6398c01c800f00b2011c4d785591781016623b87fd001e00140a985d704f6011c4d78b2106c62d146014047800a054c915833504f611dc3fe87610fe23efc00780090ca6175c3f188110bb6242c49882d906be2c44023818f011900e60078abe806726640988baa804f0074149886d097e3e8c6064009804e00142ea8009049a020c09940098cca158403386ff09a2206c204846908ee1fcc3d3800f0066296400e9231001100ce332856100ce1bfc268881b08d211dc14980330b4a085a013c027000a1584332806701261bfc0468133015a24d455a4027800a11dc2b0866500ce11a4013804d052600cc37f84d724a900ce3f987a7001e007443683470979009e2b0866500ce11a423b87f30f4e003c52c801d24621bfc1ed8409001321b425e4005800a009c0a94005801200e4013800f000a26ac85187fb0f7600cc5ff8bdf0a062fec8648b1e80671764013800f000a26ac8518b45177a13b40538b42800b00cc85187f30e8e009c007803b168a1384002823d157e1b74181919b02623ea2019c00f171200cc86490a30ff61eec00780590a062fec5824059801e2dd2019c0272336009c00792132681009e01990a30fea009c27b803b010e17340048013001e0b5c11a8b0514c60a6455f4033801e00245cc40278012003c23b87f1004e3efc01c8033003a238c2798195066a495c58e4039801e2e62019c00f00722dd2013c293029248c2004c04d001214e414a804d04260022009c9f7001f004c02c800f004e00cc0998477047a1fcc3e18f77168a01c45858aff160e2c0c1a4922a8067004c29c8058804f009c009400f8026003c013c0590a720022007c00f002601642ec8453002601645bd8b910caa19a43f987c30fea1ff4019801d029204cc4c8823d06c609ec013403380b2190c0f6876b03a5003e0098059168a00cc009806f00ea204427d871712a2003a03ac01300de428c3fd87bb0fe61e9c3e18335065a061c03a8f77047a2544099407596ee2e3485b8503003a2fec97e898c80df1a3403783350dce0cb2037c81109f604ba019c01300b248ac19a88110fc6)))) (q (q (ReplayFast.packedGroup 6 0x19140138152802f014c01d400380060cac13780a5030e001405180130b9e044c322802700320a0c03780e70d061fa40ae870b0f2a17842f180eb002e2d140ac4017818e02b400c801701e204940d481ad0c92012c0fc81fd2175005e09880f0802b3dec6d1800f81163e12004c055004e001400d8009002a00dc003800f002e050406b85d30286191433d87e90f8a3cfc02e84f90cf620243dd825d030e4a2412d4017806e007400b800501d6007c0734037804e006c01c40158036009c14a85d5004e015400285d300360a540048015001e001c02e80050c8a1bfc20483bf08d2030200ac14500360024013829500aa00142e98645000e17545e1800f0cf620240e787ad006e00fc00e80790cae00540a786ac802b006c00b800500aa03d400a8abc806f00c401a8569006d00fe00d8009000a0154013800f0cf62f0c14a88b30ace013c01f8abc809f11d427c8296807f006c004800500aa009c007867b171620542e9864510121eb414a804f007e13fc2ed85c308123d8407b40178036009c00b40098526009c14a80950246002201bc03704fe281c2e4844100d9015601380ec8013017c004872f09f2017c02d8aeb027a456a01cc5d50529007e01380ed002b005419a8038802b174c323800f0cf61394341874f0fda1cdc401902117161e7c122846d007244040aa80610c920bf40fb80f305ba0e741cc812b025a189417c80550662061c00a920903aa10ac12c801f036a129c07c405584de0ca417f86b48073003c27286470cf6009c0ce832d0656061c13780050ba60914030839710061fb400a839d07320b8c810873724121ad411d842b013a16ac9d4401d804e01d4007867b0072020c00e8293000a073c0a2401d800e01640138075001e19ec04380830dfe0a4c5b2800515c6102427f85d3011a091434187db077d003e02f800700aa003c04b80c5019e0344069801d0106231a007c08300aa001c013829500ce003c038801d00ee111c61e40678f6a0cc2007c055004e0a5402d8aeb0412096c45c80370662003c53c88a080b7016c0338076804f001c049802700be0292013c027014b000c1964027830e01bc06b84ff0146009c06c801501e1028e001922a803b017c02a801c813f35440458e548133066436640618c8a068202ec10d00ba13f4030409589c6035a047c0eb01da01bc33b80b0804b0f4c012408b87aa0092040c3d7004901fe1ec802480fb0ee4012407b897211f200ec4dd003901de26f801c80e3104400e406788260072032c4cd0039017e0ca801c80b711e400e405589e60072029c4ef003901360778116807f1d1407b40198202047c01f8137260211cc03f8019027500fe0808145000a156c09b803f023e1a0407680eb048a15c43e5874f095623aa01fc4e10075006623c807c800f00fc02685d900320c2400381b6809b006400380d90cc600fc2ec809f000609e4002810f0d42004c01385db0c1a1574571817e807f00640038ae08033006454985a9214e0d4400c83570cc62a4c01f86730ac60cb433780c28033273c00c8a93000e169c0a28013000a05040269367129a3e7c19a81350242055c09c404d8032169c0a08005139e004c1ab86631526176c305860d077609bc7a68351214e0ccc56c866f1182030c0338563063e01940af80af192900fe33190310b5100ae1d28025064a000405b802b0c7a19c44a182691231006620d8018801b3b2c3398ede800f381c00380fd00ed001e703800501d6001c0768245139e00340568e07003700fc002400d9c0e217c07880eb0026173c08d801c800f273c049801880070cd4864800d0006001c0098679000a19142e7803b0a72138400d4007801a205c0068335219217645e180e701ae01bc07485030d2a032c0564003801a0cd486485d9009a2d7c0038005102e000c33e80f101d6014c02d4003800e001400683352192000c33b805502a2013a003c0130cf2009c001d0c90bb2000c02682a70556026416c800d000e000c198804d031600ea026c351001a0cd402690c9047a01540028b5b01ce035c03780f101d6016c2a7801d09fe032a02dc0e7028e0dbc05640558cee18ac097804f00e21d242a7807a809b432419a800d0226009c02a80031ab6013202acae30526006a026c01d004e044c006829300060cc40c38127023212fc51d80ea800f2b8c149833506621a0c35d81870e16013408e81ac8007001c001829d0652015413d81c721920cd400984e1004e0b6433c805f01d5015613d80271c3e004c33c800d066a432402a400384f6004c33c800d066a432470f802700060156080801a8007016c00e80030652001c2798055038d016e13d800d0972042c002801302c603aa02ac27b04ee0ca41678095001a208c9c784f30d6e028c05280d9163a076c04783a503ea231c21f84430721006e07381472201000e13b80070bb2000c00d8047853e094402d80da8037000c13d8277065200342ec82ad0146011c06c82930bb20ab405280050036004a023c35502d9000e2d2814504f6387c002826f001a0cd4864810106a2004c2e786790292000c2af8243017500361a785d9014e00740418137000a0154075867b0019001e07581e7000e0bb41798bc301c20d4486482d9066a011c08380811786176413d8129116a242c92a893900a6171c47381910c761a5c02884350fd6) (ReplayFast.packedGroup 5 0x49bc12684930796004401480170086067c0ad81610c2e004c00680370042015c473804500420a4c47d803d066a00ca01bc0150926007449a803f00e601ec01d40338082207401b85890065000e00a803f092624d4023807b000600ee126803b00ca4712001c015007e24d4249804700f618fc00e8011001e49bc1e58029008605840ad86170c16093411e82930042015c01d88e71cc2018c032817d00063e7c4d84047849a124c00a801d0022003c01f926f079600a430b807300ae011600e88ff017d00f6126801d007a011c18b4043822a009c05e92d5136d005600e801480570adc02640038056000a00dc01b012100b601680028083006c3ac40279d8e000a011c3250005007632f8002802b19d4001400f896a000a004c03f0749000600185a7000200547c240018036000c7c88fe9001e000400484af0046033420f8443088a44b47c98da30fde3dec020801d04323d7c11b8613178a171c5b5905d172900767c881df03aa007200ac0030012008c066912d1f2212bc1d8926f0029008e001800f000201a40048f91095e49bc249824d1ef63fe41418f8500520de40b2816f1ae605d40288e851cae38647668251022201246c782250131007674281611d99003e00180090b46067c30d400980063bf47c884b30012243400e8da30046003c4e58a11048a26f2007c00300363e4425984af0526341c685804309f614cc86887b70b9a009c3c9900b0b46232c00740439f26140c00389fc8047000c00d8efd001200746d18f91096624340d8800b04d600047af82c705ee001c53c8043014100760018f91095e05940b78d7302ea3a1472b8ecd02220bbc00e8f7b1c3212640df8ee080133bf47c8828300123d7c0118e19008a368c0b2816f02ea3a1472b91f31d990116135804a80470a0c6b980031b46052c364874304d612a42d18ca105ce3d4c15992e3000100260018f91004638646b982a3009606c400082c700d6168c13180e5006a0022011c00305063bf47c880450b460bcc176804f02ca05bc0ba8ff7010a3a1472b8ecd1ef6008401181111b1e098c1e586cd00023e141bc81aa809f000c7c884af009606c40008263006a0e9c004404b80063e44257801c8087140c7c9400d800619cc0068ba901163b2201fc4af000500e62598002803f3bdc1c98d7b003e01fc1e18efc806f010c5b240279376174c502401f9df23bdc0458d7a803b0e9415d8f7a80370c8c0014019849a3bdc7648f7b093e3dfa004c3cb005100162d180038012000c0038019011e0012001c0072192000a00bc0171b3a02047bc4017804a01fc6cf4013813e394a001c003002e001405180130b9e)) (q (ReplayFast.packedGroup 3 0x140c0054011802a003c00080090c2e182c1e18003007e007406f8435074a007c00889bf01664b8c13180c3017200c401a807b0026005c6cf8da1005a16bc6bf87752521005e045826b1eb9004e6ce826b1eb5004600a800f0002000c01f8009074a007c21c841f0c2e182c1e1844b057627f43518d9d1efe3d6c7bc8f810bce013403e8509141d002600a800f003a02ac00a800f0002002401440018006005401f800f003a05940ba8d7302de04540a6802701560c6c18c80bd251e4b8c56b9345005e00c401a8105020601ec0318089054a000400a803f001e0e9c04d80190036009477c40038006005401f800f003a) (q (ReplayFast.packedGroup 2 0xe40028015001e00fc1d28015001e000400486170c160f0c001803f003e002c0098011021229e400682bb1efe3d6c7c0843303aa00aa008c015001e002400884668027002c00a800f000200fc15d8d9c8017000c0008009002a003c30b801f002626fc97183c3002e004423380ff14f20a946d380a1121a) (ReplayFast.packedGroup 0 0x118007002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33882 : (runProg 6 (evenMask 217) (s33882,get4 s33882 0) p33882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h64 h76 h84 h90 h91 h93 h94 h102 h107 h114 h116 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z778,(R Z5149 u84 84),Z778,Z778⟩,⟨Z1862,(R Z5841 u114 114),Z1862,Z1862⟩,⟨Z2865,(R Z6961 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u76 Z182 76),Z4227,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1072,(R Z5284 u107 107),Z1072,Z1072⟩,⟨Z2154,Z6202,Z2154,Z2154⟩,⟨(R u62 Z3191 62),(R Z7249 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4582,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1312 u28 28),(R (R Z5600 u38 38) u102 102),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2406,(R Z6538 u28 28),Z2406,Z2406⟩,⟨Z3451,(R Z7528 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5002 u38 38) u102 102),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1692 65),(R (R Z5727 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),(R Z6808 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3668,(R Z7747 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z3903 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,(R Z5173 u84 84),Z804,Z804⟩,⟨(R u7 Z1981 7),Z5978,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z7011,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4310 u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1114,Z5312,Z1114,Z1114⟩,⟨Z2209,Z6314,Z2209,Z2209⟩,⟨(R (R Z3259 u125 125) u128 128),Z7347,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4630,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5642 u114 114),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2443,(R Z6614 u44 44),Z2443,Z2443⟩,⟨Z3505,Z7583,Z3505,Z3505⟩⟩,⟨⟨Z654,Z5032,Z654,Z654⟩,⟨(R Z1735 u38 38),(R (R Z5748 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2665,(R Z6842 u28 28),Z2665,Z2665⟩,⟨Z3719,(R Z7799 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4095,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z877,(R Z5201 u90 90),Z877,Z877⟩,⟨(R u71 Z2019 71),Z6038,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),(R Z7091 u44 44),(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4490 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5368 u38 38) u90 90) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2319,Z6382,Z2319,Z2319⟩,⟨Z3351,Z7427,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z481 76),(R Z4690 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5673 u107 107),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2485,Z6706,Z2485,Z2485⟩,⟨Z3547,(R Z7614 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z696,(R Z5066 u84 84),Z696,Z696⟩,⟨Z1788,(R Z5778 u114 114),Z1788,Z1788⟩,⟨Z2764,Z6866,Z2764,Z2764⟩,Z3775⟩⟩,⟨⟨⟨Z87,(R Z4162 u84 84),Z87,Z87⟩,⟨(R u91 Z958 91),(R (R Z5261 u38 38) u102 102),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2074,Z6122,Z2074,Z2074⟩,⟨(R u121 Z3055 121),Z7153,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4528 u38 38) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,(R Z5395 u90 90),Z1193,Z1193⟩,⟨Z2348,Z6450,Z2348,Z2348⟩,⟨Z3390,Z7471,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4926 u38 38) u102 102),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5708 u38 38) u102 102) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z6759,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3619,(R (R Z7693 u28 28) u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z725 7),(R Z5125 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1845,(R (R Z5805 u107 107) u114 114),Z1845,Z1845⟩,⟨Z2839,Z6894,Z2839,Z2839⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z785 76),(R Z5155 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1871,(R Z5855 u114 114),Z1871,Z1871⟩,⟨(R u120 Z2907 120),(R Z6972 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4267 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5288,Z1082,Z1082⟩,⟨Z2164,Z6222,Z2164,Z2164⟩,⟨(R u126 Z3207 126),Z7265,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4587,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1374 91),(R (R Z5606 u38 38) u102 102),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2411,(R Z6550 u28 28),Z2411,Z2411⟩,⟨Z3456,Z7541,Z3456,Z3456⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5006 u38 38) u102 102) u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1700 65),(R (R (R Z5732 u38 38) u102 102) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2643 116),(R Z6814 u44 44),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3691,(R Z7751 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R (R Z5181 u84 84) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),Z5994,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),Z7022,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4427 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1126 u94 94),(R (R (R Z5352 u38 38) u90 90) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2279,(R Z6334 u44 44),Z2279,Z2279⟩,⟨Z3317,Z7364,Z3317,Z3317⟩⟩,⟨⟨(R Z436 u89 89),Z4646,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u93 Z1487 93),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2451,(R Z6638 u44 44),Z2451,Z2451⟩,⟨Z3519,(R Z7590 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z675 u30 30),Z5041,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5754 u107 107),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R Z6847 u28 28),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,⟨Z3737,Z7809,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z885,(R (R Z5236 u38 38) u102 102),Z885,Z885⟩,⟨Z2024,Z6054,Z2024,Z2024⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7103 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4506,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R Z5374 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2325,Z6402,Z2325,Z2325⟩,⟨Z3357,(R Z7445 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4730,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1586 91),(R Z5679 u107 107),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2493,Z6726,Z2493,Z2493⟩,⟨Z3566,(R Z7633 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1814,Z5788,Z1814,Z1814⟩,⟨(R Z2770 u125 125),(R Z6878 u44 44),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R (R Z5266 u38 38) u102 102),Z976,Z976⟩,⟨Z2083,Z6142,Z2083,Z2083⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7166,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4535 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),(R (R Z5404 u90 90) u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2360 62),Z6474,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3422,Z7498,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z584 76),(R Z4940 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1640,(R (R Z5712 u38 38) u102 102),Z1640,Z1640⟩,⟨(R u121 Z2551 121),Z6771,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3642,Z7707,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z740 71),(R Z5133 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1849,Z5819,Z1849,Z1849⟩,⟨(R Z2848 u56 56),Z6898,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1911,Z5871,Z1911,Z1911⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6985,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4278 u90 90) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),Z5293,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2183,Z6242,Z2183,Z2183⟩,⟨(R Z3232 u64 64),Z7275,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4599 u107 107) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1386 91),(R (R Z5619 u107 107) u114 114),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2423,(R Z6566 u28 28),Z2423,Z2423⟩,⟨Z3471,(R Z7548 u44 44),Z3471,Z3471⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z5011 u38 38) u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1706,(R (R Z5737 u38 38) u102 102),Z1706,Z1706⟩,⟨(R u116 Z2647 116),Z6824,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3707,(R (R Z7759 u28 28) u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4058 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R Z5189 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),Z6003,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z7030,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4443,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),(R (R Z5357 u90 90) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2286 76),Z6354,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3323,Z7404,Z3323,Z3323⟩⟩,⟨⟨Z459,Z4654,Z459,Z459⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z5658 u38 38) u102 102),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2463,(R Z6658 u44 44),Z2463,Z2463⟩,⟨Z3527,(R Z7594 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z679,Z5047,Z679,Z679⟩,⟨Z1765,Z5764,Z1765,Z1765⟩,⟨Z2740,(R Z6852 u44 44),Z2740,Z2740⟩,⟨Z3756,Z7826,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4119,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5249 u107 107),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z2052 u38 38),Z6078,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3019 57),(R Z7124 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4515 u38 38) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5384 u90 90) u107 107) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2332,(R Z6411 u28 28),Z2332,Z2332⟩,⟨Z3375,Z7453,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5686,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R Z2503 u128 128),(R Z6738 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3606,(R Z7646 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,(R Z5794 u107 107),Z1818,Z1818⟩,⟨(R u62 Z2781 62),Z6886,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5271 u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2099 57),Z6166,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u116 Z3105 116),Z7199,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4546 u38 38) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1223 120),(R Z5414 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 Z2380 126),Z6502,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,Z7517,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4946 u90 90) u114 114),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5717 u38 38) u102 102) u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2582 u52 52),Z6785,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3649,(R Z7714 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 Z1854 116),(R Z5826 u114 114),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 Z2853 120),Z6925,(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z800,(R (R Z5164 u84 84) u107 107),Z800,Z800⟩,⟨(R Z1921 u102 102),Z5962,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6996 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z247,(R (R Z4291 u90 90) u114 114),Z247,Z247⟩,⟨(R Z1102 u30 30),(R Z5301 u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2202,Z6298,Z2202,Z2202⟩,⟨Z3255,Z7300,Z3255,Z3255⟩⟩,⟨⟨(R u1 Z398 1),(R Z4618 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z5630,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2431,Z6598,Z2431,Z2431⟩,⟨Z3498,(R Z7561 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z5023 u107 107) u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1720,(R (R (R Z5742 u38 38) u102 102) u114 114),Z1720,Z1720⟩,⟨Z2655,Z6834,Z2655,Z2655⟩,⟨Z3713,(R (R Z7765 u28 28) u44 44),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,Z4082,Z35,Z35⟩,⟨(R u65 Z853 65),(R (R (R Z5197 u38 38) u90 90) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2012 71),Z6018,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),(R Z7072 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4470 u38 38) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,Z6366,Z2295,Z2295⟩,⟨Z3328,Z7415,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z467 76),Z4670,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1563,(R Z5666 u114 114),Z1563,Z1563⟩,⟨(R (R Z2480 u44 44) u64 64),Z6678,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3533,Z7607,Z3533,Z3533⟩⟩,⟨⟨Z685,(R (R (R Z5062 u38 38) u84 84) u102 102),Z685,Z685⟩,⟨Z1773,Z5772,Z1773,Z1773⟩,⟨Z2745,Z6860,Z2745,Z2745⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4146 u38 38) u84 84) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z938 u27 27),Z5254,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2061,Z6098,Z2061,Z2061⟩,⟨(R u57 Z3030 57),Z7145,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4523 u38 38) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R Z5390 u90 90),Z1182,Z1182⟩,⟨(R Z2342 u125 125),Z6430,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3384,Z7465,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z575 76),(R Z4917 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u91 Z1598 91),Z5692,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2507,(R Z6744 u44 44),Z2507,Z2507⟩,⟨Z3613,Z7672,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,(R Z5800 u107 107),Z1831,Z1831⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6890,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3818⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4211 u38 38) u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1056,(R Z5278 u107 107),Z1056,Z1056⟩,⟨(R u121 Z2126 121),Z6186,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7223 u44 44),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4552 u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),Z5594,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2393 126),(R Z6518 u44 44),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,(R Z7524 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z592 76),Z4989,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1663 1),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6790,Z2613,Z2613⟩,⟨Z3658,(R Z7741 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z761,(R (R (R Z5143 u38 38) u84 84) u102 102),Z761,Z761⟩,⟨(R u116 Z1858 116),Z5833,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 Z2857 120),Z6940,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z779 u12 12),(R Z5150 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u116 Z1863 116),(R Z5842 u114 114),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2866,Z6963,Z2866,Z2866⟩⟩,⟨⟨(R u76 Z185 76),Z4237,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1076,Z5285,Z1076,Z1076⟩,⟨(R Z2157 u44 44),Z6206,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7250 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4583,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5601 u38 38) u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2407,(R Z6542 u28 28),Z2407,Z2407⟩,⟨Z3452,(R Z7530 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1694 65),(R (R Z5728 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2637 u52 52),Z6810,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3670,(R Z7748 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3911 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z808,(R Z5176 u84 84),Z808,Z808⟩,⟨(R u7 Z1984 7),Z5982,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),Z7017,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z287,(R Z4311 u90 90),Z287,Z287⟩,⟨Z1118,(R (R (R Z5341 u38 38) u90 90) u102 102),Z1118,Z1118⟩,⟨(R Z2210 u44 44),Z6318,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7354 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4634,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1427 91),Z5643,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2448 u107 107),Z6618,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3506,(R Z7584 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z657,Z5034,Z657,Z657⟩,⟨Z1753,(R (R Z5749 u38 38) u102 102),Z1753,Z1753⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6843 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3722,Z7800,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4100 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z879,(R Z5204 u90 90),Z879,Z879⟩,⟨(R u71 Z2021 71),Z6042,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4494,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5369 u38 38) u90 90) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2320,(R Z6386 u44 44),Z2320,Z2320⟩,⟨Z3352,(R Z7434 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z484,Z4702,Z484,Z484⟩,⟨(R u93 Z1581 93),(R (R Z5674 u107 107) u114 114),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2487,Z6713,Z2487,Z2487⟩,⟨Z3550,Z7615,Z3550,Z3550⟩⟩,⟨⟨(R Z699 u94 94),(R Z5071 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1790,Z5781,Z1790,Z1790⟩,⟨(R Z2766 u125 125),Z6868,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3776⟩⟩,⟨⟨⟨Z88,(R Z4163 u84 84),Z88,Z88⟩,⟨(R Z966 u84 84),(R (R (R Z5262 u38 38) u102 102) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u120 Z2075 120),(R Z6130 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7154 u44 44),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z334,(R (R (R Z4530 u38 38) u102 102) u114 114),Z334,Z334⟩,⟨Z1196,(R Z5396 u90 90),Z1196,Z1196⟩,⟨(R u62 Z2351 62),(R Z6454 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3413,(R Z7491 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z580 76),Z4929,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5709 u38 38) u102 102),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6760 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,(R Z7696 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z733 71),(R Z5126 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1846,(R (R Z5806 u107 107) u114 114),Z1846,Z1846⟩,⟨Z2840,Z6895,Z2840,Z2840⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3877,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z788,(R Z5156 u84 84),Z788,Z788⟩,⟨(R Z1893 u38 38),(R Z5858 u114 114),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6976,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4271 u38 38) u90 90) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5290,Z1088,Z1088⟩,⟨Z2173,Z6230,Z2173,Z2173⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7267,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4590 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1375 91),(R (R Z5607 u38 38) u102 102),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2413,(R Z6551 u28 28),Z2413,Z2413⟩,⟨Z3458,(R Z7542 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z621,(R (R Z5007 u38 38) u102 102),Z621,Z621⟩,⟨(R u65 Z1701 65),(R (R Z5733 u38 38) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2644 116),(R Z6819 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3692,(R Z7753 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3967,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R (R Z5182 u84 84) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),Z5998,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),Z7024,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4434 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1127 u94 94),(R (R Z5354 u90 90) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u76 Z2281 76),Z6338,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3318,Z7372,Z3318,Z3318⟩⟩,⟨⟨Z440,Z4647,Z440,Z440⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5655 u38 38) u102 102),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2452 u107 107),Z6642,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3521,(R Z7591 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z676 u30 30),(R Z5043 u114 114),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1762 u114 114),(R (R Z5755 u107 107) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2719,Z6848,Z2719,Z2719⟩,⟨Z3738,Z7811,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5241 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2030,(R Z6062 u28 28),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7104,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4510,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5380 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2326,Z6406,Z2326,Z2326⟩,⟨Z3359,(R Z7446 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z515 u12 12),(R Z4904 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1588,Z5680,Z1588,Z1588⟩,⟨Z2495,(R Z6727 u44 44),Z2495,Z2495⟩,⟨Z3568,Z7636,Z3568,Z3568⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1815 u107 107),(R (R Z5790 u107 107) u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2771 u125 125),(R Z6880 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R (R Z5267 u38 38) u102 102),Z982,Z982⟩,⟨(R u57 Z2086 57),Z6146,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7167 u44 44),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4537 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u56 56),(R (R Z5406 u90 90) u114 114),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2364 62),(R Z6478 u44 44),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3424,(R Z7502 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z585 76),(R (R (R Z4941 u38 38) u90 90) u102 102),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1649,(R (R Z5713 u38 38) u102 102),Z1649,Z1649⟩,⟨(R Z2556 u114 114),Z6774,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3644,(R Z7708 u44 44),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z742 71),(R Z5134 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 Z1850 116),Z5821,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2849 u56 56),Z6900,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z797 76),(R (R Z5160 u84 84) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1914,(R Z5939 u44 44),Z1914,Z1914⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6986,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4279 u90 90) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1098 u30 30),Z5294,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2185,(R Z6254 u28 28),Z2185,Z2185⟩,⟨(R Z3233 u64 64),(R Z7283 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4607 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1387 91),Z5625,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2427,Z6574,Z2427,Z2427⟩,⟨Z3472,Z7549,Z3472,Z3472⟩⟩,⟨⟨Z632,Z5013,Z632,Z632⟩,⟨Z1712,(R (R (R Z5738 u38 38) u102 102) u114 114),Z1712,Z1712⟩,⟨(R u116 Z2648 116),(R Z6829 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3708,(R Z7760 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4075,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R Z5192 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),Z6006,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2948 57),Z7048,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4462,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z5358 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2287 76),Z6358,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3324,Z7408,Z3324,Z3324⟩⟩,⟨⟨Z460,Z4658,Z460,Z460⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R Z5659 u38 38) u102 102),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6662,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3528,(R Z7596 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z680,Z5052,Z680,Z680⟩,⟨Z1767,Z5766,Z1767,Z1767⟩,⟨Z2741,Z6856,Z2741,Z2741⟩,⟨Z3757,(R Z7827 u44 44),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4126 u84 84) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z5251,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6082,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3020 57),(R Z7129 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R (R Z5386 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2334,Z6418,Z2334,Z2334⟩,⟨Z3378,Z7454,Z3378,Z3378⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z4913 u84 84),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u93 Z1594 93),(R Z5687 u114 114),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2504 u128 128),Z6740,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3609,(R Z7647 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5086 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,(R Z5795 u107 107),Z1819,Z1819⟩,⟨(R u62 Z2790 62),Z6887,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4186 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z5275,Z1046,Z1046⟩,⟨(R u121 Z2115 121),Z6174,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z3117 116),(R Z7211 u44 44),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4547 u38 38) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1224 120),(R Z5417 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u126 Z2384 126),Z6506,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,(R Z7518 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z589 76),(R Z4951 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1657 u128 128),(R (R (R Z5718 u38 38) u102 102) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2584 u52 52),Z6786,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3651,Z7715,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1855,(R Z5827 u114 114),Z1855,Z1855⟩,⟨(R u120 Z2854 120),Z6926,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z801 76),(R Z5165 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1922 u102 102),Z5966,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2934 57),Z7003,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨Z268,(R Z4306 u90 90),Z268,Z268⟩,⟨Z1103,(R Z5302 u114 114),Z1103,Z1103⟩,⟨Z2204,Z6302,Z2204,Z2204⟩,⟨Z3256,Z7301,Z3256,Z3256⟩⟩,⟨⟨(R u1 Z401 1),(R Z4619 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z5636,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2435,Z6602,Z2435,Z2435⟩,⟨Z3500,Z7565,Z3500,Z3500⟩⟩,⟨⟨Z647,Z5029,Z647,Z647⟩,⟨Z1726,(R (R Z5743 u38 38) u102 102),Z1726,Z1726⟩,⟨Z2656,(R Z6835 u44 44),Z2656,Z2656⟩,⟨Z3715,(R Z7767 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4086 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z5198 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2013 71),Z6026,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),Z7077,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4475,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5365 u38 38) u90 90) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,Z6370,Z2310,Z2310⟩,⟨Z3331,Z7416,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z470 76),Z4671,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1574 u27 27) u29 29),Z5668,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨Z2481,Z6686,Z2481,Z2481⟩,⟨Z3534,(R Z7608 u44 44),Z3534,Z3534⟩⟩,⟨⟨Z687,(R Z5063 u84 84),Z687,Z687⟩,⟨Z1779,Z5773,Z1779,Z1779⟩,⟨Z2755,Z6862,Z2755,Z2755⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4150 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z940,(R (R Z5258 u38 38) u102 102),Z940,Z940⟩,⟨(R u120 Z2062 120),Z6110,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3032 57),Z7147,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4524 u38 38) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1183,(R (R Z5391 u90 90) u114 114),Z1183,Z1183⟩,⟨(R Z2344 u125 125),(R Z6434 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3385,Z7467,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z576 76),(R Z4919 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1606,(R Z5694 u114 114),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6745,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,(R Z7689 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z720 7),(R Z5117 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5801 u107 107),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2825,(R Z6891 u28 28),Z2825,Z2825⟩,Z3820⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4215,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1058 93),(R (R Z5279 u107 107) u114 114),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2128 121),Z6190,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7224,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4554 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),Z5597,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2401,Z6522,Z2401,Z2401⟩,⟨Z3446,(R Z7525 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4991 u38 38) u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u1 Z1666 1),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2625,(R Z6796 u28 28),Z2625,Z2625⟩,⟨Z3661,(R Z7743 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z768,(R (R (R Z5146 u38 38) u84 84) u102 102),Z768,Z768⟩,⟨Z1859,Z5834,Z1859,Z1859⟩,⟨(R u120 Z2858 120),(R Z6949 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z780 u12 12),(R (R Z5151 u84 84) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u116 Z1864 116),Z5849,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2877,Z6964,Z2877,Z2877⟩⟩,⟨⟨(R Z190 u84 84),Z4247,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1077,(R Z5286 u114 114),Z1077,Z1077⟩,⟨(R Z2159 u44 44),Z6214,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3204 126),(R Z7252 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4584,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1372 91),(R (R (R Z5602 u38 38) u102 102) u114 114),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2408,(R Z6546 u28 28),Z2408,Z2408⟩,⟨Z3454,Z7534,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5004 u38 38) u102 102),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1695 65),(R (R Z5730 u38 38) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2640 116),Z6811,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3689,(R Z7749 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R Z5177 u84 84),Z811,Z811⟩,⟨(R u7 Z1986 7),Z5986,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R Z7018 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z290,Z4423,Z290,Z290⟩,⟨(R Z1123 u94 94),(R (R Z5346 u90 90) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2212 u44 44),Z6322,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7355 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4635,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z5652,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R Z2449 u107 107),Z6626,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3512,(R Z7588 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z663,(R Z5036 u114 114),Z663,Z663⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R Z5752 u38 38) u102 102),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z6844 u28 28) u44 44),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3733,Z7803,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4102,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z882,(R Z5206 u90 90),Z882,Z882⟩,⟨(R u71 Z2022 71),Z6046,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7100,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4496,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5371 u38 38) u90 90) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2321,Z6390,Z2321,Z2321⟩,⟨Z3353,Z7436,Z3353,Z3353⟩⟩,⟨⟨(R Z491 u90 90),Z4706,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1582 93),(R Z5675 u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2489,Z6723,Z2489,Z2489⟩,⟨Z3551,(R Z7623 u44 44),Z3551,Z3551⟩⟩,⟨⟨(R Z701 u94 94),(R Z5072 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1791,Z5784,Z1791,Z1791⟩,⟨(R Z2767 u125 125),(R Z6874 u44 44),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4167 u84 84) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R (R Z5263 u38 38) u102 102),Z971,Z971⟩,⟨(R u120 Z2076 120),Z6134,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7155,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4531 u38 38) u102 102) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1203,(R (R Z5397 u90 90) u114 114),Z1203,Z1203⟩,⟨(R u62 Z2354 62),Z6462,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3415,Z7496,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z581 76),(R Z4931 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5710 u38 38) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6761,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,Z7698,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 Z1847 116),(R Z5816 u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2842,Z6896,Z2842,Z2842⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z791 76),(R (R Z5157 u84 84) u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1894 u38 38),(R Z5859 u114 114),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6982 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4274 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1092,Z5291,Z1092,Z1092⟩,⟨Z2177,Z6234,Z2177,Z2177⟩,⟨Z3211,Z7273,Z3211,Z3211⟩⟩,⟨⟨Z386,(R Z4594 u107 107),Z386,Z386⟩,⟨(R u91 Z1376 91),Z5613,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2417,(R (R Z6554 u28 28) u44 44),Z2417,Z2417⟩,⟨Z3469,Z7543,Z3469,Z3469⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5008 u38 38) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1703 65),(R (R Z5734 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2645 116),Z6821,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3694,(R Z7754 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4050 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R Z5186 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1993 7),Z6001,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z7026,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4439,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1128 u94 94),(R Z5355 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u76 Z2283 76),Z6346,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3319,Z7378,Z3319,Z3319⟩⟩,⟨⟨Z450,(R Z4650 u114 114),Z450,Z450⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5656 u38 38) u102 102),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2453 u107 107),Z6650,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3524,(R Z7592 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z677 u30 30),(R Z5045 u114 114),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5759 u107 107),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2722,Z6849,Z2722,Z2722⟩,⟨Z3739,(R Z7812 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4116,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z5243,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z2035,Z6070,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7121,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4511,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5381 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2328,(R Z6409 u28 28),Z2328,Z2328⟩,⟨Z3372,(R Z7448 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4905 u84 84) u90 90),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5681 u114 114),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2498,Z6731,Z2498,Z2498⟩,⟨Z3569,(R Z7644 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z705,(R (R Z5080 u84 84) u90 90),Z705,Z705⟩,⟨(R Z1816 u107 107),(R Z5791 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2772,Z6884,Z2772,Z2772⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5268 u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2089 57),Z6150,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7192 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4539 u38 38) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1212 120),(R (R Z5407 u90 90) u114 114),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2367 62),Z6490,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3425,(R Z7512 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z586 76),(R Z4944 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5715 u38 38) u102 102),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2579,(R Z6775 u44 44),Z2579,Z2579⟩,⟨Z3645,Z7709,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z745 71),(R Z5136 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 Z1852 116),Z5822,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2850 u56 56),Z6910,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z798,(R (R Z5161 u84 84) u107 107),Z798,Z798⟩,⟨(R Z1919 u102 102),Z5954,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2920 120),(R Z6994 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4282 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1100 u30 30),Z5296,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2187,(R Z6278 u44 44),Z2187,Z2187⟩,⟨(R Z3234 u64 64),(R Z7287 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4613 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5626 u114 114),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2429,Z6582,Z2429,Z2429⟩,⟨Z3475,(R Z7557 u44 44),Z3475,Z3475⟩⟩,⟨⟨(R u93 Z635 93),Z5017,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1714,(R (R (R Z5739 u38 38) u102 102) u114 114),Z1714,Z1714⟩,⟨(R u116 Z2649 116),Z6831,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3710,(R Z7762 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4077 u38 38) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z5195 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2007 71),Z6010,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),(R Z7049 u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4466,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z5361 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2288 76),(R Z6362 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3326,Z7410,Z3326,Z3326⟩⟩,⟨⟨(R Z461 u12 12),Z4666,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1553,(R (R Z5661 u38 38) u102 102),Z1553,Z1553⟩,⟨(R (R Z2477 u44 44) u64 64),Z6670,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3530,Z7602,Z3530,Z3530⟩⟩,⟨⟨Z682,Z5056,Z682,Z682⟩,⟨Z1768,Z5767,Z1768,Z1768⟩,⟨Z2743,Z6858,Z2743,Z2743⟩,⟨Z3758,(R Z7843 u44 44),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4127 u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5252 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6086 u44 44),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3021 57),(R Z7130 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R Z5388 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2336,Z6422,Z2336,Z2336⟩,⟨Z3380,Z7461,Z3380,Z3380⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4914 u84 84),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u93 Z1595 93),Z5688,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2505 u128 128),Z6741,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3610,(R Z7649 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5087 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,(R (R Z5796 u107 107) u114 114),Z1822,Z1822⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6888,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3806⟩⟩,⟨⟨⟨Z141,(R Z4187 u84 84),Z141,Z141⟩,⟨(R u93 Z1051 93),Z5276,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2117 121),Z6178,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u128 128),(R Z7217 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4548 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1228 120),(R (R Z5587 u38 38) u102 102),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u126 Z2386 126),Z6510,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,Z7519,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4980 u38 38) u102 102),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R (R Z5719 u38 38) u102 102) u107 107) u114 114),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2585,Z6788,Z2585,Z2585⟩,⟨Z3653,(R Z7723 u44 44),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 Z1856 116),Z5828,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 Z2855 120),(R Z6936 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z802 76),(R Z5170 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1923,Z5970,Z1923,Z1923⟩,⟨(R u57 Z2935 57),Z7004,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4307 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1105,Z5308,Z1105,Z1105⟩,⟨Z2207,Z6306,Z2207,Z2207⟩,⟨Z3257,(R Z7322 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z402 1),Z4623,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1392 91),Z5637,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2437,Z6606,Z2437,Z2437⟩,⟨Z3501,(R Z7568 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z652,(R Z5030 u114 114),Z652,Z652⟩,⟨Z1732,(R (R Z5745 u38 38) u102 102),Z1732,Z1732⟩,⟨Z2658,(R Z6840 u28 28),Z2658,Z2658⟩,⟨Z3716,Z7769,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4093,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R (R Z5199 u90 90) u107 107),Z864,Z864⟩,⟨(R u71 Z2016 71),Z6030,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),Z7079,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4478 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5366 u38 38) u90 90) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2316,Z6374,Z2316,Z2316⟩,⟨Z3333,Z7420,Z3333,Z3333⟩⟩,⟨⟨Z473,(R Z4674 u114 114),Z473,Z473⟩,⟨(R Z1577 u29 29),Z5670,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2482,(R Z6690 u44 44),Z2482,Z2482⟩,⟨Z3545,Z7609,Z3545,Z3545⟩⟩,⟨⟨Z689,(R (R Z5064 u84 84) u107 107),Z689,Z689⟩,⟨Z1782,(R Z5775 u114 114),Z1782,Z1782⟩,⟨Z2757,Z6864,Z2757,Z2757⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4154 u84 84) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z942 u27 27),(R (R (R Z5259 u38 38) u102 102) u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u120 Z2064 120),Z6114,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3045 121),(R Z7148 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4526 u38 38) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1184,(R Z5392 u90 90),Z1184,Z1184⟩,⟨(R Z2345 u125 125),Z6438,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3386,Z7469,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z577 76),(R Z4920 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1614,(R Z5696 u114 114),Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z6756,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,(R Z7690 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5121 u84 84) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5802 u107 107) u114 114),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2836,Z6892,Z2836,Z2836⟩,Z3821⟩⟩,⟨⟨⟨Z164,(R Z4219 u107 107),Z164,Z164⟩,⟨(R u93 Z1064 93),(R Z5281 u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2131 u107 107),(R Z6194 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3181 62),Z7241,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4555 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5598 u38 38) u102 102),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2402,Z6530,Z2402,Z2402⟩,⟨Z3447,(R Z7526 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z594 76),(R Z4996 u114 114),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u1 Z1672 1),(R (R Z5725 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,Z6799,Z2629,Z2629⟩,⟨Z3663,(R (R Z7744 u28 28) u44 44),Z3663,Z3663⟩⟩,⟨⟨Z772,(R (R (R Z5147 u38 38) u84 84) u102 102),Z772,Z772⟩,⟨(R u116 Z1860 116),Z5837,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 Z2859 120),Z6954,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z783 u12 12),(R Z5152 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1866,Z5852,Z1866,Z1866⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6966,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z194,(R Z4266 u90 90),Z194,Z194⟩,⟨Z1079,Z5287,Z1079,Z1079⟩,⟨Z2161,(R Z6218 u44 44),Z2161,Z2161⟩,⟨(R u126 Z3205 126),(R (R Z7253 u28 28) u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4586,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1373 91),(R (R Z5604 u38 38) u102 102),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2409,(R Z6549 u28 28),Z2409,Z2409⟩,⟨Z3455,Z7536,Z3455,Z3455⟩⟩,⟨⟨Z599,(R (R Z5005 u38 38) u102 102),Z599,Z599⟩,⟨(R u65 Z1698 65),(R (R Z5731 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2642 116),Z6813,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3690,(R (R Z7750 u28 28) u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3931 u38 38) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R (R Z5178 u84 84) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),(R Z5990 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),Z7019,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z294,(R (R Z4426 u38 38) u102 102),Z294,Z294⟩,⟨(R Z1124 u94 94),(R Z5350 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2213 u44 44),Z6330,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3263 u125 125),(R Z7356 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4643,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1439 76),(R (R Z5653 u38 38) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2450 u107 107),Z6634,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3517,(R Z7589 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z667,Z5040,Z667,Z667⟩,⟨(R Z1760 u102 102),(R Z5753 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6845 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3735,(R Z7808 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4106,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z884,(R Z5207 u90 90),Z884,Z884⟩,⟨(R u71 Z2023 71),Z6050,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7102,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4498,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5372 u38 38) u90 90) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2323,Z6398,Z2323,Z2323⟩,⟨Z3355,Z7437,Z3355,Z3355⟩⟩,⟨⟨Z493,Z4715,Z493,Z493⟩,⟨(R u93 Z1583 93),(R Z5676 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2491,Z6724,Z2491,Z2491⟩,⟨Z3564,(R Z7627 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5075 u84 84) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1813 u107 107),Z5785,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2769 u125 125),Z6877,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4168 u84 84) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R (R Z5264 u38 38) u102 102),Z973,Z973⟩,⟨(R Z2078 u102 102),Z6138,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3071,(R Z7163 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4532 u38 38) u102 102) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1205 u56 56),(R Z5401 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 Z2358 62),Z6466,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3417,(R Z7497 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z582 76),Z4935,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1637,(R (R (R Z5711 u38 38) u102 102) u114 114),Z1637,Z1637⟩,⟨(R u121 Z2550 121),(R Z6769 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3635,Z7705,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5132 u84 84) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1848,(R Z5817 u114 114),Z1848,Z1848⟩,⟨Z2843,(R Z6897 u44 44),Z2843,Z2843⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),(R (R Z5158 u84 84) u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1897,(R Z5862 u114 114),Z1897,Z1897⟩,⟨(R u120 Z2914 120),Z6984,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1095,(R Z5292 u114 114),Z1095,Z1095⟩,⟨Z2180,Z6238,Z2180,Z2180⟩,⟨Z3231,(R Z7274 u44 44),Z3231,Z3231⟩⟩,⟨⟨Z387,(R Z4595 u107 107),Z387,Z387⟩,⟨(R u91 Z1384 91),Z5615,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2420,(R Z6558 u28 28),Z2420,Z2420⟩,⟨Z3470,Z7547,Z3470,Z3470⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z5010 u38 38) u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1704 65),(R (R Z5736 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2646 116),Z6822,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3696,(R Z7758 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4054,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z827 1),(R Z5188 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1995 7),Z6002,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z7028,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4442,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1129,(R Z5356 u90 90),Z1129,Z1129⟩,⟨(R u76 Z2284 76),Z6350,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3321,Z7402,Z3321,Z3321⟩⟩,⟨⟨Z457,(R Z4651 u114 114),Z457,Z457⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5657 u38 38) u102 102) u114 114),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2454,Z6654,Z2454,Z2454⟩,⟨Z3525,(R (R Z7593 u28 28) u44 44),Z3525,Z3525⟩⟩,⟨⟨(R Z678 u30 30),(R Z5046 u114 114),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1764 u102 102) u114 114),Z5761,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2735,Z6851,Z2735,Z2735⟩,⟨Z3741,(R Z7823 u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4118,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5247 u38 38) u102 102),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z2048,Z6074,Z2048,Z2048⟩,⟨Z3018,Z7123,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4514 u38 38) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R (R Z5382 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2330,(R Z6410 u28 28),Z2330,Z2330⟩,⟨Z3373,(R Z7450 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z519 u27 27),(R Z4909 u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5683,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R Z2501 u128 128),Z6733,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3570,(R Z7645 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5081 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1817 u107 107),(R Z5792 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2777 62),Z6885,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4183 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z5269,Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R Z6154 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7195,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4545 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1217 120),(R Z5413 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u126 Z2377 126),(R Z6494 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,Z7514,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z587 76),(R Z4945 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5716 u38 38) u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2581 u52 52),(R Z6783 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3647,Z7713,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1853,(R Z5824 u114 114),Z1853,Z1853⟩,⟨(R u120 Z2852 120),(R Z6922 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z799,(R (R Z5163 u84 84) u107 107),Z799,Z799⟩,⟨(R Z1920 u102 102),Z5958,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6995 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1101 u30 30),Z5297,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2188,Z6294,Z2188,Z2188⟩,⟨Z3254,(R Z7297 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u1 Z396 1),(R Z4614 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z5628,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2430,(R Z6586 u44 44),Z2430,Z2430⟩,⟨Z3489,Z7560,Z3489,Z3489⟩⟩,⟨⟨(R u93 Z641 93),(R Z5021 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1715,(R (R (R Z5741 u38 38) u102 102) u114 114),Z1715,Z1715⟩,⟨Z2651,Z6832,Z2651,Z2651⟩,⟨Z3712,(R (R Z7763 u28 28) u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4079 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z5196 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2010 71),(R Z6014 u44 44),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),(R Z7058 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4467,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5363 u38 38) u90 90) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2289 u107 107),(R Z6363 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3327,(R Z7413 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z462 u12 12),Z4667,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1562,(R (R Z5662 u38 38) u102 102),Z1562,Z1562⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6674 u44 44),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3531,Z7605,Z3531,Z3531⟩⟩,⟨⟨Z683,(R Z5060 u84 84),Z683,Z683⟩,⟨Z1770,(R Z5768 u114 114),Z1770,Z1770⟩,⟨Z2744,(R Z6859 u44 44),Z2744,Z2744⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4142 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,Z5253,Z924,Z924⟩,⟨(R Z2055 u56 56),Z6090,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3029 57),(R Z7132 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4522 u38 38) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R (R Z5389 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2339,Z6426,Z2339,Z2339⟩,⟨Z3382,Z7463,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4915 u84 84) u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1597 91),Z5689,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2506 u128 128),Z6743,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3611,Z7668,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z716 7),(R Z5115 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,(R Z5798 u107 107),Z1825,Z1825⟩,⟨(R u126 Z2807 126),Z6889,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3808⟩⟩,⟨⟨⟨Z160,(R Z4191 u90 90),Z160,Z160⟩,⟨(R u93 Z1054 93),(R Z5277 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2119 121),Z6182,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7220,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4551 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),Z5593,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2390 126),Z6514,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,(R Z7523 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z591 76),Z4987,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1659,(R (R (R Z5721 u38 38) u102 102) u107 107),Z1659,Z1659⟩,⟨(R Z2586 u52 52),(R Z6789 u44 44),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3656,(R Z7734 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z758,(R (R (R (R Z5142 u38 38) u84 84) u102 102) u114 114),Z758,Z758⟩,⟨Z1857,Z5830,Z1857,Z1857⟩,⟨(R u120 Z2856 120),Z6939,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3899,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z803 76),(R (R Z5172 u84 84) u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1977,Z5974,Z1977,Z1977⟩,⟨(R u57 Z2938 57),Z7009,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4308 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1108,Z5309,Z1108,Z1108⟩,⟨Z2208,(R Z6310 u28 28),Z2208,Z2208⟩,⟨(R (R Z3258 u125 125) u128 128),Z7337,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4628 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5639 u114 114),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2441,Z6610,Z2441,Z2441⟩,⟨Z3503,(R Z7578 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z653,Z5031,Z653,Z653⟩,⟨(R Z1734 u38 38),(R (R Z5746 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2659,(R Z6841 u28 28),Z2659,Z2659⟩,⟨Z3718,Z7777,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4094,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z875,(R Z5200 u90 90),Z875,Z875⟩,⟨(R u71 Z2018 71),Z6034,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z7090,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4487,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5367 u38 38) u90 90) u102 102) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2318,Z6378,Z2318,Z2318⟩,⟨Z3341,(R Z7424 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z479 76),(R Z4687 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1578 u27 27),(R Z5672 u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2484,(R Z6698 u44 44),Z2484,Z2484⟩,⟨Z3546,Z7613,Z3546,Z3546⟩⟩,⟨⟨Z693,(R Z5065 u84 84),Z693,Z693⟩,⟨Z1787,(R Z5777 u114 114),Z1787,Z1787⟩,⟨Z2761,(R Z6865 u44 44),Z2761,Z2761⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4158 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z943 u27 27),(R (R Z5260 u38 38) u102 102),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u120 Z2073 120),Z6118,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7149,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4527 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1187,(R Z5393 u90 90),Z1187,Z1187⟩,⟨(R Z2346 u125 125),Z6446,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3388,(R Z7470 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z578 76),(R Z4921 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5703,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6757,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z7692 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z723 7),(R Z5122 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5803 u107 107) u114 114),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2838,Z6893,Z2838,Z2838⟩,Z3822⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4222,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1067 93),(R Z5283 u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2136,Z6198,Z2136,Z2136⟩,⟨(R u62 Z3182 62),(R Z7244 u44 44),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4570,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5599 u38 38) u102 102) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2404,(R Z6534 u28 28),Z2404,Z2404⟩,⟨Z3449,(R (R Z7527 u28 28) u44 44),Z3449,Z3449⟩⟩,⟨⟨(R u76 Z595 76),Z4998,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1689 65),(R (R (R Z5726 u38 38) u102 102) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z6801,Z2632,Z2632⟩,⟨Z3665,(R Z7745 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z774,(R (R Z5148 u84 84) u107 107),Z774,Z774⟩,⟨(R u116 Z1861 116),(R Z5839 u114 114),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 Z2860 120),(R Z6955 u44 44),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33882 ok33882)
