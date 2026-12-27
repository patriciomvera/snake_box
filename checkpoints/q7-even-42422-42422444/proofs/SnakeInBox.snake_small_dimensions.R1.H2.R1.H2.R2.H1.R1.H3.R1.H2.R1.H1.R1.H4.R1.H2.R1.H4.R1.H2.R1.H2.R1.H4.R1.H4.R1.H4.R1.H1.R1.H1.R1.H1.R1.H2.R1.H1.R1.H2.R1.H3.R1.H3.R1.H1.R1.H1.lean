import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s15714 : Store4 := (node (node (node (node (node (lf 155653) (lf 12550824083) (lf 1630363545496207434) (lf 7822320309438543102010)) (node (lf 9731940489) (lf 1646787) (lf 7986733119) (lf 1130488177992351752)) (node (lf 981886983952621714) (lf 6107603027) (lf 3375445) (lf 16845045792)) (node (lf 3959791659) (lf 14832804045) (lf 116558433779736) (lf 8781442895090918227990))) (node (node (lf 4630683653) (lf 104465551376534) (lf 909391) (lf 119860189937736)) (node (lf 1220629) (lf 127557309112456) (lf 3383707) (lf 1130500272888872972)) (node (lf 6375596059) (lf 12544200349672429731908) (lf 3391845) (lf 1130514568553513002)) (node (lf 97318390292645) (lf 53332287299617) (lf 119859653066816) (lf 8781560002974881234992))) (node (node (lf 109960827576452) (lf 1564735) (lf 2056371) (lf 9150593979034708475980)) (node (lf 10268893331) (lf 1062970472298815690) (lf 3277079) (lf 1130488178931875862)) (node (lf 10625756967207516225552) (lf 53332287332377) (lf 3449251) (lf 1130517868430622782)) (node (lf 4228243495) (lf 15504007363) (lf 2031736) (lf 1071984262045827160))) (node (node (lf 1433745) (lf 175926222913568) (lf 141303956185273) (lf 123159932829786)) (node (lf 101715094446217) (lf 16040714443) (lf 3309873) (lf 1130500273828397082)) (node (lf 6778363941) (lf 9224371956933029675210) (lf 3506559) (lf 74772696530952)) (node (lf 11215908654132681342992) (lf 16040911015) (lf 8486457131592242069548) (lf 11215908654132681342992)))) (node (node (node (lf 1204357) (lf 20669825044) (lf 893029) (lf 8265123232001670463546)) (node (lf 14026940553) (lf 1892547) (lf 210014640521278) (lf 1130496974085505032)) (node (lf 14832279693) (lf 14295916691) (lf 3490133) (lf 1130525563267301412)) (node (lf 102816082649251) (lf 6510338139) (lf 9150566928849641881624) (lf 1071953475719790624))) (node (node (lf 11074084997) (lf 136902151184537) (lf 131407076245678) (lf 9150593976835685220424)) (node (lf 14295408787) (lf 981897982156300482) (lf 3178765) (lf 1130534357749841932)) (node (lf 10671579287) (lf 12544200349672429617172) (lf 3539301) (lf 1130534359763107882)) (node (lf 1062946280693907620) (lf 12986944727638820388896) (lf 1638472) (lf 111063023157322))) (node (node (lf 1207006482650996740) (lf 12953575611) (lf 1126034062429536434) (lf 136353133035596)) (node (lf 1302679) (lf 5436465227) (lf 3195163) (lf 1130500273559961622)) (node (lf 2886000675) (lf 66526963769417) (lf 3219847) (lf 1130534361105285182)) (node (lf 11879702695) (lf 13134568226422340206628) (lf 7822320301741961707564) (lf 11879702695))) (node (node (lf 1695919) (lf 106115624272048) (lf 2056411) (lf 126458467762266)) (node (lf 101165338640520) (lf 1712209) (lf 3473717) (lf 1130517866014703642)) (node (lf 125355869642914) (lf 6510321755) (lf 94568200896536) (lf 76971720081420)) (node (lf 106114751766673) (lf 66527500755017) (lf 8412697176895033917484) (lf 106114751766673)))) (node (node (node (lf 1597587) (lf 12819308711) (lf 7315693613) (lf 9150566950839874437184)) (node (lf 1812111379) (lf 57729796874309) (lf 17248821441) (lf 1130514566271811592)) (node (lf 14765162636) (lf 14698569923) (lf 3440987) (lf 1130507971215212582)) (node (lf 102266259726498) (lf 15101321423) (lf 125354526933016) (lf 90165859614756))) (node (node (lf 738671712145571973) (lf 1414164371814629418) (lf 811091) (lf 116561923440716)) (node (lf 14295408773) (lf 1679437) (lf 3211535) (lf 1130496974890811412)) (node (lf 14966579351) (lf 1098999269653364884) (lf 3285391) (lf 1130517867491098672)) (node (lf 1433647) (lf 140752589668560) (lf 123159530176596) (lf 127550328864836))) (node (node (lf 11610988677) (lf 12953575583) (lf 991351) (lf 9150566961834990714964)) (node (lf 18143619768329) (lf 7449731147) (lf 3277089) (lf 1130517865746268182)) (node (lf 15235063971) (lf 52233044189259) (lf 3441021) (lf 138002265997386)) (node (lf 12819226795) (lf 1099005867797004452) (lf 7822338316140471222316) (lf 12819226795))) (node (node (lf 2214731789) (lf 5033730115) (lf 2105595) (lf 126458870415456)) (node (lf 1270046982769172498) (lf 123709085556937) (lf 3350935) (lf 137999715434528)) (node (lf 161631296610338) (lf 6510321741) (lf 7822320290746845429784) (lf 81369766297620)) (node (lf 105564995960976) (lf 136904835915977) (lf 9150593961442522431532) (lf 105564995960976)))) (node (node (node (lf 1409359877) (lf 104465954128038) (lf 15906480301) (lf 8265096218100487585864)) (node (lf 10403111059) (lf 57729796874249) (lf 3252619) (lf 1130534357481406472)) (node (lf 4228128799) (lf 51133264076869) (lf 3408225) (lf 1130534359494672422)) (node (lf 59926672416811) (lf 1008928926708908190) (lf 119858310889516) (lf 1044928579018358826))) (node (node (lf 1188989885118226436) (lf 1126004372998078634) (lf 2056437) (lf 119860458373196)) (node (lf 1252017190694215698) (lf 100344827939109294114947140) (lf 3178773) (lf 1130514567077117972)) (node (lf 35736342700049) (lf 1826967) (lf 3252619) (lf 138001461477438)) (node (lf 7449485359) (lf 843875) (lf 126458870415456) (lf 1071967769371279434))) (node (node (lf 253969) (lf 1581121) (lf 1693419988264484952) (lf 125358553464916)) (node (lf 48930482233353) (lf 14966989007) (lf 3309863) (lf 137999044313114)) (node (lf 12013887651) (lf 12765570287955625000986) (lf 3359103) (lf 1130534362313244752)) (node (lf 16040583343) (lf 61029942616103) (lf 9150503889449974857772) (lf 16040583343))) (node (node (lf 5435957257) (lf 46734412161093) (lf 2105581) (lf 136354877866086)) (node (lf 12550660251) (lf 941365585509941392) (lf 3195205) (lf 16845832224)) (node (lf 15503515811) (lf 1810651) (lf 112160387203096) (lf 82467935748118)) (node (lf 1532083) (lf 7449976907) (lf 136350985551916) (lf 1532083))))) (node (node (node (node (lf 286725) (lf 20669939748) (lf 1630363545496207402) (lf 8265042167208377647162)) (node (lf 11879456909) (lf 1695945) (lf 7449862207) (lf 137997836353544)) (node (lf 10403094669) (lf 1745107) (lf 3391829) (lf 138003608223776)) (node (lf 3959808043) (lf 1810645) (lf 9150539907251877609496) (lf 855766397136388118))) (node (node (lf 4630814725) (lf 12953526425) (lf 16040902862) (lf 9150566955237920948296)) (node (lf 5704458261) (lf 1663051) (lf 3178761) (lf 1130507969470382092)) (node (lf 4228112407) (lf 12544200349672429731860) (lf 3424613) (lf 1130517867088445482)) (node (lf 97318390292621) (lf 12986944728738600517712) (lf 1572928) (lf 1044931877553242160))) (node (node (lf 109961364504713) (lf 4362592315) (lf 1859795) (lf 125358016593996)) (node (lf 10671562903) (lf 1062970472097464460) (lf 3293463) (lf 137998775877654)) (node (lf 87046201075363972919787536) (lf 66526426865737) (lf 3473785) (lf 138001460691006)) (node (lf 7449468967) (lf 15504007331) (lf 7084387488397454164012) (lf 7449468967))) (node (node (lf 1695889) (lf 106115691389105) (lf 140754200461544) (lf 9150593986731289870426)) (node (lf 828746454143238280) (lf 1827023) (lf 3375413) (lf 138001058578458)) (node (lf 125905692565667) (lf 9224371956933029675162) (lf 1245208) (lf 101164197281800)) (node (lf 1369121227842879504) (lf 1071984270166999206) (lf 116559775957036) (lf 1369121227842879504)))) (node (node (node (lf 1335429) (lf 12819308723) (lf 893005) (lf 112163071557696)) (node (lf 14027202705) (lf 1892559) (lf 210014103650366) (lf 1130500272620437512)) (node (lf 14765211796) (lf 1794259) (lf 3539285) (lf 1130534359360454692)) (node (lf 95669055742114) (lf 6376087631) (lf 8486511163792654336024) (lf 12348751904))) (node (node (lf 10000375941) (lf 136352328261784) (lf 974947) (lf 136352864600136)) (node (lf 10268876933) (lf 113263389532354) (lf 3244301) (lf 1130485979774369812)) (node (lf 12819095707) (lf 134155184283858) (lf 3359083) (lf 138001058758704)) (node (lf 1062946280693907596) (lf 123709958095056) (lf 119860458373196) (lf 130854232637528))) (node (node (lf 9887797121270329483268) (lf 106115691405487) (lf 2040053) (lf 8265123246295321624660)) (node (lf 1253401) (lf 6376005711) (lf 3244315) (lf 138001058545686)) (node (lf 11208532131) (lf 53332287234073) (lf 3375485) (lf 138002265882692)) (node (lf 12819243183) (lf 13134568224772871192612) (lf 8043681230626878980140) (lf 12819243183))) (node (node (lf 113261375897744) (lf 140750441922744) (lf 2056379) (lf 9150621008329054142554)) (node (lf 101165338624136) (lf 53331750395977) (lf 3522869) (lf 137999044771866)) (node (lf 125355399856260) (lf 6241869909) (lf 102264782405656) (lf 675621310113693716)) (node (lf 864788446912544912) (lf 66527500738633) (lf 119858310889516) (lf 864788446912544912)))) (node (node (node (lf 1597603) (lf 12819308695) (lf 7315497005) (lf 125357211287616)) (node (lf 1812127763) (lf 57730333745221) (lf 141303889002688) (lf 1130517864806744072)) (node (lf 1302559) (lf 14698569875) (lf 3490139) (lf 1130514568285077542)) (node (lf 1417261) (lf 15101321375) (lf 102266124582956) (lf 1044925280483475492))) (node (node (lf 1122313) (lf 1414164371814629402) (lf 811059) (lf 9150539935839179931724)) (node (lf 954846693886673028) (lf 44535388921925) (lf 3244303) (lf 1130500273425743892)) (node (lf 14966841503) (lf 134155184283796) (lf 3482023) (lf 138000521166896)) (node (lf 3288719403) (lf 140752589652176) (lf 126458065109076) (lf 130849266401348))) (node (node (lf 13758472325) (lf 12819325103) (lf 8121147495) (lf 8486511196778003169364)) (node (lf 48930482233367) (lf 7449862223) (lf 3162407) (lf 137998776336406)) (node (lf 11476983971) (lf 52232909905995) (lf 3473789) (lf 1130525565817438282)) (node (lf 16040452267) (lf 1099008066820260004) (lf 8265060173910305767468) (lf 16040452267))) (node (node (lf 5435957261) (lf 1663171) (lf 2056429) (lf 9150621011627589025888)) (node (lf 1270064574955216914) (lf 123709085556881) (lf 3408193) (lf 137999849668640)) (node (lf 1324114368627269666) (lf 6241820749) (lf 8265042148516679974936) (lf 101165002588180)) (node (lf 105564995944592) (lf 136904835899593) (lf 125355869110316) (lf 105564995944592)))) (node (node (node (lf 2483101701) (lf 104465954128022) (lf 130307430383788) (lf 116561655005256)) (node (lf 12013756563) (lf 14027399305) (lf 3285391) (lf 1130488178260787212)) (node (lf 6375612447) (lf 51133264076821) (lf 3440993) (lf 1130500274902138922)) (node (lf 24741897609229) (lf 1843297) (lf 123156845821996) (lf 1071950177185234986))) (node (node (lf 110511187370117) (lf 1126004372998078618) (lf 2007267) (lf 9150566957436944203852)) (node (lf 152833727062034) (lf 100344827939107644646129676) (lf 3162391) (lf 137998642118676)) (node (lf 53330676293657) (lf 14899888278) (lf 3375481) (lf 138003608961118)) (node (lf 3154468903) (lf 15504023779) (lf 1835104) (lf 1044949469739286608))) (node (node (lf 385055) (lf 35738356162593) (lf 206716307161192) (lf 126458065109076)) (node (lf 10330573015638421454868) (lf 16040730831) (lf 3457325) (lf 1130493676758532122)) (node (lf 15235113123) (lf 12765570287955624935450) (lf 3383707) (lf 138004682096728)) (node (lf 8781505959783715651750) (lf 128108608643239) (lf 8043735273822407524396) (lf 8781505959783715651750))) (node (node (lf 3288604689) (lf 55531042054213) (lf 2105565) (lf 1130480481410842632)) (node (lf 12550627475) (lf 1008921229322190992) (lf 3490125) (lf 138001460477984)) (node (lf 126455515504802) (lf 15101305045) (lf 8265096191712208519192) (lf 82469277925398)) (node (lf 1466531) (lf 7315480619) (lf 8043645209526441345082) (lf 1466531))))) (node (node (node (node (lf 286739) (lf 20669939732) (lf 1630362445313294378) (lf 112162668904506)) (node (lf 14026940557) (lf 15503843529) (lf 210014640652382) (lf 1130493675550572552)) (node (lf 14832328853) (lf 14698586323) (lf 3424597) (lf 138004682096672)) (node (lf 3959775267) (lf 1810637) (lf 8412697165899917639704) (lf 855766398478565398))) (node (node (lf 9463472261) (lf 16711688377) (lf 16040902830) (lf 8486511190180933402696)) (node (lf 10182981044251920580612) (lf 6107537483) (lf 3211529) (lf 1130514566540247052)) (node (lf 6375596055) (lf 12544182333624451366932) (lf 3457381) (lf 138000118513706)) (node (lf 95119232770189) (lf 12986944728738600517664) (lf 116561655005256) (lf 1071953475720118320))) (node (node (lf 1155085) (lf 4362592303) (lf 1859763) (lf 126457528238156)) (node (lf 1253527) (lf 1062970472298815628) (lf 3326231) (lf 1130494776001740822)) (node (lf 1335331) (lf 48933972287513) (lf 3506553) (lf 1130525565012131902)) (node (lf 7449600047) (lf 1876069) (lf 8043645201829859950636) (lf 7449600047))) (node (node (lf 1433759) (lf 141300197744817) (lf 140754200461496) (lf 8486529214475047567450)) (node (lf 84122707067016) (lf 1958095) (lf 3391797) (lf 1130507970409906202)) (node (lf 125905692565637) (lf 9224362949183415074970) (lf 7822194189957278826520) (lf 828755799320117260)) (node (lf 1369129474381430800) (lf 1908841) (lf 9150539918246993887276) (lf 1369129474381430800)))) (node (node (node (lf 1597573) (lf 12416606375) (lf 892973) (lf 116561118134336)) (node (lf 1204243) (lf 126457663258818) (lf 17249018081) (lf 138001058430984)) (node (lf 14765211788) (lf 1728707) (lf 3359067) (lf 1130496976098770982)) (node (lf 102266259734699) (lf 12913153249393756454942) (lf 123155503644696) (lf 828755800930730020))) (node (node (lf 11074117765) (lf 34638576115755) (lf 974931) (lf 8043735291414593568844)) (node (lf 14295441557) (lf 119860593524939) (lf 3260685) (lf 137998641659924)) (node (lf 14966579355) (lf 1098999269653364884) (lf 3391851) (lf 1130507971886301232)) (node (lf 1062944631225090188) (lf 140752589668572) (lf 1671244) (lf 1071961172301512766))) (node (node (lf 11611021453) (lf 106115691405471) (lf 2007269) (lf 8412697198885266473044)) (node (lf 18143619768341) (lf 7449747535) (lf 3178785) (lf 1130507970141470742)) (node (lf 11476967587) (lf 66526963769369) (lf 3391869) (lf 138004682096708)) (node (lf 16040468655) (lf 1099008067021611234) (lf 8265042159511796252716) (lf 16040468655))) (node (node (lf 1187857) (lf 140750441922736) (lf 893021) (lf 136354072559706)) (node (lf 1269787) (lf 12396576851988690042896) (lf 3359035) (lf 1130525562596212762)) (node (lf 125355869642884) (lf 6241869901) (lf 8043645190834743672856) (lf 6493929535256949604372)) (node (lf 105564995961004) (lf 136904835916005) (lf 9150566939844758159404) (lf 105564995961004)))) (node (node (node (lf 106663500726404) (lf 12416508055) (lf 15906676941) (lf 7822338331533634011208)) (node (lf 10403094675) (lf 48933166948361) (lf 3187075) (lf 137997836812296)) (node (lf 2214846491) (lf 1744981) (lf 3277151) (lf 137999850078246)) (node (lf 26941055131685) (lf 14967070927) (lf 112161729380396) (lf 101166210547750))) (node (node (lf 1188963496839159812) (lf 1414164371814563866) (lf 679987) (lf 8265123241897275113548)) (node (lf 1237015) (lf 44535388921869) (lf 3260687) (lf 138001058529300)) (node (lf 999903581552459926) (lf 1827027) (lf 3359091) (lf 1130525564072607792)) (node (lf 3288719399) (lf 6913040483) (lf 1736788) (lf 8781587038866296668234))) (node (node (lf 13758734477) (lf 12819325087) (lf 974951) (lf 123159530176596)) (node (lf 48929945346057) (lf 14027448523) (lf 3227943) (lf 1130525562327777302)) (node (lf 12013854883) (lf 52232909840411) (lf 3506557) (lf 1130534361910591562)) (node (lf 12819226791) (lf 1099008067021611172) (lf 8412634126500250615852) (lf 12819226791))) (node (node (lf 2214731785) (lf 1728707) (lf 2056413) (lf 136354475212896)) (node (lf 1270064576834289691) (lf 123709085524113) (lf 3440961) (lf 138000118136864)) (node (lf 161635054764071) (lf 15101305051) (lf 9150485864056349065240) (lf 8781587009179482718228)) (node (lf 1466419) (lf 136355080093896) (lf 126455380754476) (lf 1466419)))) (node (node (node (lf 4630585349) (lf 101167016493206) (lf 1957999) (lf 9150539933640156676168)) (node (lf 14161240211) (lf 15638012041) (lf 3318163) (lf 137998104789004)) (node (lf 2080595991) (lf 48933972254741) (lf 3490145) (lf 138001058709546)) (node (lf 26941055082509) (lf 53332690018337) (lf 1409068) (lf 8781505959779352690736))) (node (node (lf 110511187435657) (lf 1126004372998013082) (lf 2056419) (lf 8486511192379956658252)) (node (lf 152834129723415) (lf 114912724082829) (lf 3211543) (lf 1130525562193559572)) (node (lf 10625612834976808763408) (lf 53332287332425) (lf 3408249) (lf 138004682702958)) (node (lf 4228243499) (lf 15369789635) (lf 1867876) (lf 1071971067906162768))) (node (node (lf 1216014783430770704) (lf 175926223028272) (lf 206716307161176) (lf 136353669906516)) (node (lf 84122774184073) (lf 1695947) (lf 3178801) (lf 1130494776270176282)) (node (lf 8338730055520019054755) (lf 12765561280206010400794) (lf 3408255) (lf 1130534363252768862)) (node (lf 1450033) (lf 15638257831) (lf 8265096202707324796972) (lf 1450033))) (node (node (lf 5436088337) (lf 55531042086981) (lf 1941725) (lf 1130484879457419272)) (node (lf 14698111123) (lf 1008921229187940496) (lf 3178833) (lf 138002265882656)) (node (lf 1400875) (lf 15101305037) (lf 8412670144302153367576) (lf 6494019608349008805910)) (node (lf 1466515) (lf 7449698347) (lf 8265006138411358617658) (lf 1466515))))) (node (node (node (node (lf 1161964990027153412) (lf 169328146415636) (lf 1941613) (lf 8265096210403906191418)) (node (lf 11879456905) (lf 1892553) (lf 210014640652350) (lf 1130494775062216712)) (node (lf 14832328845) (lf 14295916739) (lf 3473749) (lf 1130507971080994852)) (node (lf 102815948431523) (lf 1826911) (lf 119856968712216) (lf 101165405241370))) (node (node (lf 10000343173) (lf 16711622809) (lf 16040706222) (lf 123158724870216)) (node (lf 10268876947) (lf 6107553867) (lf 3293449) (lf 1130525561656688652)) (node (lf 6375858207) (lf 12544200348022960848916) (lf 3506533) (lf 1130525563669954602)) (node (lf 97318390243469) (lf 12986944728738600452128) (lf 123158724870216) (lf 12348751940))) (node (node (lf 1206988890464952324) (lf 4362592287) (lf 1728691) (lf 9150621000632472748108)) (node (lf 1237139) (lf 1695823) (lf 3490073) (lf 1130496975025029142)) (node (lf 2617548835) (lf 66526426865689) (lf 3187075) (lf 1130531062570352702)) (node (lf 11879702699) (lf 13134568226422340206660) (lf 8412580083304722071596) (lf 11879702699))) (node (node (lf 1695903) (lf 141300197695665) (lf 136905574121656) (lf 125358956118106)) (node (lf 101165338640532) (lf 16040845519) (lf 3424565) (lf 1130514567479771162)) (node (lf 94569074278532) (lf 1810525) (lf 8412490000317058220056) (lf 101164465717260)) (node (lf 106114751783085) (lf 66527500755045) (lf 8265123224305089069100) (lf 106114751783085)))) (node (node (node (lf 1335443) (lf 12416606359) (lf 7315693645) (lf 8265123235300205346880)) (node (lf 1543675923) (lf 1646665) (lf 17249018049) (lf 1130507969201946632)) (node (lf 120956615032972) (lf 1728659) (lf 3391835) (lf 1130500274633703462)) (node (lf 102266125508770) (lf 15101321435) (lf 9150593950447406153752) (lf 101166076330020))) (node (node (lf 11074183301) (lf 34638576050203) (lf 974899) (lf 8265096220299510841420)) (node (lf 117108257235077) (lf 119860593516738) (lf 3162383) (lf 1130494775867523092)) (node (lf 12819095703) (lf 134154714497172) (lf 3457387) (lf 1130514568956166192)) (node (lf 1062946280693858444) (lf 1153045214564942032) (lf 119860995244116) (lf 1071971067906097220))) (node (node (lf 13758505101) (lf 12953575599) (lf 2007253) (lf 119860995244116)) (node (lf 13745439023113) (lf 6375989323) (lf 3244321) (lf 1130514567211335702)) (node (lf 12013838499) (lf 66526426767385) (lf 3416479) (lf 1130517869235929162)) (node (lf 11745452199) (lf 9003074085041039229092) (lf 9150485875051465343020) (lf 11745452199))) (node (node (lf 1140957193) (lf 140750441873584) (lf 25502253148) (lf 125359358771296)) (node (lf 50031738707987) (lf 123709085573321) (lf 3391803) (lf 1130534358689366042)) (node (lf 1368103) (lf 6510321749) (lf 105563317338136) (lf 7010438369321756573716)) (node (lf 97318457409680) (lf 128108608659657) (lf 123156845821996) (lf 97318457409680)))) (node (node (node (lf 872488965) (lf 12819161239) (lf 15906676909) (lf 8043735289215570313288)) (node (lf 14161191059) (lf 57730333810761) (lf 3195139) (lf 1130525561388253192)) (node (lf 2214846487) (lf 46734814781461) (lf 3318163) (lf 1130525563401519142)) (node (lf 26941055131661) (lf 14967070879) (lf 116559775957036) (lf 828759099868315690))) (node (node (lf 9740205143287027277828) (lf 105015911211163) (lf 1666396739890462770) (lf 8412697194487219961932)) (node (lf 1252017190694215698) (lf 42336231399437) (lf 3293455) (lf 1130507970007253012)) (node (lf 35736342749209) (lf 1728663) (lf 3391859) (lf 1130534360165761072)) (node (lf 4228259887) (lf 827491) (lf 1785946) (lf 1044946171204403274))) (node (node (lf 918828891648401540) (lf 864796144299262110) (lf 2039929) (lf 9150593983432754987092)) (node (lf 18143619751945) (lf 1712335) (lf 3260711) (lf 1130534358420930582)) (node (lf 15235080355) (lf 12765570287955625001034) (lf 3539325) (lf 1130525566220091472)) (node (lf 16040452263) (lf 1892455) (lf 112161729380396) (lf 16040452263))) (node (node (lf 3288473609) (lf 1859779) (lf 2105589) (lf 136354743648356)) (node (lf 10671579283) (lf 1008921229322191048) (lf 3547567) (lf 138000520839200)) (node (lf 11745419427) (lf 14832853205) (lf 8412634115505134338072) (lf 1071938082557329428)) (node (lf 483379) (lf 136355080077512) (lf 9150620983040286703660) (lf 483379)))) (node (node (node (lf 2483134469) (lf 104465954029718) (lf 909415) (lf 8265123239698251857992)) (node (lf 7748434236364146507923) (lf 128107132035209) (lf 3514795) (lf 1130494775330652172)) (node (lf 4228112411) (lf 51132995510293) (lf 3514795) (lf 1130507971483648042)) (node (lf 11068532857727317475340) (lf 53332689952801) (lf 1523770) (lf 96762929381424))) (node (node (lf 83572548509828) (lf 1126002723126591642) (lf 2056403) (lf 123158993305676)) (node (lf 152834129715218) (lf 130306155323533) (lf 3227927) (lf 1130534358286712852)) (node (lf 10625756950164884619280) (lf 66526963769429) (lf 3424633) (lf 1130514569895690302)) (node (lf 7449468971) (lf 15369789603) (lf 1884262) (lf 1071978764487606360))) (node (node (lf 1302673) (lf 175926223028256) (lf 206716307046488) (lf 8486511200076538052698)) (node (lf 101715094462601) (lf 14966972619) (lf 3260721) (lf 1130496975293464602)) (node (lf 1351717) (lf 122610245001371) (lf 3441023) (lf 1130534363923857512)) (node (lf 35737416605713) (lf 15504007335) (lf 8412670155297269645356) (lf 35737416605713))) (node (node (lf 5436219409) (lf 97926681115941660810297348) (lf 1153058959936815324) (lf 1130485978969063432)) (node (lf 14698373275) (lf 1728595) (lf 3342673) (lf 138002668584992)) (node (lf 3154485291) (lf 1843421) (lf 8486457120597125791768) (lf 7453277321781414592534)) (node (lf 12550824099) (lf 6644391979) (lf 105565599039546) (lf 12550824099))))))
set_option maxRecDepth 524288 in
private def p15714 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11d40128027021d0af616a82bc90bf05240b942bd88d20af242ec4410439204e00781908e7707440c8472b88d20b443f4872e8d6b04fc10881d508e211ac395826f04ae085c02f8113026604ac36586f90e76204c06580cd007e009c35a485b8fd21b9a427c035108f000405b47dd80521f7241dc07f059a20c2395c2110e5520e6013803e906b208c02e48298a7212fa39dc1b90d961be4371809300f602dc39d8823897e14e425948138d1a06e403b86f90dc61cec068809310a5138602e84b3093212fc05f449d893a1382408c8110dda04943604811823a048436a47e787fa1b3a39dc73b05a6017226fc2110e3904fe409813e8937096409e41e1853a010209fc83b027d061612c81e0827f04fc3858719028e20a4427818509be1cdc0e581a30e5206ec24d87e702e2135429c84b300d60b1c02e47e7830a20a40d18729037604cc3ae88170e7b017425984d78932135441b449b8e32061441484df0e6e068c39481bb027e1c143858147109e01d403e86990eb2009439e812f02561b5c377809302e2135c01f849b0196130405b473d8396164e16b806a89bf04fc3858719028e061423981dd0352137c42381a689bf074442782c7102e01ac099875c834f06d40d2c59300b904fe4148185034a069c3948737036604fc08981330eba1c1440b807b00ba12cc24c84d5102620dc38c44d383aa087209fc705105206140d3873708d220e403d84df00d2134c34c87e701961cf410986d70eb6208c05b84bb092a133409f839b073a20d2269c4df03aa1c644148185034e1cdc0d28729029206cc26988108fcf20a4016884f007d07860f087e702e1137e4148185034e1cdc0d28729005a213c238846b04ae09bc11184df007e1a62414c475105204ac0864829830a21640e5846b1052095a42cc47308d606ac0d781d110b1213e0c2847308d6017c030825703d2213c0d581af10b305340c8484f830a11ac02f806104ae07a439b8259032611c404287590e0a09bc41c82110e3206d44154185830a1cf2424c495099a04fa2c9c593096d20b6235825700d6096416386a9827a017441684cc830b11ac42481850e6e098c12b805f03d5061641e8729030a065438581970d522124382884f0d32137e03d88390366137c099812f02561d7436b86ef102e215e068809310ab0174429c4b310a3126425f80b889bf06cc23582570426096436b80d109bd213e01684750102059c01f800f01c2042c425c12b1035137e03d8839027a134424d84df03c92126030883d0e5206140e58737032a1c2c0cb86a903aa1c640a481b100ca084c42486d689a705c42698495094601dc41c884b01a2000401a4849805a059c007881b0dde047404988490e0a212c34c884d81c200fa425c0d1016e05c4260853109ad212623a810a908702dc01a84bb0a8e128a414c2630e790af615e82ac9047023404988228b2705c424e84d8830b11a42cc8185026604ac3ae86ef08730d5440a418588d6164c41e87290306061421c85f308120edc234859910760904414825703aa072c38c873702e2135424c84b310860174423c07b0e092116012803e9087205c153848b08021574296c54f0a5920a639e825908d6164c41e8729030620ec13187050e6e01ec41882c71051210626c805d093a12da41fc46b08d220ca41ec46b02db07440c6416982d2002c0b6483b8e0a20e6089846b08d2045408b86ef10661b5a41bc14902e120d61cc875c9023204436b483381320402418c1e1105f017426e882d8a8e12ba415c46900fe078426e8495095e01741648814905311a403d81e109ba137c24a849b095e134402e88170eba20961cc881d8736050240bc469059e20563f48754887f10fc19d4465829605ea21cc473087a10e41e68825102e2074238843908ca0fb41098473087a10e440a83d3104f00340098166904b205c2fc482390361bba410c0810081207640e83f30bf1207e22a848709431564250854b8a9611ba40ec473087a10e41e6481b88d611a4080481788e610f421c8241102e0f3240cc7d90731205e1f287c788a21f1a40ac43f051a0b8c19d481384221cf2408c2130e79203e11180c503f6086a3fdc44f07020caa0abc7fb09d905560aa81570891203622583f108c5127e191850908ba127c2a2480b818a0872027c04f0589202622884888fff14f4272c54f09c90e9e23783a70ffe1532403c44b091e0894232480582a20052401c13b04bd0e8e1d188018a061ffe2a78518865b113c1818383015a0cb23fec5590ff7156c27147e3840a139e23787e309cd14162a08504898f127c26347f98a0214362ad850c8fef11ac11d823d03fe062a3fac54109cd1fce1c287f1809e04323cfc1cf0315146e1d182fd8a7e150428d42f785ee018c17e47698ed206743cf414f829e053411f47ef847608fc0a687ed83a2062a3f5c087007d1fa616e8273055d1f9e269854709b908fe235823e8fcb11bc29187e38a8215420a8c14f02a211223f0c2df055d1f7e221833a8fbb0a7c02047db88961192154c2dd05511f66238847507651f5e34883550d2d1f5616b829b05191f4e1c2847e8fa3156c2a547cf88b60f243e6c53d0a43153c29047cb86fa11fa3e4c36d054a0d7204ec36906b1025e04b809d02150bbe17782f500d51f1e22d87c5890e14ec3e1c55b0ab10c1e18383090029) (q (ReplayFast.packedGroup 6 0x1b3221fc4af00b910e612d822f0b8510de0d981b70e3d011e0338065084e011a0bfc469059e216a023c43f025e011c06cc0d90386071438840d98e3207043a440478d4610fc09785370226019423580470e0a1d243ae881700ba12bc2a384a3086e1ca40c8814d0e1605fc06c875a886f00043778113102e01742588549099211a4117843901e9011e3518537008e1c5c21b872708d21bce1fe88d2886f044c033806508d211ac0c88013028a053415787090ea6006c1688436808f1a8c21f812f008e120c38840478de604bc24180468de70b4c08981a48de3064c0f1443780ba1a7c25783d70a8e128c21b46af89061ab61fe873e8d47019403a807700de01e438286f70d3a1bfc46282bd10421bd221fc537087d1a7e42081728a6f110409984ad82620882255c46905a221fa21bc28d051e00e20f5c54f0a6e10da0bfc01b006905be033812b80ca109a048c0930995011e032846b028a052444e4017802e011a002c0d100ea06d4001400182260194095816f1086000445e87110de62334467870d1122064c002825b0e1e231c46285310d3e12b4023400581a2233445e813d111e134404885310d5e12b408180470d3d0006033806503d6232c214812b0226000438f86f500ea05fc002805c82ff10a40338065038a0f843944005908610a437a80d10d590006421812b107e044c0bf8001116a034437d84ab037a005c02e84af0a8e12a40238193033620a4378400182fe210c0958113000a0004351849b816e06f441a417f80de126a002c03302fe0014095817f0366044c356805c836706f40d9872c82ff04ac089806700ca05fc24d86ad00ba1af60de81bf07c21d22356c84302261af425944ab8d3a040c356449b80ce019403a80790dfe1a7415e884f0df905fe2148113008a01bc255819302fe066c02e84af0a8e133424d8829829622c40b344ab80de210c089804709561af629c84bf017907ae2148843025a04ac089805f00ca1d14381872700ea03440de88d500ba12bc25985470a7212a426684bf105202dc12c825b0002023c39a86bd03d6040c0c980470d4d2356096846911a32344469c7e90ea52346033806505a20f843ae48cf82de019c03288690e260ff42138718919b005c00c869f02061aba465c2d3084e205a438c1c50e51213e1fe887083cb096c0f24843907e04b436a812b0d9a05bc36284a709061b5a253c06700ca0f820b7c12b107e11040b78220800b01d443386f68007129c28b84d902e200140018842894f129c261884e91930b4c40b48c78982044c06880bc90e3109c3824829822621c224dc11300be019423981ad0de2126c0f544cb81e222ec41484ca834305340d048c588d6068c0c648c3839a109a460c86300b922fe0a68166917b01d437940918122023c36e883f0d89068623581a1031d22d606788b4910700bc44148bb812602da45cc46b025622de0e58256916311d4017884b805a044212ec24304b910a623588b081c720fc22080e31096086a1f0c3e1085113be2a784ee911f01d408b87008d57206c04a883f111e1aac45ac0d70d8522ce29f84f49163054c0e78190915f0b8c1cc48ad907e10fa455c45b10a311bc29e854f0a991c0609e8851099d1a5634a86d38da61b0c06c867e8da7035406986828d2b1b4c38080d10d2920e602f883891530734446449f86020d1c1b5849e85fb0bf41d248a788a2116a452c3b3073121ae435870e8a1f153c287453f8a8214fa451c6e5107e1b32450c83f0dc5140e2a78502913f07dc102489d83221c7a44dc4410441226613186e2912f0f5c211489583ee080a449c73f05a21d22448c46b031e06340078065103520fe094883e8d47005c00c86a302061ada447c0d1019e1ab2446c2db084d15662ad85591011222e36f83fd0dcd078601481e08faf1f5c340488985ce109a443c1b3036a1c32442c1d9084d212e04a884a9107052c0b3487d88d621f2440c02d021921f6111825690e7019c21348658dfa045c367415783ee055a42cc8650d820454361483b82261bd408a81170dbe20fc363482187fa1bf224ac475004a009c08842cd810200fa109c2d1059a21a4352874f053600944104085907604fc4358213010a12541688872892b04fc43582131076021403d81a70d1221a41fe8690810b01ec235849503a206340c888590026069c23482c7059a0b4416982af0e9e1d4c042813300d512562108494893311a43f48720892b01ec0dc805d095e12cc24a84990946135439e86c701a200d4001841f02e51cf60dc873c907721ac09f84691076219c43e887f8fd21bf243ec1b905a20174259849909aa21f437a81a783a211ac0c88145034d21f60dc883690f7024c27048798d8e1ac43448877819e02da41dc1b908d621dc01f805f00c20204044825710b21a7437f8259107a20ec0cb86f490ef11d400480251096043243ac0df007d21ce23487e90d2121ae10986b510e61b1443581170de521ce03d86f290d71ad4362886b027e21bc0dc84e090e3034409e486f88d20b443f4871290d70234049886a90db01fc02e41578406055c11944ed8ab613b2435c84b0db921a623487e890cf01ec03b868290cb045c08e86d8905f006401a47d1905e078a29ac43708de1f4429a44a1894212220bac05d0966126426a81748093045402e804910c712bc2a384a890c3) (ReplayFast.packedGroup 6 0x356234841f0cd1034644381bb0e1d02161cf866080db071c0354039810601aa00bc3fd0e3d0016000801700720014036807500ee01e437d86f703961bfc01ac2d900d5001600b8005006a03440ea88890d6900d60028469002e000426483990fb2022c0de400588d2005c00084c907320e6c076803309fa107406a80ef03721fa419c885910ba1a54435803509561cac00286bc806b107402e84af0966151c29c84a3099a12fc04281d102861cf401a88470d8d050e37b86a30d910216000803308d6095c43e8259010a050c37b40ef81aa005c00084c9023a072c07740d589fa107401c846901aa1fa444944fd899200e4037888501a1137e442806e81a3005c01c84c908d200041cc839b00661d0c37d83390da60454366809301a2212425d40d581b2035208ec4691031035600b803906721b343a18093023a035442a44cb88d20aba264c2e3002d0f8620f85be857b1bf438486ce837306e40e1870e8073005c0008441048200e4036807500ee1bdc17184a7037b0724035403988d21fa401c822f023e005c0de83390d9e1d4404980d5099506f61538039037a047c00b805d096614e425f82bd07fa0ce41f086ce857b00e40de811f00ba12cc29c84bf002e0b8c2648439057913262588093017203543ad42bd857a005a258c3390dad12a608f887a857b09040e2c441094d04d6031806903dd02f616c82e70eb100e623487e9023e005c0008039095202f41688135067210a435e886f0dfa0014264872e817b12a40e2811f002e01742598539097e02f421483390d8e024c05c80d50e4902f625480170962137c00b811f038a01742598539097e02f419c86c5012602e406a8714817b071402e84b30a7212fc257854709ba11ac19c80bd057a1bc40c742bd896614e426a82bc817b1ccc36480d50179137e00b80010993071c25bc47508d211c4171839900d6022c1d944b1838a047c19c870a8953005c01c824108821ca421484a78672088201cc2e7007210e60eb842680730b9c08f803902e20ce4023870d0e4a1b1c0dbc0d5000505c60db81c10e1d00e617388c2802f11a43f48039002e01d43814131838e231200bc13100721d743a982d1002e1d1421c846b0852074438b8191038605140b884d90a2e12dc02e81150e05005e09880390eba005c2148438802f04c401c875d002e10e61fe8726802f00e438b81310eba0b4408f81c500ba005c39a81c507170174259853909aa11ac3e88193031e0af60a28170802f12bc2a384a9007211ac0e388c5031a1a9c0c98016852b020c162412185aa03be045806a80df04fc3a4403988d21fa41aa8131119204843aa806f00721c84077873f03aa072c0d2843881df04c415e403982622324090806f03620d540e3872f00ee0174257854709461d2c00e8039052a1d42037c13106aa1d54464812100de1c840df84830e7e069402e84b30a7212fc26a80ef0715069603a86fc80df0d540d2807700de1cbc46286a488731c4c39e872e81df085c07783e18d461bf21c5c1bf106e1c4a15ec35509061d520d2c13106aa1d54464812108d610a40c88713028a070c0d2413188d21fa40988753057a0e2c0d881cd03ae07640e987350e2e1d1439380770292047c15382db01e90e2e44682bd82621d4c3ab8079059203cc03481b103ae07640e987170e8a1c9c0a4811f01e904c60798355024211a43f481d303ae07340d880690e421cbc38980770292108c1eb838b0d3d044e27e82ec81eb225c34f40f385ca109a078c6a50356065c21c4091832a1672033c2db008f074c2134001800201d4037869d00f21bfc15e86fd008e10a437a816f07fa1c12000c04700ce019423480010fd20f8442140018002011c089806700ca11a426f8133026203c40b787e9094e03cc26485490962024402e40f381e603d4049822f0d99129e0328067008e04cc0788429022604d4253805c89bf011c21486cb02de019403380f1027e06fc26f46cb82de011c43f80010852044c02e86f3042204bc09f84690e3a1fa436580930fcd1b2e37c811300ba12cc29c84bf0d951c7602384290e391bce25885490992044c23480f50a6e08bc3a486ad8fd21ab229bc71f09331c9c241872881df1b541aa86ce8003011c089806700ca11a40008133026203c407785370fd20f84048c893045e1af404884988d7b1b5c16886ce8a6f10a41f0813481e31af4214871f07c220a2077c0010262011c089806700ca11a402e84b10a9213243f483e1094e03bc07880930fce1b5a077c001094e12cc29c84bf02660e1c08980ef045e14dc37d44a7896614e425f8047085220d437a449989561c1209ac49905a21ca2000c001008e10a4089885b10fe1bcc09a84a7027e06fc02e84b30a7212fc42b86d50d461c0a42bc0470852216c00086f3026a129c09f81bf10fe044c23483550fd21bf442b86ce894f129c02346f3808e10a442d8469025e21c40b7888f0de61d72447c3550906205243fc06700ca11a421388c911a12056234881490e311a43a287e906aa1cfa42dc49906aa1c9a29bc0d10a6d1b2e36580d181a202e2427c05f00ca07ba421c04708520004420c88b0ddd20d6000804708521b7c08981310d461b1a414c1bd10e1208623a810c81230344048481787fa1cda38cc46911a51c2e43d86c68e13034444746a381a222ea29bc7450262))) (q (ReplayFast.packedGroup 6 0x6e00d81cd008d01663ae847508e2016a023c059010e11d4430804680b70ebc3ac846908d608bc2418609073e1c1202cc0010d220ff434c401b839a006a023c10b01ba00fa00dc3390a6d001601282cc80070e7c1c6400188d60004001801b000a075412b8259042e016c023885900b20b7c090404780b60014023800280b7000c002800108d60754108825708e209bc02d8003000a000423581d5042e095c12c8429024201dc02c82e7027d016e0018005042e10a400d8811003201e2002c4690fd2000c000846908d60014080800f0e76001441f800300b604fc03bc01b10760ff4432405b8006000423581d904ae0964444805988d211ac0008101011a20fc00d80590e12049438140598d86046c36a400580ee006c02c805b00060014000846b0dba1b8405b883d03a206440c98257028a061205bc003028601e2023c0470d69006e4348003000211a4235801b0852075412b8259042e033c34f81a5016e04040d9808d11521a6c1fe813e819f000c00d81d5042e084421480cf08d211ac068800102020234001825704b200cc35580e30d36060c2b540d181e601e2067c0030036000423581d50422095c23880cf04de11a423580010202023400181d5042e04843558063058e20b402e88530d85033e001801b04220014371401b8006110400d80b7107e06cc45c8263043902de03a80050db1006e001800108d21104235801b0362095c12c80b7107e040410e800f011a098c0c880d10d3502de2358003000206c412b80050dba06d444c86e08037006c00180b7084204fa05bc01b058e2214001401b80ee000c06780b703a2076407a813f00ba12bc2a384a300360ff439e8712816f11a423580010202023441f800304ae0964355805d095e12cc2a38539099a12fc09e80b70d85033e03b80030482001437086e70dba033c16382d109bd033e002800300ba069c25984d70dbd01de00180050002110423581cb04ae098c450821c80330b9c21c4003800a000c4518019022e1bea00cc0190006001445186e508d211ac0008101012a1adc06781b3105e128c2a384bb011a02e2001c4690fd2000a023c2e10871000e0238003085201e441f86a5008e000c214807908d211ac0008101012a023400c81b3107e20a403b88150d9e1ae406788530842017203bc047000610a403c846908d600040808095011a00640d9883f01ea20a40198471029201dc02e82d1054e1afc067826d0e0a039412d856c80ef10a40a484b30a7212fc03b83fd036d01de2598539097e1b12001c0470032036403b883f0006048c08c86c28007006402380d900ee11a42358001020202540d9883f0006011c06c801900ee049c14a81bb05a20a9c2644295912211a423580010202025404681b3107e01742598539097e0a5414cc05d095e151c26e86f0852b1b2443b86b2824f11a4235800102020254046883f057a138203bc0050dde01e437086e70dba0b4403b8123024e0ce4360407780ee0e2a0dbc8770d61052635186d681eb1cbc40b871a808f0b9421c82e500321a9c0b880050dc21b7403b804706721b043758123036d011e00280470dbe05243708077024e1bb40bf80f4837b0d4c1a8853480071c4c36786b9019e000a0d9c07500ee1bda00dc46908d600040808095107e1ac400d86c6814b06cc21b871a8037033c417401988d2073400c806f0d5a006434a81c70e3d00660e6800108ea11a4239801b003210a40e48121093201e417482ad052a06f200cc4690fd2073406c801b000211a42358299107e0404090808d012a071c270869d07fa1b3c35c8019019e1d4405d84bb0a8e12e4052831d0e951a7641f87210d8e048c15e44e18dae1afc0918019019e1b2c3ad84bb0a8e12e4052831d0e990af6234846b0002040404a808d107e0b441fe86b10d8e033c05b84c10a6212d402e80750de90a6600280010dde01e40e384b709061bb2090c47508d211ac34e4079800a210200dc1cd000a006c03c8127053210a44148069039a10a424c883f08d211ac0008101011a0b1c15e81210d3e138436842bd80c601a40f882590d361b4c1fe82bc8da71b5c38487048d371b1c38486f48933001400086e90dde04844454299800a006c03c812700d20734000846908d6036414c883f0202003c046809503221fa434d82d70d3d0a6616b86e880f301a4002800108d211ac16c80bd05be1ba43a7810107fa003c0c88722803701a40e68005000211a423582e3024e1b4c2148829003620fc080800f012a05ec2148829000a049c03c82c707ba126402e84af0a8e128c14c83fd09061c6214cc0790dae1afc3af8019019e0a6401b46d3800a0b8c09381cd01b201e4034800108d211ac00d883f0202003c046809503221fa434dc2c70d3601742598539097e1b2c1fe86cf10ee1ae2365c6d70d8b21dc35f469b858e00cc02e882310f1006e03c82c700d20014234846b0dde1fa444586e7034204c40c686db0d36064c02e801b056a218c02546a7907e226a352c1230dae1b3c351c3fd0d8d07360e680f28d3b040404a869d00d51a7e03a80790dfd1a7604181108d2b0014000846908d61b9438f88130201049e09181270daa20fc37645a185ca01aa27ec25b0bf51326234847100de09b4382825b0b4106ee395873683730b1c0234005800a11a42db414385ca2212077c2e50871) (q (ReplayFast.packedGroup 6 0x86a00bc0030002005c00f868f00b61d0c00180ed11461bec35b80cd00361cb439f80010d1e125408b8429014a11d40888073010203743a0401f8036000c000801f0d221cbc37e805b00f6096c41f86cf0d72023c000869100de032c37e88650e01007e00d8017085211c41368003008e016c00f812d1159007e001801b08e209b421480a5008e01bc06580770246125423a846908d60404088808d0102010400f805d0171007e163806b03ae0a6c00f405d898214c414d84b500b901de00d8429014a000c41f807701de1af2023c83f00021a2c433867f0d06048c12d80470cfa023c0668001107e1c0433f404780021a24345846908e611ac08180950cf606ac40d81970b8a04b42e183fb07fe011c34b407380f601e41d08849095d0176039805d0e6201ec37f4077907e1b0c364811900f6096c354406f892a11d4166811080b7025407088391035006e001883f0882006c10d4059835a020c0f8401b802e072400d8087092a00fc11181f08037005c000869101de01ba00cc0010d19005e3538003800610a400b80ef1081005e00b80010d1e11d44108025019e1ce200bc471002e09b4001842908d6006439786fd0e42096c064401988e2005c13680030032006c044805a8097030404f401f85920b443ac401b8006005c238826d003210a400d8861003e11d4220804b007e0ce4042821a809711d4234847100be018c452401f80b2007c11787350e06096c05f4019885202dc00c80d8802f012c0008691002e000a025c003009601dc00bc0870392005a03bc00100df1a64000842901a1012e025800303922222025c0030852012c39f871f01de0ff4037406780ba12d429885150719012e00181c90036012c043801783e2021c0e4842908e211cc135801700ce06b40f74067810e088c422401b81de000a00bc02904461faa001c1c50036000c37281710dc21b6403d81190dda05fc02e84af0a8e13740f2400380ee006c39f86fb022a000c449806701a601bc000868f002e0ff4049871e81a701bc396807b022a1c440da874707b205d2067c2cd010b038408540178e5a1bec03d8711036a01bc2358017010a0a640c6408580ca01a408e40678e7e0004347874506aa019c042809300de10f41f180d481270224239846b053e1f74020800b004a06bc0c740858e8a01bc357871e80cf1d1437d847508d211c43a083af0109000e39686fb0e2206d4000868f0006019c044829b017a1c1c0a382e7022a108c1eb8743067205cc36684d90126034c28b84c3017102f6014804080cf0b9c095811c80071bec08a8745059e000c033872d00f606d402e84b30a72135438f82db0e5a06d421183d710bd000e37d81150e5a01ec0da8745059e017425a85310a2a0d54001874080ef02f422084ad00ed02fe234846b0bf60d541fe875c817b006c0678171023e000423480bd0d221cbc3aa86fd04b601ec07180f10ea6208402280bf073220742688531096a084c02e40bf858e02fa078c6fd023e232402e84af0a8e13340a0839d0ea1038e39786fd04b611c4136846b0e42032611785fe817b11c400d80cf02e2047c000847508d203240788077104202f43418705004a020407184ab08d601a416c818d0dfe064c03f87d0817b05c403d825b023e11a405e82d100ba12bc2a384cd104a02fe2358069031a064c41840bd80f6096c08f8469017a0e6440e84cf0a7212fc2588093017d02f62358069017a06340c9882a80ef033c4108077009503c62388171000211d4234868b0dee06ec39b84830e6a03c4012808105c6038a078c6a100e212a419c86c88193006c06781db01920364410808105c601aa06cc0010d3203461fe8688819f033c23581d3031a064c00d8171023e034439786fd04b601ec0dc883081a3006c06781d310e611cc0e9846b031a06440a681af032605c408f800103720344173806b0102036434540d188e209b40b8811f01a2036404085a081b30004341886704b620c2068c00108ea11a4238846b0d161bdc39a808106aa01ac16d83af0e620e7c30782430c11033e0b7801b019e1c8411780010d221cbc23a846908e209b437e825b01a2020401280d905ce038e1cc83b301bb0a6c02040d988d211ac2fd847508e21d4c1c483ad0bf90346390872f08e611ac07840cf88e2006c136817101922084067822f01a201dc000846908d61a0c433825b0bf60a9c25483390cfd034600d8821000201dc34540cf800201dc34440c988e2006c13680b7104201de012844100ee088406f82cc816f0004234846b0d121a2c34187d7045e13f203cc2c910d901de220821880e70b2402e807f00fa1bda02cc47108ea0ebc234871b0dea1c9c391825b06aa0e7c307401b8882006c110404b80021a6424186968037032400d401f86aa120c02c401b8882088400f80010d0211ac00d81c70322012c371401f80e611ac00d81c70322002c000801f0d1e01bc043806b096e02dc43880d4803f01cc235801b038e06340c981310342047c03c8077003d02de04382850081007e000801f0d2101e6045859280ef006c23581c70322002c043806b0506010200fc0010d320b4400f404b810e012a01ac08b006901ce00d82e5038e109a025c00b10e9007e00086870d261a1433d81c1003e0ad403988c10095016e14d88610081006e220801b0441011e240822d0379) (ReplayFast.packedGroup 6 0xf0e1e1844885fb04ec17e4525847e1fb4069452382c21662037c24100dd0bf617e845c87b307e41ec45218f9a11621cec39d056913ee20484fa873f0e7c104451f880219ca288c3890a22157c0de81cd901203b40e644bf889611ac0fc8448831712fc0c5451d80d6062c126805c858f102416383d287570f4c1d58526809f0e1402744bf877e12fa28bc46b0fa5145620680ee8a27158422ac41f08aa1212285c33f096114261b5837306de18d227fc0ed00dd13f60b082d489f710342e3419782fa065a194c3290a4d08960fc8277049208942128218873b0e74104411f8276047a27cc44502550c7e22e853d0a42139415a831f041113de21284a887ab0fac1ea42bb8ba2178420584f6833709f420580ef01b212cc08c81270576066c233446f88de03c227bc0dd022e1002274c40909d110061dc841f080113c60fc824901a513ae0b0846689d3103420585d489af0cfc1c0c36109ad0ca608d832885bb09cc16e82aa85ab0edc20482c58fca0f22157c2af05aa0b120dcc38103710fde1fb80b689c3071c0c844df80220034059449f88a2127a26ec44b091a11fa24fc0a3093d065e204819689a30284076810e83d70ee422981eb09a1136e44f87ff114d12b62a581db0a1a12b20a6c15b029a035226cc33f0686189a26bc45d096f14f42728503096d135621a832289a314f422d4217842e0c9a267c25504351336180835686430c3c2244185860206143fc83208993110c063809e898301fc08941e983d206ba036c06d04d9095e2258256859b0b3422e44bf829a024a25dc121040912e6071853d114d055e12181568967102425944b7864612d621a820489670edc0ed44b188a20692252c85108bd05fe1bf817e88cf1024252436586d60d921eac40907a90f6622783d8837b0da40de443b870a119a15ac409056906ce1bc81b287b70f6c21d44af891a1f6a255c4ab00ae002c006818b00d20aaa256c43106b912ae03080630316004c15544a983f20862252c27d0569128e20584090c85104e31684130bb512661e18014884b054c3cf4423884601a4212443b887610f42218155092f07240bd43c7881e0f1a24ac38502210ea61b583010641047e08f83a88173023c05c4487888601da241c54308bd1206133847e88df0484104423d859a229a048c3030479016e048805a884303fc210436386d60d8a1fbc3f707ea0eec04944678832015416243a18486202201bc3a108bd001e003803688c7105c23f443f81460ca221cc37901fe042a21bc37908fd0d6e1ad889e8853105c05b442183f2034a1ffc37f075905fe086817f012a04021fdc46b08fd0ae620982b887b30c0c2244325892211fa116c27b045a0c94218843507960e74102422d8a0e142c08a812104590f5e219820687ab09ec1e9c3b7078d0d86216842f06c10326185822f01910f46217845a879f11f41e6c10d021600ac02b435786d20e241ab43b1883201540d5419d833a1d921d2c11f07490ebe17883b28757046c19043a18a7a139444f439f87920e7608a84e8871b0284087438b876e0f221b2c34106c70c041914361864608141adc1210a150d5606e8115078d0d4e1dd844886a307dc3f1433387120d62198c30b01990cbe10b8320839f073c0a9817a8657072423242e7881a107c40f42e589da08c2171c15902b61122170c44902b608fa16dc455090d0b3e0e381ee859b156429d42c78f9a116a15ec28100290ad61db83ca855b00bc059411f823e03ba04dc09b0201001e00384a4853f0f04224429980d2018c0bd800b008108be16e822e852b100c120817d00b907ce215848483db07cc03081ec850b1fd427a4277849207e402e4275870a0154088403584de00d41d94259874a047c2b04257891e11fa11ec37b00f108ee228849e8473074c03c4235860a01e2114c48f04521f6a117c273051908b610384330795085e08d80ee84270e241b483a483e3090c11a41e5860601ea0edc0dd022e10120e9c443017d073612080d283830de40e041c5818a0cea0e0c0ff019d06f61c4835a8377114422e41b5836a08120dcc0b100ed06de1df83bd002906d6217845c836703fc0d3c30b019d06161b58184834b214422e41a18a2214fc22e4197876e10120c2c30106b9060e004816682ff0dfc088417588320b0a0b9c3b108f60eaa05cc123017105c61858375071e03220b7c1ef00d20be20a7c08b03dd052613b814584ea11220a1c383021905061818078827f022c0f84027804e2132098c13104ad04f61c0847e826307e411f4035839604cc01a412586061fea089c125022501c60a78166809301c4024412b88d61fba093c5410a45038e2a780e2824b151c21f412189ee13aa08fc51f0a39047628f85128237147c28441198a3e13ea08bc5330a5d045629985248207156c29540f589e213fa003c549000d03ce2a484f881e3155c23740ef8aaa11ba071c54d08dd03762a9846e81b315442374007892e001a06ac44d079d034e235823a81a3112c23140cf88d20d8a066c46906c903262348360817f11341e640b7889a0f52052c44d07a1024e22683d2810b113c199407b889e0cba03cc44f065501de227833080e7112c233406f88d608f202ec46b04710006000868a80b70004344404780021a1200fc53309b5006e1cc830b06c9005e01487ea8007000c41f80170882)))) (q (q (ReplayFast.packedGroup 6 0xd961138072837b01c41dd81bd097d0b7e20a80be840f10542a78552831306240998207038a01c41f6813103f20d9407682de86cb13e415dc0ef023a0e341b282bb0ba20a942ed4207882a081c07f85410aaa0e14029810c840f153c038819f08c20e141f68131026607e41bb80ed040d0dde1bb846d0a8610c42068333071217d408e851286ef0ddc1b780ef023a0e361c6836f066617aa1c6c36f0a96040c077811d052a0ccc334437783b2178c1b2c54b02060a5432d41d986d2193a0c4c0ff0a820de4038813303f212fc0c485250626089c0ec418981fe01c40fc818908f21f6a16fc2df03121494113847d061b002c007853885bf04cc0fc81890a4a11f4005820783f208fc2928425001e0874062853883b3002c29c413183b204c403882df03a7074c10342df8ab601c41f682df01c6152c2ae8103061a06cc1c384550ce10c36330863f0ce20a9420042df8266076e0ed865483b301c409881d90a9e04c420a85410aa90a5e20a820683b3150418584be826303fc0768071026604c42ad81c501de152c08e81030caa19840fc846b06021f242e982950c7a0fb41a981bd837a074e23c80d0837b0fb40e9413181fe01c420a854f0262151c2f781bd0a96040c0fc84bf052a0c34338853507da05e40a683e300ba0764213413181fe152414b406588f209ba00dc06508d604341e7806100c61fdc09884ab0035076e1b9863e80e301c407f81f90a4a0c2c27f41d1861611220c5c2df0555062611f80d303a2062a08fc3710c610466051836480e301c408c811f0cda04cc0e2818903b60e34077811d07f20ddc2ec43f9854a13321bbc1f9071a152c0818295050e191a0edc133038a0e342a581030c820a94143851e831304cc32e411f80e2046408f8133038a0d5c0c481db026607141bb43b988f202da1bbc33f06ae12c20edc1330c9d06262f3854b020607e414a82870cbd047e03881190312047c09981c503b50bfe1dd80a485cf03b419941db89f2142a08fc1f9026607142ad854b020603bc08e830105ce0a943e480ed047e05f40ed842b0866036429f845b0fc60f94050811f06cd0b9e0fc85d3052a0a1c31e429585ce107c1dc829483130bfc14b8133031214ca17fc1330c610a5e0998654838b14241fc41a18a3611720c4c40b081a174208fc47d02150466038811902660684293838d023e13c41bb80ed04460d1433a80ef02360474199863b0c46162413c843e823f04cc0d08527071a07e4077811b0cea0714212811f0a4a06240c5847d0cda0c0408580a10aa20c8a08fc0ef023a07e40768237066618ec308862305d6047c2c48293818a08820e2c38d01de04740fc846b047e01740768241066618ec311854d04f20cf41a982ff065d06861c686510cae14cc319411980e204640e2850909e20a5c0d0829287a30c043e441a1867e03b41ab845103410a5e13b8425049207e414b855b0a1212c214bc3d10441071608c84f1026601c4076827702fa07142a183f9052d0f461a18347018a15ca0e2c3f90c5e192c2af82a5095904660fc80710266071420381190527142426c84b082330fe41e883f902320a5c25882930c310fe61fc837106d218b21fcc62f06da192a1b3c541025603521a9c44d06a5046608c829708260d9c1a4840b0c290d9e1c4845108ba14ec29f8366852f12c41a486150a66185a08cc62f0bba1864325855f09620a94077829702310f4622884b9114e104c2af853b0a7e0e241b3c5110f860fe424241c580e207e42ac83670a12002c29280ed026613e407880e30ac2048429e83e507a2074c1dd81c4857303c40908203085e06920e2c50908a207142ad8357067e06860d08332838b12c42a5833f06860d1c15c87c3038a18941c384548ac3142425c88a70a7a143c2ad835706670c04199455b881610342e943678266113423584f9092611fc1b380f101c6048429e83d1077612e42ad85b28abf102c317455b87d216922acc0710a8e02fc1f2844d08d6124c23f836709f212e21e8c093017e057c1f283d104050d161a285368aaf0cfc1a183470ae5150e20685e280e3150c2a08385082a024c0388053005e043a2aac0710125150e07f854f0a85154e2a380be884f0f8c14584268a9f0e1420a800d00a60aba2a1c5430a8e153a2a8c33d0c550d161a083450c510cde19b82208a9f105404988bf02ce07fc02e454d8bda0b9c335454986d619822a3c3bf077a14d22a1c2490926067a2a0c445077e149229cc0b3021514de2c78575067a160a15cc2b9067e0d242b842b985720d0c2bd418586d6061224fc15d031201aa15cc5730c3218a424f861e84030804069411982320ae229ac201002a0b0e07d8524840307fc1008014855f0abc1614533854a01ba27fc44d08d607fc1df844889f3102c20685d6823f0d2c08f44b5896a0d6227bc32d0b0d0b6e1dc841f052a0b6a218c40d0bd50e36205840d0bb10d760be84fe86af102c31c4207817e13e405b41bd881a17ba099c3830281019603281330fed067e22684150a2d01be1b4854b0a1a037408b8389037a0d5c0768431085a1014250817d00dd0116076835c803f036406e87f5003e081c0cf804507190dde13b824909ed08d61bb823487b311ac1ec453186e20da431b452f82c2166a295c1610739149e293836d06d21902293c66306e218ea1ebc7f507ad) (q (ReplayFast.packedGroup 6 0x137424680d107660f9415f8111014205841cf411986020dac08c409d82fa027208ec091003502761518404803f006c1bf8141003d01c61f585a8803f007c1c6809d023a04c422880708263058415c8451038904762f1845102c2065c1f383eb0cb60a1c30d40718bd60dac0d2406d8c9e0db4318401f83f2006c036807101f2007c08e801b01f213a409881850c9104c62f682590c75047603680710cb903e61c781b280e3006c1bf846b08361372036c06d00e102ce248812a80e317e432e840900de0dac180832f01ba09ec08b82950c560a1c33c406f847e19b2036c13100360dfc23584dd091a01c4114806f075a0ecc07c839105e60afc24a80b300161474125806d00b901c611f85b5003605a4235837f03da123406883e5071a13740cd82f1057e0eb40868495070e03b4050811d03720dac18080708373172c291822c823b04740dc827b0c4106e63b48790823b0dac180811c8337006c095c37f076501c61d5832304f6140403885ca823b0c8c283811502c20e2a08cc0710a9501be00d848d06fe11ac26e810d057e0eca00fc01f06d60db4319401f8ca20dcc31d401b803e01bc00d866e813b07e411f406f83f204cc04e801f003601bc08c830c813b07e4095801f003611ac04e846d06d20474227824506060cb42988585037211441a6845d0a7a14ec29687c305b6077c332411d803e006c11f830c813b04ac00f801b00de0914196809d09f610342f4856708a20e241a682fc813b12c41a68585024a14cc2bb406f8256007c00d823f00de10342ef85e9067e0c042288389039901be258833f069a177c326857d0a2a11441c480c5023a128404e824100dd007e0fc8133003d056e1e08498824f10240b080d90fea049c0cd401f82b6007c1268409076e114429785b10f9e0d0c0ec82870b4d09360ad801f0812114429785b1038a12c2122c44f060a03fc170415b8256091419f834d02b60da41c4824d057604cc2b2424d88a210240b084a101b203bc12087f5023a034c10180ed086a0d620e6c45d0a7a14ec28787c3039a0d62123c45105990916204815b02560da4258415b826604ac11f815b048a0cfc2d74245882212c41b785ae847f03fc18581b306f2034c29280cd072e0e54129801305561fc403541df853e0f0c29a415b8bb610241b7850a825704cc00f406f884a088200fc24500de007c33a411981fe08fc0958525084a03fc11f815b0026034c126837903660c2c1ca80cd093e1fcc155410381fe13c200fc1df06de01bc2048247003e17b4299854b02321764286841f070a0ccc2fb80ed03f2034c11f812b0a4a0954212815b0fe20a2c24f401f83f201bc20481df06de152c081850d01c6157412382db04c2007c31d864702320ccc04e84fd083a03b421283e507c6056c292401f80de077c204824706de152c08180e30aba0b6c06e81150a1a007c07683330cd6058415a827b050e188a00fc06f03be091c204823f02561494212801e84c30dbc12cc161052d007e1b7854b020608fc0be80e30aba034c120815b05b60e143f88255093e09641c484a1085e007a12cc28b0cd5091e0ef836f01fe0de40fc823f02fa12cc1518330848b006c0378676844b045424141f3869a16020efc06f0cb907661f385b8838b0c7c18c831b0739066e15a831d0411065e22c87cd071501be037801b0cde065c1bb806f026617bc20481c501ba045432a81d9033618fa0ecc4eb0c69065e03785ef00de0e141bb8197028219520cbc1610cc210241b5854b01ba1f0c0818115056a07e413d82db0c4e0a1c3384131801e0b0a029c053092901be112806e82270e1c12c848880df006c1bb811309d201bc33385330c8501be00d811309d204c40ec85330bae01bc153838906d213f40cb83e506ca15e20ecc01b022604c427485330c1504c61bb85eb06ee044c00d84e90c720dc406e811503b205841c184670261066e152819a813b0e241b4805d047e090407684a1085a0272089c37700360ac41c681130c26199c2f9838906d21454037811d054e065c2c8832d08060b9c32c419781c613cc09d8803074a0e9c1308245048e0d2c26041198712038c1ae855d03e5044e00d8385071a0ddc0ec8113065a0da408c854b0a1a0ccc07684028233104c2f1411386ee0e1400d838d03b204641c483690226065c2b4813b06820e920cbc31506d2145408e833301da07e40cb4113822604942f1411387120da41c282b100de0a9c0a080e309e61604401813b048a091c1d283a704c20d2c0ef811282330da42b780d90a0a050408c860c83b317ac0b083cf0b0e13dc0ec841389fa0f941b243cf828207641e7864e880707e4113880b084a08fa200c341014603643f1850509a90d761c4836901c6152c2ae850d0206122c199840304820d721fcc36f079f028c237438d881a10242f9401f82c2007a1bbc0ff08960c2c0fc82e188d60b842924367844e1f6a0ecc36f03b10c361b783690c990aee1968596850b0a141024197861a14920c2c2a504fa0ea40c2850701da045c0cb823e852f1f942334207915e0cea0e9c10b021a00ac05941bd8f8a11720c4c34b0c3904c6098863080e314341ac401b80e2089400d41318a66193a00dc189026203fc1bc81b3052e07e400d8366826306240de8189026201c4103813303f2074c07684f9038a0aea103c189040d) (ReplayFast.packedGroup 6 0x1741dd815f082a101c1f280e507c6221414981f50406048408e80f081cb068400980e483430f9417f805c832701741dd80eb87ca02fa010c3490041039644180eb01c9062e1f281b7017d0626063822081af1d8c3b980d70f1506161ba847e80c70dac1b985aa80bf017c031839882b7113c2348305089101de1c1844302b601da0b5c45106d20e240d0414585fa01da091c2ef0765043e111803481fb03f410a405d88ae0174143829e81eb01541c2810c81e712441364035806a06f2022c38500890386171818e81bf028413a405980b206a2022c055023e043c151804480eb106402a81ac803b114c4554007803a01d400340cb892209ba064c38f019102ee12082928173015420c81ae811f103c1da824480ff073c254407d89ce081421a821680e30fcc068847908f608e202ec5c100e216f2010c67509b21952009c02902960084020806108ca004c1734033813601740804021802600841a780e1006602d40a5834b031607b2010c08f02960d640c4802902f6018401f816b078a032c0d8818b092e00cc05a828f02ce064c20b81e105360a5c16683210fbe02340c280bb097a130c079849d07c2008403f879d0f121e84091807d05920bc2010c7af0eea1ed4010831d04e209fa03fc07f03c5023e047835907c1023e1ac8029029605ec030803f02d6059c20b8189039e032c0c5849700661e943d687b30eee02e426280f503c20a6c1408297059a1f043de808f0642098417687b8811f1ef43d287ad0eee1e6c3df807f011e0b2c1464081828a0202019c34f002600cc0a58029018205ac0db82968067004c1a7814b06b2062c01980e103d900ce009834f06b2052c0c5849703da088c2d180330eda1dbc12d876a806700cc00983590296125c1a7802902d6062c0f68223052e110c03d81890b4608340b38417059a027c1de81cf062616d406f831d048e1de206fc34501bd0c4e19d82ed062507b60f6829686b3004c1a543138efa1e041fe877e862311a422483130622005219fc33f0b690d3e0098029007e0184232834b82960f7c14b434584b61e12146c12309350856189809e80270a7414683dd00260854030817a84c301fc130413d889e04f2199c343067e1732194c47d08f20eca158c37304fa0ca41584331867a1dc212fc24304bd0cbe205863084bf097c45988a6859b0b3405f432388161812190c44509910b360db8165016d065e0cb82cc81bf1d8406f877a859b134c16641b584be13cc27a84e50a7e06d218fc35b06c50c561c7830f86160cea186c44502a9092e1a98154848f096c3c141ff84960e820abc15f02ad072e12182468013003c004401f878a007a0dec49107fd04a609488328073206c04a8475002206f408881cb007103360ff849e80130024066400188d600020e8c46903a10c261be83ae85fb00bc40242f182f606c442a42ed86be1f820adc0b10152056a160c37d082a0bc416042b5803609ae20c851682f305e40ae403589220dfc01a826a843b113423141d587e201ca0aac21b043a07540aa411581ba03c408a8121056a0f2216bc36f08010af619d80c7057900ae086802b021505ce1c882d702e50b3e0db80a48187030c0fc84ce856309f41e340db88be036c263854485570aac158409b83f2026a135c49104d50b1e20b8092854b106400d4299888a0862148c47b0221068e04181a3059d09861488260842b010414c82c68113022415240eb842a03aa173c02902d60eec14b42a585360a943ea428d853a0f7414c828c830b0d7c3f4404d809a04420bac175030a155c1a783490af50b360cb821a858f0034146426185660982161c2fb05410afe20c87d283cf07dc0f342bb84620b1c294842f09750aa61f582a8856b10cc10142b18ca60d342bf42ab867e0d1c2c5421f867e0d1c2c64081843e0052012c02501010aa61ea83430a410a9e20a80b6854b0034020429f8b7a0f9c2df415582aa05ea14bc02902d6059c14ac417017d0a161dd83ed01a909a61ed832b0125098616482ec84b3088c1344255891a0342100c20101320052129c40b0b5909361b784d684971ff444f423383ee08ca122c7e5078d08fe20b84870125047e02a811e846310241e9405b86ea016a0edc41703b508b6014880483cf0a140674191835e06b40f3819083d301340f4421f832e0c82040c08100ad07b6222821a83bf0c14184810083b70efc0b180d4829b05340c841d9802a03ec100419d81f6012e053804a80b70e3c0d340478f2e06743c640018002000c02d8046831b071c0c641d7888a02fa0e6c0c501d1060e0078182837306e430183430c0d06e619f81b8838b0aa41de809280b705b402d41bd8996000a0c5c1d502f503de07b810a819f090c12f40cd86f20c4c07e80cf03160332067c379019e03f400a41b9869218020d9c5cd067e17220cbc1fb032d066e2e785f1067a17920cbc1fd002906260eb817a830b06142b8834d0c3106161a3833f0ae505f622881bc82eb0d1429b81890cad05a606280e480df0c3c0374131818a087a093c2430461047e1c28174823b076c1b7811e80df07f4224401f823a007c037859d0b6a11440b081c5024d01be2ce8131003e0e341db81f9003605a4037836b01ba045408b829502c219e41e5827b050e18aa0b4c48d01a20f9427e8319063614aa098c38d076e006c1bf846b0cba))) (q (ReplayFast.packedGroup 6 0x2c0018263006a003c00e800b0006098c01a826500da092400680308007007400582490005002e00e8417002e00e4007802b003a105c0068025002e002c133803380da00c622f853d0a060474252832f007e021c090832303ee0c5c0f54017889a005c0728168804b0074015841700021134235827709e200cc01281a3090202dc082829d006100ae00e8417035206bc02881cf004a0b1c2228189015d00960c381d9077a0b1a00ec02504a2093c01c8001001a13e400e82ef01650096023803900020034012811d001e010a012c84f002602cc17a814f004a00ac0948060808f03cc01c800d09f2007608e801c808713e425240398072105c111844d018a01040494039800200e41278223089a03140a28041007a024c0f78064807300e412c4003882e000c0d44041888610f41864039844604c44078496806701fc13b402584ee071c248884f06fe048a001c2c7077e1cea000c001000600940998020804b02cc04581bc800704cc0014019877601e2001c001001a115c00c8417035e000c0f480510082053200cc001001a115c001817500d2006c0dc814d044609640c0802502da011a001c0f3037a09041c3823c8003115c052800300f6000411a80190106015c05881e48033213c09a801b031a113400c81430252077c04d8039049500661c18263021a044405480328007000403d849107061134021806f082e0c9403681c50006098c00c407b88ae01ec052c41707ed021e043832e80f713e4006802900df000405d80b280570dfc1e64029823a1292005c093016e09a414c400180160eec163800b0202000400d8457077611341fb847300520384181806f00f602c4052400187060eec22680cb01e6082c1248251042205b40ad817f004a000423980f106a6077c015410188ae002c1fb810102ab13e4006811d0971040623e84730776113406580f302aa082c124825106a6025c0e981d102010006248844d08fe03940e2800081c307ec0bc40a585120052014c16d084a063c0708159066d002e22b800b07ea0294221802900f505a60e280028017115c00583f50851002e064801b001a115c17b83f50f760fd43d187930016063c3cc81950f6208bc3db82b30b29032622b83f7080e0324006815d80c612e2064c3750191055611180ca81cf0314073414d82ea051611181cc825716ec1b885ac80230e0c1638011047d048619783a906ad02be20b83bf036e01440c8408786c212dc22c408587de0bfa021c37b010e010c02080af010901660e7817700b102961fa80a481cb1244072411986860ea200ec01d0949043e0db8310803b007415540f188920574183408f84fa023a075c469086d039623481848117022c16c82f881ab10242de40cd8b760bac2d6407980f211f404940bb811605ba010c4d90041027606283148043008430d406d88d20de410e406380c601b203bc07707b101161b180a1008900ee01d8030811306b427081ae802302c405481b680130044004406980d2066a040c075013a047a034c1b306660d242ee402188ae0082033c2d300cd018604d822080bb073c034403f88161912014c0a901620b3a00bc37f0649004e16e8170801f087c0f98654801b0034048800d00ba115c00780130b6a005c2b183470052108c090824107c210f43d5822b092203cc0de812b06fe08740a784a68053003c2da80170ac6028c1a3805d089a0f9405280bf084611cc03782ad07c21dda00bc013001e005c014805d077a10f422180f1001a113406287df062a1fa41c382c104a601840b4822d007e027a030c0a705f900a6006801300ba1134014847308f211f42248335075900a6075805c802f01741f28429001e0034030847908fa005c0b480890765005e007801300c211cc01480c500ba1134050808108861f7c0db8155070e025411182e1002e168a040c0a1001e004c030847d08f211cc01480f1001a01742268081021e0ca42d183ad02e60bd41c3839300d6005c0bb80cc80c300a400680c5062a01741f282a704a603543ef81b7070e029c190803f81da16d408c85b6805303c401d80ab02d1005e0ff859e8027017422683e5088e110422281fb03fa075c23e8417014a209c0b382fd1095003e143805d0326101c20a800f0b520d0c2da400f8b5a16d41b984b0801b04cc007818b005202ec01f8061002e0014009815f01ca05f40c1805d07ca0484120800d02f605340d5814481770394007818b0026057c0be81830572101c02e83e5017e048422280ba831701741f280b7080e05f40c184b0801f003c099817d867e16ea007c133001d00360fc805d07ca006c0ed8165001a0804110400f81ca062c0be815f001e060c02e83e502f602fc2228221028a059406381b683170904090417d80ba0f940c180b702f7101c258412187c205f2006c011001a209c20b818a80d305ec0e481a8801f0f9407280f100d20a82005c00b001e0b3a034c0e5039e0484195846500d2060c1d8815f02890486072805d07ca04820a7c1c9029d060e2dd836f0b69051615c8141881a1672090c2a7014a0efc0bd806980c201a417d40f18b520fa42df40e5850e039402e83e507760a52072c05d077606840c1882701ca0c0c22683e5017e11cc23e814481cb03940d0845702ea057c02e83bb07ca02fc16f8407023a0ae2072c19308fa050414581a10326) (q (ReplayFast.packedGroup 6 0x36a001c005054a11ac1c282570b82000c2da818302fa06ec29e85030a1e002a001c005054a11ac1c282570b8200042dd80ad0ac60d34081801b0b6e000c21d400183ca00140c180090b8216d40be800d08be14f429f85030a1e000421c85b701b2094c016801a80031704006845f0a7a13942cf80e3112a057c00780010945003e2e0800d0b3e00a40a0400b800a040c278801b0b6e03b401683d10b59002600782290016003c247844b000a060c2da85bb0ac6028c1a0800901a220342de86bb07ca16fc1da82b1006616b415f859c801f168c2da80050b76003c2b180a3068204ec01d81e70b6e10e42cf400f8016003c2df83f106c9003e005800f001216f2007c005030616d42dd801104ea167401180250062003c08a4011878a00142dd85ad0946008416b800f87ca0d942b1400b801616d400285bb0b520cf422581830ac6028c007813b0b46123c00885b7007e0c7c06682b50b3d003e00785a8802303ac203804a801f158c2da80a3000a0cc42dd400b844e039a003c373001500160028045012216d40038563008e168c051839b068e0034021853d09de08ec2db805b01f203b42cf81f104be072c00981bf027204dc0334007800a12bc2e08007001a003c05080ab09b6167c06280e9007a00740b980c300d5003e00280e6800f001425785c1039a010c29e8503002e16a404885b50686114422b836b000e003c25880bd0b7a101c1fb400786fe0dac1a181a50702101c050804d005e13e2002c0470b4602442da80070b3a004400c85c1091a089c2b180a3003e167c0fb889f04860014271401f803e067c2de4019808e001c0488457045600342da814109720dac00bc09d0b6d004604885b50b5a001c27c80110b82089c2b180590b5a13e42ce80a306e6006403e85bd04f200242d4401186e6015a003c0910b6a01242e0800d000e00442d6837304a612e2003c0490b82003404885b50b7a005c2d684a3000d005e02485c1001a02442de80470b8216d406a83b700a6005c02083190449012604885b506fe011c2d1844b091a089c2b180a3009216f406a804f0b5a09ac037859e809f028c1b9827d00f901261bf8011082e01b412983fb00c60d442cf4047808e02442da4047808e013c248837306d616b42db830908d216a40248451055216f2027c00d097203540a0801104a5012e071853d0086011e40385c0808b12bc2e04043801a229a004c3f3001100be179804e805b0c04022402782be0a12009c243008d001e1b9800680130024068847b004e0c2c18781a701320a042388073089a083c0e881b700960bf40094027804e0344004828100e6095401680c70096017400d402d84aa1f7c14a801a804f010c00480d108f611e405f84430fbe0efc15e812911010026039822700860344004802f002700b4148400980e6010c141807104aa018400982ad0022002402f80270585004e068804300c211e42388281066a02fc222844d00a20ce412a8055040e03f4009406181a211c4021844d00a2059a02ac12d00ca0052021c3b901a1010615d823106360892014c0df006d005e1e4815f0051004e0b18165021d0046008827501ea025402e8273023d004620b801104ea03d404a80170026018200bc27501ea01541c28417002e010407f804280df090c02a806f09e61394277889f09a208ca037c25d03ba03d405c80ed02ad01a6272850f096901962218445013d01860db809280bb05940b1801480b30f9412a4057801a12e2029c40905aa03740af811701010126226804880a30cd40a8404b88f2118405b4049882a1f2a023c00d0f8d010e20b80888083105c1df8163012500fe1c483a306c500ee109880106c500e605a821a806b0fcc1b2403388220062018c16107f100a603a80b9038e04fc21d402582c21672011c4110b3900861b9808e8033058400c401d8502065a00cc0d907ae0b1200bc4df055d004e0558052801f09ec08c400b84fa0c9a003c27d115610ac1aa400583020b92001c2e902d5000600083bb058e000400183030031000e0008287000613e400684b9004a0082001c00d0086009408e4001803a004400e8417002600042268457000a0b1c0158445077e000c11580170432031c39d81b700a206b2001c00700050016002801d0026002c014800e800b001400e800b0002003422b84930065001e16383bf088a110c20b8031036e03040258221020e1cec0d64005803a115c000800b082e004c1478423092601b40e2802b005208ac25482c708d6087420b87a70f1e1ea43ca87ab04e2051c16881c3004601440848005036e1e2c06b8763011a001a011c78f004606b43b38237056e1e1c024878a80530b1c22181f9006206740db401d8266002c0aa40138266115c005800d014a13e401080288017024400084570026007401a8417089a0b1c1df800a806b004c00e800108ae105c226837f058e00ac11580170532031c0db8051035a08dc0e9401d80020324009801d082e0dfc0158002802713e4006801302b9002e115800a80070b1c1df8445082e00c40db80a7018203dc001403180a202ac01d402b80b2017200ec37f00560b1c0db80ab003900ae0fc80fb014e030404b809e804b004c031401d8216044407d8051036d005e11580408007000c110400b80ba010414c812f00071cec45b81a88003000404281330072) (ReplayFast.packedGroup 4 0x6002c25185bd000a00242cf812b0b5a000405081f90fc603742a580ef086a045c3e1811b000e16d416d80770b7d002e00280090b3e006c00180090b3e094c20b80050256000405087e300ae03742a580d903ea170408b87c30fea0b6c10480270b7d002600280030256000405081f704a61f8a001c0030b3e07dc1c28001014200142dd889f09c6139427684f300121704005848f0b4601bc067825d024e167409d81990ac60cb40c187e28017000c00485c106ce000c00485c108960004050859f03ee00142b1800b024a16d40c1831f0b6e11a415f81410fc5002e00285bb068204942da40098b3e000405080050b76093400685b5006e02b41a685628007000405080050b7611ac1528003056a04f422585b50306135c2e04003800a000c00485c10b460a9400080a10b7607e409285b50306003c1b080110ac604ec01d800b0b6e09041858113038100460018001000a00242e08477014e02ac11381f908d6202c0a4801502a6052c03a801a801f000405080050b760d0419e85630b52031411380ab006a01cc0ea801d101616f41f28465006600ac2ce400b83f2000405080050b76108406985b701da0da41c4821300d21462004c5a30002028400285bb08ae09342da80ad0ac608ac1a6813b036a09040fc800d0072)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15714 : (runProg 6 (evenMask 217) (s15714,get4 s15714 0) p15714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h56 h64 h78 h80 h84 h90 h91 h94 h98 h99 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z5085 u20 20) u56 56) u84 84) u90 90) u120 120)
  have u53 := (R (R (R (R (R Z5187 u20 20) u56 56) u84 84) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5191 u20 20) u56 56) u84 84) u120 120) u127 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s15714 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1280 121),(R (R u53 Z2740 53) u61 61),Z5522⟩,⟨(R u71 Z361 71),(R u107 (R u99 Z1793 99) 107),(R u63 Z3230 63),Z5968⟩,⟨(R Z651 u69 69),(R u57 Z2089 57),Z3707,(R (R Z6336 u80 80) u108 108)⟩,⟨(R u53 Z1032 53),(R u126 Z2391 126),(R (R Z4865 u56 56) u120 120),Z7247⟩⟩,⟨⟨(R u1 Z44 1),(R (R u91 Z1393 91) u123 123),(R u63 (R u53 Z2839 53) 63),(R (R Z5684 u56 56) u120 120)⟩,⟨Z440,(R (R Z1870 u98 98) u108 108),Z3341,Z6060⟩,⟨(R u7 Z720 7),(R Z2157 u58 58),Z3776,Z6472⟩,⟨Z1103,Z2472,(R (R Z5119 u20 20) u84 84),Z7722⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),Z1553,(R u121 Z2960 121),Z5736⟩,⟨(R u91 Z522 91),(R Z1971 u98 98),Z3427,Z6172⟩,⟨(R Z782 u14 14),Z2255,Z3861,Z6584⟩,⟨(R u7 Z1146 7),(R u121 Z2547 121),(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120),(R Z7851 u108 108)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3115,(R (R Z5820 u56 56) u120 120)⟩,⟨Z586,(R u71 Z2019 71),Z3550,Z6252⟩,⟨(R u26 Z882 26),Z2342,Z3885,(R (R Z6789 u80 80) u108 108)⟩,⟨(R Z1203 u20 20),(R u99 Z2658 99),Z5272,(R Z1203 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u62 (R u53 Z2777 53) 62),Z5559⟩,⟨(R u71 Z367 71),(R u107 (R u99 Z1805 99) 107),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5984⟩,⟨(R u78 Z696 78),(R u121 Z2119 121),Z3713,Z6392⟩,⟨Z1060,(R u63 Z2404 63),Z4881,(R Z7443 u80 80)⟩⟩,⟨⟨(R u65 Z64 65),Z1439,(R (R Z2877 u117 117) u127 127),Z5691⟩,⟨(R u78 Z473 78),(R Z1919 u69 69),Z3372,Z6100⟩,⟨(R u71 Z742 71),(R Z2162 u58 58),Z3783,Z6492⟩,⟨(R Z1124 u94 94),(R Z2480 u64 64),(R (R (R (R Z5135 u20 20) u56 56) u84 84) u120 120),(R (R Z7755 u28 28) u108 108)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u91 Z1580 91),(R (R u121 Z2964 121) u123 123),(R (R Z5750 u56 56) u120 120)⟩,⟨(R u107 (R u91 Z538 91) 107),(R u7 Z1981 7),Z3443,Z6192⟩,⟨(R u1 Z823 1),Z2259,Z3868,Z6600⟩,⟨(R u71 Z1161 71),(R Z2582 u58 58),Z5248,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1653 u80 80) u94 94),(R u126 (R u121 Z3156 121) 126),(R (R Z5829 u56 56) u120 120)⟩,⟨(R (R Z597 u80 80) u108 108),Z2030,Z3568,Z6276⟩,⟨(R (R Z912 u84 84) u90 90),(R u62 Z2351 62),(R (R Z4781 u56 56) u120 120),(R (R Z7012 u98 98) u108 108)⟩,⟨Z1222,Z2674,Z5286,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 Z1372 91),(R u62 Z2790 62),Z5630⟩,⟨(R u1 Z392 1),Z1830,(R u126 Z3306 126),Z6008⟩,⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R u121 Z2126 121),Z3737,Z6416⟩,⟨(R (R Z1075 u69 69) u117 117),(R u107 Z2432 107),(R (R Z4891 u56 56) u120 120),(R (R Z7542 u98 98) u108 108)⟩⟩,⟨⟨(R Z87 u98 98),(R (R Z1469 u30 30) u61 61),(R u57 Z2945 57),(R (R Z5714 u56 56) u120 120)⟩,⟨(R u78 Z484 78),Z1924,Z3384,Z6124⟩,⟨(R u71 Z749 71),(R Z2187 u98 98),Z3823,Z6516⟩,⟨Z1129,(R (R Z2505 u80 80) u108 108),(R (R Z5150 u20 20) u84 84),(R (R Z7813 u98 98) u108 108)⟩⟩,⟨⟨(R u78 Z290 78),(R u91 Z1585 91),(R u63 (R u57 Z3019 57) 63),Z5766⟩,⟨Z551,(R u7 Z1993 7),Z3472,Z6216⟩,⟨(R u65 Z847 65),Z2297,Z3876,(R Z6660 u108 108)⟩,⟨(R u71 Z1169 71),(R Z2610 u98 98),Z5258,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z336 7),(R u1 Z1666 1),(R u126 Z3195 126),(R (R Z5844 u56 56) u120 120)⟩,⟨(R (R Z620 u5 5) u14 14),Z2067,Z3613,(R Z6296 u80 80)⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R u62 Z2362 62),Z4839,(R (R Z7078 u80 80) u108 108)⟩,⟨(R (R Z1233 u84 84) u120 120),Z2700,Z5296,(R (R Z1233 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u91 Z1389 91) u123 123),(R u126 Z2818 126),Z5665⟩,⟨(R u65 Z424 65),Z1837,Z3322,Z6028⟩,⟨(R u7 Z713 7),Z2147,Z3759,Z6448⟩,⟨Z1080,(R Z2451 u127 127),(R (R Z5065 u20 20) u84 84),(R Z7683 u108 108)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R Z1495 u94 94),(R u121 Z2950 121),(R (R Z5729 u56 56) u120 120)⟩,⟨(R (R Z515 u3 3) u43 43),Z1945,Z3412,Z6148⟩,⟨Z775,(R u107 (R u99 Z2233 99) 107),Z3854,(R Z6536 u28 28)⟩,⟨(R u7 Z1139 7),(R u57 (R u53 Z2518 53) 57),(R (R Z5173 u20 20) u84 84),(R Z7839 u108 108)⟩⟩,⟨⟨(R u7 Z304 7),Z1606,(R (R Z3092 u58 58) u64 64),(R (R Z5776 u56 56) u120 120)⟩,⟨Z564,(R u71 Z2012 71),Z3505,(R Z6236 u80 80)⟩,⟨(R u65 Z854 65),(R Z2318 u61 61),Z3880,Z6688⟩,⟨(R u71 Z1175 71),Z2620,Z5266,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1723,(R u126 Z3201 126),(R (R Z5866 u56 56) u120 120)⟩,⟨(R u78 Z628 78),(R Z2079 u120 120),Z3633,(R (R Z6312 u28 28) u80 80)⟩,⟨(R u91 Z958 91),(R u126 (R u78 Z2384 78) 126),(R (R Z4856 u56 56) u120 120),(R (R Z7194 u80 80) u98 98)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u53 Z2722 53),(R (R Z5310 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R u53 Z2741 53) u61 61),Z5525⟩,⟨(R u71 Z363 71),(R u107 (R u99 Z1796 99) 107),(R u63 Z3231 63),(R Z5972 u80 80)⟩,⟨(R u78 Z683 78),(R u121 (R u107 Z2112 107) 121),Z3708,(R Z6340 u80 80)⟩,⟨(R u53 Z1038 53),(R u126 (R u78 Z2393 78) 126),Z4866,(R Z7257 u98 98)⟩⟩,⟨⟨(R u1 Z45 1),(R u91 Z1426 91),(R (R (R Z2872 u117 117) u120 120) u127 127),Z5685⟩,⟨(R u26 Z456 26),Z1871,Z3351,Z6068⟩,⟨(R u7 Z722 7),(R Z2159 u58 58),Z3778,Z6476⟩,⟨Z1105,(R Z2475 u64 64),(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120),(R Z7728 u108 108)⟩⟩,⟨⟨(R (R Z192 u67 67) u84 84),(R u63 Z1557 63),(R u121 Z2961 121),(R (R Z5740 u56 56) u120 120)⟩,⟨(R u91 Z525 91),(R Z1975 u98 98),Z3428,(R Z6176 u80 80)⟩,⟨Z783,Z2256,Z3862,(R Z6588 u108 108)⟩,⟨(R u7 Z1148 7),(R u121 Z2548 121),Z5222,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z322 71),Z1637,(R (R Z3118 u108 108) u123 123),Z5821⟩,⟨(R Z593 u80 80),(R u99 (R u71 Z2021 71) 99),Z3563,(R Z6256 u28 28)⟩,⟨Z897,Z2344,(R (R (R (R Z4765 u20 20) u56 56) u84 84) u120 120),(R (R Z6844 u28 28) u108 108)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z2661 u123 123),(R (R Z5274 u56 56) u120 120),(R (R Z1205 u20 20) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 Z1368 91),(R u62 (R u53 Z2780 53) 62),(R (R Z5605 u56 56) u120 120)⟩,⟨(R u71 Z370 71),(R u107 (R u99 Z1808 99) 107),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5988⟩,⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R u121 (R u107 Z2121 107) 121),Z3715,Z6400⟩,⟨(R (R Z1072 u69 69) u117 117),(R u63 Z2415 63),Z4884,(R (R (R Z7449 u28 28) u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1446 u84 84) u90 90),(R u57 Z2939 57),(R (R Z5705 u56 56) u120 120)⟩,⟨(R u78 Z477 78),(R (R Z1920 u69 69) u117 117),Z3375,Z6104⟩,⟨(R u71 Z745 71),(R (R Z2183 u98 98) u108 108),Z3801,(R Z6496 u28 28)⟩,⟨(R Z1126 u94 94),(R (R Z2502 u80 80) u108 108),(R (R Z5140 u20 20) u84 84),(R (R Z7765 u28 28) u108 108)⟩⟩,⟨⟨(R Z270 u5 5),Z1581,(R u126 (R u121 Z2992 121) 126),Z5761⟩,⟨Z546,(R u7 Z1986 7),Z3445,(R Z6196 u28 28)⟩,⟨(R u65 Z840 65),Z2260,Z3873,(R Z6608 u98 98)⟩,⟨(R u71 Z1163 71),(R Z2585 u58 58),Z5250,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z1655 u80 80) u94 94),(R u126 (R u121 Z3157 121) 126),Z5830⟩,⟨(R (R Z598 u80 80) u108 108),Z2041,Z3570,(R Z6280 u108 108)⟩,⟨(R (R Z914 u84 84) u90 90),(R u62 Z2354 62),(R (R Z4823 u56 56) u120 120),(R Z7038 u80 80)⟩,⟨(R Z1229 u84 84),Z2680,(R (R Z5289 u56 56) u120 120),(R Z1229 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u91 Z1373 91),(R u62 Z2792 62),(R (R Z5640 u56 56) u120 120)⟩,⟨(R u1 Z398 1),Z1832,(R (R Z3315 u120 120) u127 127),Z6012⟩,⟨Z705,(R u121 Z2128 121),Z3739,Z6428⟩,⟨Z1076,(R u107 Z2434 107),(R (R Z5059 u20 20) u84 84),(R Z7562 u108 108)⟩⟩,⟨⟨Z141,(R (R Z1470 u30 30) u61 61),(R u57 Z2946 57),Z5715⟩,⟨(R Z490 u90 90),Z1925,Z3385,Z6128⟩,⟨(R u71 Z751 71),(R (R Z2188 u98 98) u108 108),Z3830,(R Z6520 u108 108)⟩,⟨(R u7 Z1132 7),(R (R Z2506 u80 80) u108 108),(R (R Z5152 u20 20) u84 84),(R (R Z7814 u98 98) u108 108)⟩⟩,⟨⟨(R u78 Z291 78),(R u91 Z1590 91),(R u57 Z3020 57),Z5769⟩,⟨Z553,(R u7 Z1997 7),Z3498,(R Z6220 u108 108)⟩,⟨(R u65 Z849 65),Z2306,Z3877,Z6664⟩,⟨(R u71 Z1171 71),(R Z2611 u98 98),Z5261,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z338 7),(R u99 (R u65 Z1698 65) 99),(R u126 Z3197 126),Z5845⟩,⟨(R (R Z621 u5 5) u14 14),Z2071,Z3615,(R Z6300 u80 80)⟩,⟨(R (R Z940 u3 3) u20 20),(R u62 Z2365 62),Z4842,(R (R Z7133 u28 28) u108 108)⟩,⟨(R (R Z1234 u84 84) u120 120),Z2706,(R (R Z5300 u56 56) u120 120),(R (R Z1234 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u91 Z1390 91) u123 123),(R (R Z2821 u117 117) u120 120),(R (R Z5669 u56 56) u120 120)⟩,⟨(R u65 Z430 65),(R u99 Z1851 99),Z3324,Z6040⟩,⟨(R u7 Z714 7),Z2149,Z3760,Z6452⟩,⟨Z1082,Z2454,(R (R Z5066 u20 20) u84 84),(R Z7684 u108 108)⟩⟩,⟨⟨Z182,(R Z1496 u94 94),(R u121 Z2951 121),Z5730⟩,⟨(R (R (R Z517 u3 3) u27 27) u43 43),Z1949,Z3422,(R Z6156 u108 108)⟩,⟨Z777,(R (R (R u107 Z2238 107) u108 108) u123 123),Z3858,(R Z6560 u28 28)⟩,⟨(R u7 Z1141 7),(R u121 Z2535 121),(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120),(R Z7844 u108 108)⟩⟩,⟨⟨(R u7 Z314 7),Z1614,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5780 u56 56) u120 120)⟩,⟨(R Z569 u28 28),(R u71 Z2013 71),Z3531,Z6240⟩,⟨(R u65 Z856 65),(R Z2319 u61 61),Z3881,(R Z6700 u108 108)⟩,⟨Z1177,Z2643,Z5269,Z1177⟩⟩,⟨⟨(R u7 Z342 7),Z1726,(R u126 Z3202 126),Z5956⟩,⟨(R u78 Z631 78),(R Z2080 u120 120),Z3677,(R Z6316 u80 80)⟩,⟨(R (R Z966 u67 67) u84 84),(R u126 Z2386 126),Z4861,(R (R Z7198 u80 80) u108 108)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u53 Z2729 53),Z5513,(R u121 (R u91 Z1276 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R u53 Z2744 53) u61 61),(R (R Z5539 u56 56) u120 120)⟩,⟨(R u71 Z364 71),(R u99 Z1797 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5976⟩,⟨(R u78 Z685 78),(R u121 Z2115 121),Z3710,(R Z6348 u80 80)⟩,⟨(R u53 Z1041 53),(R u126 (R u78 Z2394 78) 126),Z4877,(R Z7261 u108 108)⟩⟩,⟨⟨(R u65 Z62 65),(R u91 Z1427 91),(R (R (R Z2873 u117 117) u120 120) u127 127),Z5688⟩,⟨(R Z462 u14 14),(R u53 Z1879 53),Z3352,Z6080⟩,⟨(R u7 Z723 7),(R Z2160 u58 58),Z3780,(R Z6480 u108 108)⟩,⟨Z1108,(R Z2477 u64 64),(R (R Z5128 u20 20) u84 84),(R Z7729 u108 108)⟩⟩,⟨⟨Z247,(R u63 Z1562 63),(R u121 Z2962 121),(R (R Z5744 u56 56) u120 120)⟩,⟨(R u107 (R u91 Z529 91) 107),(R Z1976 u98 98),Z3430,Z6184⟩,⟨Z811,Z2257,Z3863,Z6592⟩,⟨(R u7 Z1149 7),Z2560,Z5239,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1641,(R (R Z3120 u108 108) u123 123),Z5823⟩,⟨(R (R Z594 u80 80) u108 108),(R u99 (R u71 Z2022 71) 99),Z3564,Z6260⟩,⟨Z909,Z2346,Z4774,(R Z6972 u28 28)⟩,⟨(R (R Z1207 u20 20) u56 56),Z2666,Z5275,(R (R Z1207 u20 20) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1369 91),(R u62 (R u53 Z2781 53) 62),(R (R Z5614 u56 56) u120 120)⟩,⟨Z387,(R u99 (R Z1814 u67 67) 99),(R u126 Z3302 126),(R Z5992 u28 28)⟩,⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R u121 (R u107 Z2123 107) 121),Z3733,Z6404⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z2423 u43 43),(R (R Z4886 u56 56) u120 120),(R Z7502 u28 28)⟩⟩,⟨⟨(R u65 Z67 65),Z1458,(R u57 Z2940 57),Z5709⟩,⟨(R u78 Z479 78),(R (R Z1921 u69 69) u117 117),Z3376,(R Z6112 u80 80)⟩,⟨(R u71 Z746 71),(R Z2185 u108 108),Z3803,Z6500⟩,⟨(R Z1127 u94 94),(R (R Z2503 u80 80) u108 108),(R (R (R (R Z5145 u20 20) u56 56) u84 84) u120 120),(R Z7793 u108 108)⟩⟩,⟨⟨(R u78 Z287 78),Z1582,(R u126 (R u121 Z2996 121) 126),Z5762⟩,⟨Z547,(R u7 Z1987 7),Z3469,Z6200⟩,⟨(R u65 Z843 65),Z2261,Z3874,(R Z6628 u98 98)⟩,⟨(R u71 Z1165 71),(R Z2607 u98 98),Z5251,(R u71 Z1165 71)⟩⟩,⟨⟨Z334,(R (R Z1656 u80 80) u94 94),(R u62 Z3191 62),(R (R Z5835 u56 56) u120 120)⟩,⟨Z599,(R Z2053 u56 56),Z3589,Z6284⟩,⟨(R (R Z916 u84 84) u90 90),(R u62 Z2356 62),Z4830,Z7042⟩,⟨(R (R Z1230 u84 84) u120 120),Z2694,Z5290,(R (R Z1230 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u91 Z1375 91),(R u126 Z2815 126),Z5653⟩,⟨(R u65 Z418 65),Z1833,Z3318,(R Z6016 u108 108)⟩,⟨(R u7 Z707 7),Z2136,Z3754,(R Z6436 u108 108)⟩,⟨Z1077,(R u107 Z2438 107),(R (R Z5062 u20 20) u84 84),(R (R Z7593 u28 28) u108 108)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z1471 u30 30) u61 61),(R u57 Z2947 57),Z5725⟩,⟨Z493,Z1928,Z3386,(R Z6132 u28 28)⟩,⟨(R Z754 u80 80),(R u107 (R u99 Z2226 99) 107),Z3833,Z6524⟩,⟨(R u7 Z1135 7),(R u57 Z2509 57),(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120),Z7836⟩⟩,⟨⟨(R u78 Z293 78),(R u91 Z1591 91),(R u63 (R u57 Z3029 57) 63),(R (R Z5771 u56 56) u120 120)⟩,⟨Z555,(R u71 Z2007 71),Z3501,Z6224⟩,⟨(R u65 Z851 65),Z2310,Z3878,Z6672⟩,⟨(R u71 Z1172 71),(R Z2612 u98 98),Z5262,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z339 7),(R u99 (R u65 Z1700 65) 99),(R u126 Z3198 126),(R (R Z5850 u56 56) u120 120)⟩,⟨(R (R Z623 u5 5) u14 14),Z2074,Z3616,(R Z6304 u80 80)⟩,⟨(R (R (R Z942 u3 3) u20 20) u27 27),(R u126 Z2377 126),Z4847,Z7166⟩,⟨Z1235,(R (R Z2717 u84 84) u120 120),(R (R Z5304 u56 56) u120 120),Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u91 Z1391 91) u123 123),Z2825,Z5670⟩,⟨(R u65 Z431 65),(R u99 Z1854 99),Z3326,(R Z6044 u80 80)⟩,⟨(R u7 Z716 7),Z2151,Z3762,(R Z6456 u28 28)⟩,⟨Z1088,Z2461,(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120),Z7704⟩⟩,⟨⟨Z185,(R Z1497 u94 94),(R u121 Z2958 121),Z5733⟩,⟨(R (R (R Z518 u3 3) u27 27) u43 43),Z1954,Z3424,Z6160⟩,⟨(R Z779 u14 14),Z2253,Z3859,(R Z6568 u28 28)⟩,⟨(R u7 Z1143 7),(R u121 Z2541 121),(R (R (R (R Z5180 u20 20) u56 56) u84 84) u120 120),(R Z7845 u108 108)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5786 u56 56) u120 120)⟩,⟨Z574,(R u99 (R u71 Z2016 71) 99),Z3545,Z6244⟩,⟨Z859,(R Z2320 u61 61),Z3882,Z6708⟩,⟨Z1182,(R u99 Z2649 99),Z5270,Z1182⟩⟩,⟨⟨(R u7 Z343 7),Z1729,(R u126 Z3207 126),Z5960⟩,⟨(R u78 Z632 78),(R Z2082 u120 120),Z3689,(R Z6328 u80 80)⟩,⟨Z1023,(R u126 Z2388 126),Z4862,Z7227⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u53 Z2735 53),Z5514,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u26 Z1312 26) u28 28) u58 58),Z2772,Z5544⟩,⟨(R u71 Z366 71),(R u107 (R u99 Z1799 99) 107),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5980⟩,⟨(R u78 Z687 78),(R u121 Z2117 121),Z3712,Z6368⟩,⟨Z1054,Z2401,(R (R Z4880 u56 56) u120 120),(R (R Z7358 u28 28) u108 108)⟩⟩,⟨⟨(R u65 Z63 65),(R u91 Z1430 91),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5690 u56 56) u120 120)⟩,⟨(R u78 Z467 78),(R u53 Z1885 53),Z3357,Z6092⟩,⟨(R u7 Z725 7),(R Z2161 u58 58),Z3782,Z6484⟩,⟨Z1114,(R Z2478 u64 64),(R (R Z5131 u20 20) u84 84),(R (R (R Z7744 u28 28) u98 98) u108 108)⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),(R u63 Z1563 63),(R u121 Z2963 121),Z5745⟩,⟨(R u107 (R u91 Z535 91) 107),Z1977,Z3437,Z6188⟩,⟨(R u1 Z814 1),Z2258,Z3866,Z6596⟩,⟨(R u71 Z1158 71),(R Z2581 u58 58),Z5241,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z331 71),Z1650,(R (R Z3121 u108 108) u123 123),(R (R Z5825 u56 56) u120 120)⟩,⟨(R (R Z595 u80 80) u108 108),(R u71 Z2023 71),Z3566,Z6272⟩,⟨(R (R Z911 u84 84) u90 90),Z2348,Z4778,(R (R Z6997 u28 28) u108 108)⟩,⟨Z1210,Z2668,Z5285,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1370 91),(R u62 Z2789 62),Z5625⟩,⟨(R u1 Z389 1),Z1818,(R u126 Z3303 126),Z5996⟩,⟨(R (R u78 Z703 78) u94 94),(R u121 (R u107 Z2125 107) 121),Z3735,Z6408⟩,⟨(R (R Z1074 u69 69) u117 117),(R u107 Z2428 107),Z4887,(R (R Z7527 u28 28) u108 108)⟩⟩,⟨⟨(R u65 Z69 65),Z1461,(R u57 Z2941 57),Z5710⟩,⟨Z481,(R (R Z1923 u69 69) u117 117),Z3382,Z6120⟩,⟨(R u71 Z748 71),(R (R Z2186 u98 98) u108 108),Z3806,Z6512⟩,⟨(R Z1128 u94 94),(R Z2504 u80 80),(R (R Z5149 u20 20) u84 84),(R Z7811 u98 98)⟩⟩,⟨⟨(R u78 Z288 78),(R u91 Z1584 91),(R u126 (R u121 Z2997 121) 126),(R (R Z5765 u56 56) u120 120)⟩,⟨Z548,(R u7 Z1992 7),Z3471,Z6212⟩,⟨(R u65 Z845 65),Z2262,Z3875,Z6656⟩,⟨(R u71 Z1167 71),Z2608,Z5256,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1658 u80 80) u94 94),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5840 u56 56) u120 120)⟩,⟨Z618,Z2061,Z3591,Z6292⟩,⟨Z917,(R u62 Z2360 62),(R (R Z4835 u56 56) u120 120),Z7044⟩,⟨(R (R Z1231 u84 84) u120 120),Z2695,(R (R Z5295 u56 56) u120 120),(R (R Z1231 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u91 Z1384 91),(R u126 Z2816 126),Z5664⟩,⟨(R u65 Z422 65),Z1835,Z3319,Z6020⟩,⟨(R u7 Z710 7),Z2145,Z3756,Z6440⟩,⟨Z1079,(R u107 Z2440 107),(R (R Z5063 u20 20) u84 84),(R Z7633 u28 28)⟩⟩,⟨⟨(R Z163 u3 3),Z1487,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5726⟩,⟨(R (R Z514 u3 3) u27 27),Z1931,Z3388,Z6136⟩,⟨Z764,(R u107 (R u99 Z2230 99) 107),Z3835,Z6532⟩,⟨(R u7 Z1137 7),(R u57 (R u53 Z2512 53) 57),(R (R (R (R Z5169 u20 20) u56 56) u84 84) u120 120),(R Z7838 u108 108)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1603 u127 127),Z3071,Z5772⟩,⟨Z557,(R u99 (R u71 Z2010 71) 99),Z3503,Z6232⟩,⟨(R u65 Z853 65),(R Z2316 u61 61),Z3879,Z6680⟩,⟨(R u71 Z1174 71),Z2613,(R (R Z5265 u56 56) u120 120),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z340 7),(R u99 (R u65 Z1701 65) 99),(R u126 Z3200 126),(R (R Z5860 u56 56) u120 120)⟩,⟨(R u78 Z626 78),(R Z2077 u120 120),Z3620,(R Z6308 u80 80)⟩,⟨(R u91 Z954 91),(R u126 Z2380 126),Z4853,(R Z7169 u108 108)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z2718 u84 84) u120 120),Z5305,(R u57 (R u26 Z1242 26) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u91 Z1392 91) u123 123),(R u63 (R u53 Z2836 53) 63),Z5680⟩,⟨Z436,Z1863,Z3337,Z6052⟩,⟨(R u7 Z719 7),Z2154,Z3763,Z6460⟩,⟨(R Z1101 u30 30),Z2463,(R (R (R (R Z5112 u20 20) u56 56) u84 84) u120 120),(R (R Z7708 u98 98) u108 108)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),(R Z1498 u94 94),(R u121 Z2959 121),(R (R Z5735 u56 56) u120 120)⟩,⟨(R (R (R Z519 u3 3) u27 27) u43 43),Z1966,Z3425,Z6168⟩,⟨(R Z780 u14 14),Z2254,Z3860,Z6580⟩,⟨(R u7 Z1145 7),(R u121 Z2542 121),(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120),(R Z7850 u108 108)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64),Z5818⟩,⟨Z580,(R u71 Z2018 71),Z3548,Z6248⟩,⟨Z864,Z2336,Z3883,Z6712⟩,⟨Z1196,(R u99 Z2655 99),Z5271,Z1196⟩⟩,⟨⟨(R u7 Z344 7),Z1736,(R u126 (R Z3210 u94 94) 126),Z5964⟩,⟨(R u78 Z635 78),Z2083,Z3696,(R Z6332 u80 80)⟩,⟨(R u53 Z1027 53),(R u126 (R u78 Z2390 78) 126),Z4863,Z7242⟩,⟨(R u121 Z1279 121),(R u53 Z2738 53),(R (R Z5518 u56 56) u120 120),(R u121 Z1279 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15714 ok15714)
