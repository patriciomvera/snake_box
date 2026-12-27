import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s28772 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119852807651339) (lf 90117) (lf 90117)) (node (lf 125355869642914) (lf 8412553067204515938358) (lf 125355869642914) (lf 125355869642914)) (node (lf 50032947060803) (lf 693629115311538184) (lf 50032947060803) (lf 50032947060803)) (lf 17248936113)) (node (node (lf 900799099506311300) (lf 7822194189957278826520) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460010125) (lf 8486511190180933402696) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 765688908372852748) (lf 1728595) (lf 1728595)) (lf 1810621)) (node (node (lf 7748434236364146507923) (lf 954863182198259752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1103490769484300296) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 792718202718519322) (lf 1810525) (lf 1810525)) (lf 3211569)) (node (node (lf 120407194820755) (lf 7822320301741961707564) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161633475) (lf 1103473179177041956) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304034852) (lf 855775195645329446) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391845))) (node (node (node (lf 1335431) (lf 981886979388424203) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 125356540198966) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458639373) (lf 7010555456314998652936) (lf 51132458639373) (lf 51132458639373)) (lf 2007267)) (node (node (lf 112161729937549) (lf 8486340027006813945880) (lf 112161729937549) (lf 112161729937549)) (node (lf 7449600047) (lf 119860458373196) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400518164) (lf 891800697082265620) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3178761)) (node (node (lf 116558434312324) (lf 125351036977192) (lf 116558434312324) (lf 116558434312324)) (node (lf 34638576050203) (lf 882782501033508876) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 91270203244582) (lf 14832804045) (lf 14832804045)) (lf 3506491)) (node (node (lf 4228112411) (lf 123156845821996) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 1103490771497566246) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 101166881636400) (lf 127008828350631) (lf 127008828350631)) (lf 3391859))) (node (node (node (lf 4630814725) (lf 981901273039798283) (lf 4630814725) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 123157785346106) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 74773770731528) (lf 6375989323) (lf 6375989323)) (lf 2007269)) (node (node (lf 1695903) (lf 119856968712216) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 9150611997831264501844) (lf 11879702701) (lf 11879702701)) (node (lf 122059885166742) (lf 999880487445659668) (lf 122059885166742) (lf 122059885166742)) (lf 3162391)) (node (node (lf 12282159251) (lf 1008922871206674472) (lf 12282159251) (lf 12282159251)) (node (lf 12685107373) (lf 101165002874900) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457348696) (lf 891817190561988670) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227975)) (node (node (lf 123705863905425) (lf 918844280247222324) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630279) (lf 12349038696) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 999907981276201030) (lf 66527500738633) (lf 66527500738633)) (lf 3506557))) (node (node (node (lf 1122439) (lf 15301640203) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 14630469696) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101190349) (lf 8781316788803793485836) (lf 15101190349) (lf 15101190349)) (lf 1693419988130267224)) (node (node (lf 1450129) (lf 11543085096) (lf 1450129) (lf 1450129)) (node (lf 1387172460461703188) (lf 9150621013826612281444) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12691900403601361141784) (lf 891795195497594902) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3195173)) (node (node (lf 101715631349909) (lf 837764092583641132) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015575691422) (lf 134700241584150) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789635) (lf 101166076461092) (lf 15369789635) (lf 15369789635)) (lf 3342681)) (node (node (lf 12013854883) (lf 1117009263874179124) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 7305541231908302716936) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693613) (lf 909835982286176326) (lf 7315693613) (lf 7315693613)) (lf 116553870016523)))) (node (node (node (node (lf 155659) (lf 1105972) (lf 155659) (lf 155659)) (node (lf 125355869642884) (lf 12214337590) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410416455883) (lf 855771899257929736) (lf 120410416455883) (lf 120410416455883)) (lf 1007735)) (node (node (lf 221195) (lf 94568200896536) (lf 221195) (lf 221195)) (node (lf 846771849111306380) (lf 9150611991234194735176) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916739) (lf 101164465717260) (lf 14295916739) (lf 14295916739)) (lf 2105569)) (node (node (lf 5704458261) (lf 1116992771199516712) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651925142) (lf 666609718516678668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761947) (lf 8191210137324945391642) (lf 761947) (lf 761947)) (lf 3391797)) (node (node (lf 119857371898002) (lf 109962706092076) (lf 119857371898002) (lf 119857371898002)) (node (lf 55530505150531) (lf 1103489671851704356) (lf 55530505150531) (lf 55530505150531)) (node (lf 1099004218327990436) (lf 999890383050309670) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539301))) (node (node (node (lf 1597603) (lf 12483354682) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 1116994970222854202) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601103884) (lf 101164197412872) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 2023635)) (node (node (lf 647185) (lf 8265042148516679974936) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 9150611993433217990732) (lf 16040468655) (lf 16040468655)) (node (lf 1098999269653364884) (lf 828753600833699860) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293449)) (node (node (lf 84022336846697872777953286) (lf 1008916274136809512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105016045559963) (lf 999876091345354764) (lf 105016045559963) (lf 105016045559963)) (node (lf 1576312652513886238) (lf 93469226500138) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3350935)) (node (node (lf 6375858207) (lf 126455380754476) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853765) (lf 1103486373719425066) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805189808295) (lf 891809490222497840) (lf 135805189808295) (lf 135805189808295)) (lf 3424633))) (node (node (node (lf 13221568645) (lf 1117009264881107028) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 136351925076026) (lf 11745468587) (lf 11745468587)) (node (lf 7449862223) (lf 6051198665889813790732) (lf 7449862223) (lf 7449862223)) (lf 8121147447)) (node (node (lf 1140957193) (lf 123155503644696) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 136353669906516) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568218308758) (lf 8191048005539336503318) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293463)) (node (node (lf 13745439023113) (lf 14227767336) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244527) (lf 1103490770289606676) (lf 35738356244527) (lf 35738356244527)) (node (lf 193520556802136) (lf 107762877661252) (lf 193520556802136) (lf 193520556802136)) (lf 3162443)) (node (node (lf 123156108132496) (lf 1026930672914726964) (lf 123156108132496) (lf 123156108132496)) (node (lf 12027736546106405347334) (lf 134703328460868) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13282128667113555558440) (lf 111063023288394) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 83571943735320))) (node (node (node (lf 1122313) (lf 16643981323) (lf 1122313) (lf 1122313)) (node (lf 11068262641749675245580) (lf 16643981376) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1843407) (lf 828747003226963980) (lf 1843407) (lf 1843407)) (lf 140754200461496)) (node (node (lf 1812127763) (lf 109955995041832) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 134703328747588) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961242) (lf 82470352125974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227943)) (node (node (lf 720660063086346376) (lf 1008900880973856812) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 175926223028272) (lf 134700509888538) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 90166933520420) (lf 15504007331) (lf 15504007331)) (lf 3490139)) (node (node (lf 8338730055520019054755) (lf 14630469684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 828743704423596040) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648378493358686254) (lf 999907975907491910) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 94561490010123)))) (node (node (node (node (lf 548883) (lf 954863182198259723) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 112162400469046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198019) (lf 828752500516749320) (lf 13893198019) (lf 13893198019)) (lf 1007715)) (node (node (lf 5167751181) (lf 1116976278525083672) (lf 5167751181) (lf 5167751181)) (node (lf 3288719399) (lf 136352864600136) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 999876089399148556) (lf 1728659) (lf 1728659)) (lf 3252619)) (node (node (lf 83418980840614172431630340) (lf 954865381221548072) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136901614297241) (lf 134700912967692) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241820749) (lf 101166076919844) (lf 6241820749) (lf 6241820749)) (lf 3522869)) (node (node (lf 1812111373) (lf 8265096202707324796972) (lf 1812111373) (lf 1812111373)) (node (lf 55531042086981) (lf 1103503965503078436) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 101166478983210) (lf 61029942616103) (lf 61029942616103)) (lf 3342697))) (node (node (node (lf 1409359877) (lf 954873077803057163) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 9150503897146556252218) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 855758702970912776) (lf 112713566560397) (lf 112713566560397)) (lf 1728691)) (node (node (lf 1187975) (lf 8412634115505134338072) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 8265123246295321624660) (lf 12819226791) (lf 12819226791)) (node (lf 14967005383) (lf 855785094202769428) (lf 14967005383) (lf 14967005383)) (lf 3244301)) (node (node (lf 10256632915856606773254) (lf 13422362664) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276715) (lf 1103466581033435156) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321435) (lf 96767761514544) (lf 15101321435) (lf 15101321435)) (lf 3506497)) (node (node (lf 14966595743) (lf 12214255668) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 134701986283568) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108012517094375590) (lf 891817192172601406) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539321))) (node (node (node (lf 11074183301) (lf 1026940568519524363) (lf 11074183301) (lf 11074183301)) (node (lf 12550791339) (lf 1117004865827602496) (lf 12550791339) (lf 12550791339)) (node (lf 1958095) (lf 828743704692031500) (lf 1958095) (lf 1958095)) (lf 2023655)) (node (node (lf 10805715085) (lf 136349643374616) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 125358956118106) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 738672808166719510) (lf 66526426865737) (lf 66526426865737)) (lf 3490073)) (node (node (lf 1261056275853246472) (lf 1035951066443415592) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 96111964126363120197550110) (lf 1103512760522489876) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490593) (lf 10738270296) (lf 141302345490593) (lf 141302345490593)) (lf 3457357)) (node (node (lf 2617548835) (lf 954875276826345524) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 1103512763877933126) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040681643) (lf 122058139566174) (lf 16040681643) (lf 16040681643)) (lf 1008889888475185176))) (node (node (node (lf 79791760533807327459983364) (lf 954846689523728408) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915728511147) (lf 8265096218100487585864) (lf 103915728511147) (lf 103915728511147)) (node (lf 1843405) (lf 855771899526365196) (lf 1843405) (lf 1843405)) (lf 1007709)) (node (node (lf 10403094675) (lf 123151745187880) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 1103464381204840456) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510733373595) (lf 855771900465889306) (lf 121510733373595) (lf 121510733373595)) (lf 3457321)) (node (node (lf 828750302635262088) (lf 8412535047308448284716) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 5033746499) (lf 16443179168) (lf 5033746499) (lf 5033746499)) (node (lf 59930430972003) (lf 855785095410728998) (lf 59930430972003) (lf 59930430972003)) (lf 3342687)) (node (node (lf 55528357437477) (lf 1117018059967332404) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745161) (lf 666607518621007880) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958119) (lf 122052770775128) (lf 1958119) (lf 1958119)) (lf 954857684640038923)))) (node (node (node (node (lf 1204357) (lf 12214255627) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 8265123229802647207990) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 7305658325498614562824) (lf 1679437) (lf 1679437)) (lf 811059)) (node (node (lf 112711552835717) (lf 7379535382582227583000) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 116561923440716) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 675621313871790100) (lf 48933972254741) (lf 48933972254741)) (lf 3449251)) (node (node (lf 954846693886673028) (lf 1116994970222805032) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136351858475160) (lf 134702523580428) (lf 136351858475160) (lf 136351858475160)) (node (lf 14832853205) (lf 792724804620124198) (lf 14832853205) (lf 14832853205)) (lf 3522871)) (node (node (lf 1279072873453092876) (lf 116559775957036) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 117111478853827) (lf 101166210785318) (lf 117111478853827) (lf 117111478853827)) (node (lf 65427854647335) (lf 909820589123387434) (lf 65427854647335) (lf 65427854647335)) (lf 3309935))) (node (node (node (lf 2483134469) (lf 954875276826345483) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 9150539925943575281722) (lf 57727649128457) (lf 57727649128457)) (node (lf 121509793800333) (lf 891787498916200456) (lf 121509793800333) (lf 121509793800333)) (lf 958565)) (node (node (lf 1302663) (lf 8412670144302153367576) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 8486511196778003169364) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966907031) (lf 882786896731209748) (lf 14966907031) (lf 14966907031)) (lf 3260687)) (node (node (lf 100615985504407) (lf 1035940071326973992) (lf 100615985504407) (lf 100615985504407)) (node (lf 855787295844221082) (lf 1103473178103300116) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967070927) (lf 111063023747146) (lf 14967070927) (lf 14967070927)) (lf 3195205)) (node (node (lf 12819095703) (lf 109955995140148) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 134703329247300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 1071961177267748926) (lf 57731273498665) (lf 57731273498665)) (lf 3391869))) (node (node (node (lf 73735) (lf 1035951068658057312) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 1117009263874179136) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 7453151215494289850380) (lf 14966972615) (lf 14966972615)) (lf 66528440295513)) (node (node (lf 11879456905) (lf 954857684640038952) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 9150612004428334268512) (lf 12550824099) (lf 12550824099)) (node (lf 53332287234073) (lf 101165136805910) (lf 53332287234073) (lf 53332287234073)) (lf 3391773)) (node (node (lf 88520954929289) (lf 15301640232) (lf 88520954929289) (lf 88520954929289)) (node (lf 860289795624386718) (lf 134702523662358) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1859683) (lf 765702102512386084) (lf 1859683) (lf 1859683)) (lf 3490133)) (node (node (lf 11476967587) (lf 13690830900) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 134706147213416) (lf 15503843527) (lf 15503843527)) (node (lf 15973564586) (lf 8191246189211708604484) (lf 15973564586) (lf 15973564586)) (lf 3489988619))) (node (node (node (lf 110511187370117) (lf 10200875032) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460059277) (lf 116561655005256) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101141137) (lf 738667310608580620) (lf 15101141137) (lf 15101141137)) (lf 2105565)) (node (node (lf 12013723795) (lf 426024) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 1103478674856214536) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253867210) (lf 828753601236353050) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391789)) (node (node (lf 3959644179) (lf 9150422824656682041388) (lf 3959644179) (lf 3959644179)) (node (lf 15235326147) (lf 107762877947972) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280644) (lf 101166210547750) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490145)) (node (node (lf 88255274378863047984037892) (lf 16643981364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490495625) (lf 7305586267904576503816) (lf 13490495625) (lf 13490495625)) (lf 16040911023) (lf 100059182432267))))) (node (node (node (node (node (lf 155653) (lf 123151745187851) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 9150422830154240180278) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 747685508200841224) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1958065)) (node (node (lf 900803497552822404) (lf 8264916047727113371672) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 846773498580123812) (lf 9150593976835685220424) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107603027) (lf 792710506137124876) (lf 6107603027) (lf 6107603027)) (lf 140753864720572)) (node (node (lf 1220629) (lf 1008906378532012072) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 134699301928968) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321755) (lf 101165405241370) (lf 6510321755) (lf 6510321755)) (lf 3244337)) (node (node (lf 120409073901723) (lf 8265042159511796252716) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235375299) (lf 1103478676735262756) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 891803991590617126) (lf 125909316706469) (lf 125909316706469)) (lf 3424613))) (node (node (node (lf 1597575) (lf 1026922976333217803) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 126456051843126) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928551661581) (lf 855785093397463048) (lf 59928551661581) (lf 59928551661581)) (lf 2007251)) (node (node (lf 112161729912964) (lf 102264782405656) (lf 112161729912964) (lf 112161729912964)) (node (lf 11879702699) (lf 8412724216084984234060) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 87970863054868) (lf 117112149942421) (lf 117112149942421)) (lf 3211529)) (node (node (lf 1237015) (lf 524328) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 891789700288266252) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826911) (lf 91270203375654) (lf 1826911) (lf 1826911)) (lf 3244351)) (node (node (lf 6375596059) (lf 8486529189186280128556) (lf 6375596059) (lf 6375596059)) (node (lf 117111747322053) (lf 134701315194918) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941383) (lf 101166881767472) (lf 135805726941383) (lf 135805726941383)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 1008922873824018516) (lf 9463472261) (lf 9463472261)) (node (lf 10994520702001000833034) (lf 8486529196882861523002) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449731147) (lf 5534689831825006821388) (lf 7449731147) (lf 7449731147)) (lf 2007253)) (node (node (lf 1695919) (lf 8412724187497681911832) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 125358553464916) (lf 11879686289) (lf 11879686289)) (node (lf 135254830104726) (lf 81370840498196) (lf 135254830104726) (lf 135254830104726)) (lf 3211543)) (node (node (lf 12282224791) (lf 1026937269984591912) (lf 12282224791) (lf 12282224791)) (node (lf 12685099180) (lf 1103486372243030036) (lf 12685099180) (lf 12685099180)) (node (lf 1585320401457348696) (lf 104464342777918) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260743)) (node (node (lf 88521290481808) (lf 954873077803057204) (lf 88521290481808) (lf 88521290481808)) (node (lf 12027628456416746422278) (lf 1103489673596534846) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500738601) (lf 108864000032838) (lf 66527500738601) (lf 66527500738601)) (lf 3539325))) (node (node (node (lf 1237127) (lf 15436144742) (lf 1237127) (lf 1237127)) (node (lf 59926672416805) (lf 15033172032) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695949) (lf 675616915825278988) (lf 1695949) (lf 1695949)) (lf 140754200477940)) (node (node (lf 1204243) (lf 100059182432296) (lf 1204243) (lf 1204243)) (node (lf 11363716796102272647188) (lf 126459138850916) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691900407449987383320) (lf 891795196571336726) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3227941)) (node (node (lf 101715094446217) (lf 900814488306352172) (lf 101715094446217) (lf 101715094446217)) (node (lf 860289795624386718) (lf 134702523695130) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789603) (lf 891802892078989348) (lf 15369789603) (lf 15369789603)) (lf 3359067)) (node (node (lf 15235080355) (lf 14227767348) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 630578720528236552) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315497005) (lf 909835983359918150) (lf 7315497005) (lf 7315497005)) (lf 119852807553035)))) (node (node (node (node (lf 286731) (lf 425995) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 8412616117599299239990) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 891800696276959240) (lf 13893214411) (lf 13893214411)) (lf 974947)) (node (node (lf 352267) (lf 837753097467363352) (lf 352267) (lf 352267)) (node (lf 846773498580074636) (lf 125357748158536) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916691) (lf 101164465848332) (lf 14295916691) (lf 14295916691)) (lf 3187075)) (node (node (lf 46732801155093) (lf 12214255656) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 1103463281961631756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 909811793030365210) (lf 6510321749) (lf 6510321749)) (lf 3424565)) (node (node (lf 119859250970779) (lf 7822338316140471222316) (lf 119859250970779) (lf 119859250970779)) (node (lf 46734412161093) (lf 1103490771363348516) (lf 46734412161093) (lf 46734412161093)) (node (lf 134155788124324) (lf 91266445148198) (lf 134155788124324) (lf 134155788124324)) (lf 3359079))) (node (node (node (lf 873787397950718084) (lf 12482723851) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727112241189) (lf 12482773050) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980293) (lf 1071957875511640072) (lf 13758980293) (lf 13758980293)) (lf 2023603)) (node (node (lf 385055) (lf 8486403077401597247512) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 125358016593996) (lf 11745452199) (lf 11745452199)) (node (lf 1098995421161226388) (lf 7453250299084138692628) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326217)) (node (node (lf 10256524826167014998022) (lf 1026930672914726952) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 103916399648939) (lf 134699570495500) (lf 103916399648939) (lf 103916399648939)) (node (lf 12913153249393756454942) (lf 101166882226224) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3375425)) (node (node (lf 10805829787) (lf 136350985551916) (lf 10805829787) (lf 10805829787)) (node (lf 125907571875973) (lf 134701583630378) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720846534) (lf 909823887658270768) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 14227767303) (lf 10000375941) (lf 10000375941)) (node (lf 11611234467) (lf 981894675969933376) (lf 11611234467) (lf 11611234467)) (node (lf 1695947) (lf 6124985642184786214924) (lf 1695947) (lf 1695947)) (lf 16712130791)) (node (node (lf 3288473613) (lf 125354526933016) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 8486511200076538052698) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332425) (lf 101165808402454) (lf 53332287332425) (lf 53332287332425)) (lf 3326231)) (node (node (lf 48929945346069) (lf 1008926169741606952) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356244511) (lf 134700107235348) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321437) (lf 108862389289030) (lf 15101321437) (lf 15101321437)) (lf 3195211)) (node (node (lf 1008894837821472912) (lf 1035937872303685684) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027736546106338197510) (lf 134703328591940) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757233557544) (lf 122058139484248) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 83571943833624))) (node (node (node (lf 40133852209157) (lf 774702701744554008) (lf 40133852209157) (lf 40133852209157)) (node (lf 11068532857727317475340) (lf 8265060189303468556360) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101173961) (lf 7453178237092054122508) (lf 15101173961) (lf 15101173961)) (lf 1007707)) (node (node (lf 3422740499) (lf 112155286732840) (lf 3422740499) (lf 3422740499)) (node (lf 11437512784544503578662) (lf 16442679400) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584816600607743361050) (lf 1071939182068957206) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260711)) (node (node (lf 828750302635278484) (lf 1026915279751774252) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 21475369008) (lf 134701181567012) (lf 21475369008) (lf 21475369008)) (node (lf 1859779) (lf 828755801064947750) (lf 1859779) (lf 1859779)) (lf 3244383)) (node (node (lf 1351717) (lf 1026943867054456884) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 7305577260705321746440) (lf 57730333745221) (lf 57730333745221)) (node (lf 201218077605934) (lf 999910174259609674) (lf 201218077605934) (lf 201218077605934)) (lf 819749693805658123)))) (node (node (node (node (lf 548899) (lf 1026920777309929483) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 8265096208204882935862) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698537163) (lf 738665111585325064) (lf 14698537163) (lf 14698537163)) (lf 1007699)) (node (node (lf 81000834017446539126980612) (lf 10200973336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 8265096220299510841420) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 1071933684510818316) (lf 14698569923) (lf 14698569923)) (lf 3260675)) (node (node (lf 117108257235091) (lf 1008908577555300392) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416630936) (lf 1103472078054785036) (lf 12416630936) (lf 12416630936)) (node (lf 761941) (lf 891802896910827556) (lf 761941) (lf 761941)) (lf 3359031)) (node (node (lf 6241345557) (lf 8412670155297269645356) (lf 6241345557) (lf 6241345557)) (node (lf 97926090784102505085681668) (lf 134701181108260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 101166479114282) (lf 57731273252903) (lf 57731273252903)) (lf 3162479))) (node (node (node (lf 2483101701) (lf 13422362631) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 112162668904506) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832738501) (lf 7305793433487435923464) (lf 14832738501) (lf 14832738501)) (lf 1108019663920054450)) (node (node (lf 1302673) (lf 112160387203096) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 8486484175180238897236) (lf 16040452263) (lf 16040452263)) (node (lf 14967005335) (lf 101165002588180) (lf 14967005335) (lf 14967005335)) (lf 3162383)) (node (node (lf 87421443301523) (lf 954875276826345512) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015911211163) (lf 134700913033236) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 104465953980478) (lf 123710025195727) (lf 123710025195727)) (lf 3522881)) (node (node (lf 10671579287) (lf 954865381221548084) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 134701986414640) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720617126) (lf 104465953390654) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 14630838362) (lf 13221666949) (lf 13221666949)) (node (lf 12550758563) (lf 13690830912) (lf 12550758563) (lf 12550758563)) (node (lf 13893198023) (lf 7010429357724455305228) (lf 13893198023) (lf 13893198023)) (lf 16577781943)) (node (node (lf 11879456909) (lf 837764092583575592) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 126458467762266) (lf 12550856883) (lf 12550856883)) (node (lf 48933972287513) (lf 828753600967917590) (lf 48933972287513) (lf 48933972287513)) (lf 3195163)) (node (node (lf 88520954929301) (lf 15033172008) (lf 88520954929301) (lf 88520954929301)) (node (lf 11732412989545260630046) (lf 134700913049622) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101304993) (lf 130852622024792) (lf 15101304993) (lf 15101304993)) (lf 3490125)) (node (node (lf 2885984291) (lf 1008918473160097844) (lf 2885984291) (lf 2885984291)) (node (lf 15503794375) (lf 134703731114058) (lf 15503794375) (lf 15503794375)) (node (lf 15235375275) (lf 909831584239665214) (lf 15235375275) (lf 15235375275)) (lf 1116976279532273688))) (node (node (node (lf 79791760605864921497911300) (lf 1008889885857480728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 8412670170690432434248) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101173905) (lf 891800696545394700) (lf 15101173905) (lf 15101173905)) (lf 893021)) (node (node (lf 12013707411) (lf 125351036878888) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 134700912934920) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 891800697484918810) (lf 122610245066955) (lf 122610245066955)) (lf 3162411)) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 134702926397502) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971973) (lf 882806693175001126) (lf 59930430971973) (lf 59930430971973)) (lf 3408225)) (node (node (lf 55528894308389) (lf 15301640244) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 720658412878348296) (lf 13490512069) (lf 13490512069)) (node (lf 1958095) (lf 1071978764487606360) (lf 1958095) (lf 1958095)) (lf 981879282806915083)))) (node (node (node (node (lf 1335429) (lf 918836583665713163) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 119858981978166) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710789) (lf 828755799051681800) (lf 59928551710789) (lf 59928551710789)) (lf 679987)) (node (node (lf 94567664820356) (lf 7527109335172172431384) (lf 94567664820356) (lf 94567664820356)) (node (lf 7449468971) (lf 8265123241897275113548) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632900) (lf 693635712381304852) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3514795)) (node (node (lf 116558434312338) (lf 12482723880) (lf 116558434312338) (lf 116558434312338)) (node (lf 136351858475160) (lf 101164466003980) (lf 136351858475160) (lf 136351858475160)) (node (lf 14832853197) (lf 101166211137574) (lf 14832853197) (lf 14832853197)) (lf 3359035)) (node (node (lf 156136825323532) (lf 119858310889516) (lf 156136825323532) (lf 156136825323532)) (node (lf 125907571876035) (lf 134702523793446) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 999892582073565226) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342703))) (node (node (node (lf 4630618117) (lf 981896874993221643) (lf 4630618117) (lf 4630618117)) (node (lf 10920940892388331929636) (lf 116560715481146) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 990904631520952460) (lf 891787499989942280) (lf 990904631520952460) (lf 990904631520952460)) (lf 958549)) (node (node (lf 1433735) (lf 8486457120597125791768) (lf 1433735) (lf 1433735)) (node (lf 35737416572945) (lf 9150593983432754987092) (lf 35737416572945) (lf 35737416572945)) (node (lf 16577716375) (lf 891794095985967124) (lf 16577716375) (lf 16577716375)) (lf 3293455)) (node (node (lf 10671562903) (lf 1117004865827602472) (lf 10671562903) (lf 10671562903)) (node (lf 855787295844155546) (lf 1103475377126588436) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967070879) (lf 12349341784) (lf 14967070879) (lf 14967070879)) (lf 3342661)) (node (node (lf 14966579351) (lf 116553870213172) (lf 14966579351) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 134703463465030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 107764488273988) (lf 66527500755017) (lf 66527500755017)) (lf 3416479))) (node (node (node (lf 188423) (lf 1117015861950873696) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 14227767360) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 666609716570521612) (lf 16040714439) (lf 16040714439)) (lf 13872496543863466164312)) (node (node (lf 1187977) (lf 1008900880973791272) (lf 1187977) (lf 1187977)) (node (lf 12550824083) (lf 125359358771296) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769369) (lf 101165136936982) (lf 66526963769369) (lf 66526963769369)) (lf 3440925)) (node (node (lf 101715631349911) (lf 1117019159478976552) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015844192430) (lf 1103486372377247766) (lf 105015844192430) (lf 105015844192430)) (node (lf 6913040483) (lf 828759099465662500) (lf 6913040483) (lf 6913040483)) (lf 3539285)) (node (node (lf 12013838499) (lf 981901273039798324) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 5460866824533992112136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15168258218) (lf 891820485338775620) (lf 15168258218) (lf 15168258218)) (lf 102258474024971))) (node (node (node (lf 110511187435657) (lf 774702702281457688) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915728511141) (lf 8265123239698251857992) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646737) (lf 828753600296828940) (lf 1646737) (lf 1646737)) (lf 2105533)) (node (node (lf 14161207443) (lf 100059853537320) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 134702523547656) (lf 135802505339063) (lf 135802505339063)) (node (lf 999920078253867162) (lf 747682206444732442) (lf 999920078253867162) (lf 999920078253867162)) (lf 3457325)) (node (node (lf 6107127827) (lf 102266124582956) (lf 6107127827) (lf 6107127827)) (node (lf 13624729795) (lf 16442982488) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 999900283486847014) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3514795)) (node (node (lf 125905692565667) (lf 837769590544482358) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514207752328) (lf 675614716802023432) (lf 110514207752328) (lf 110514207752328)) (lf 16040911055) (lf 102258474123275))))) (node (node (node (node (node (lf 286725) (lf 125351036878859) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 102266795671606) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175202411205714526218) (lf 792721504474628104) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2105521)) (node (node (lf 900803498022609030) (lf 8412490000317058220056) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 792728653582860428) (lf 123158724870216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1745107) (lf 855785093665898508) (lf 1745107) (lf 1745107)) (lf 2105593)) (node (node (lf 3556941843) (lf 1026920777309929512) (lf 3556941843) (lf 3556941843)) (node (lf 7010591510958326464662) (lf 134699302060040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 101165405372442) (lf 6241869909) (lf 6241869909)) (lf 3309873)) (node (node (lf 120409073868947) (lf 8486403088396713525292) (lf 120409073868947) (lf 120409073868947)) (node (lf 8338874188302428700867) (lf 134702523777060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134155788370116) (lf 891803992664358950) (lf 134155788370116) (lf 134155788370116)) (lf 3457381))) (node (node (node (lf 1335443) (lf 1116994971229945914) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 136351656640566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285601153092) (lf 891813890416492552) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 2007219)) (node (node (lf 253969) (lf 10201071640) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 9150593979034708475980) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 828752501322055700) (lf 121510330671253) (lf 121510330671253)) (lf 3227913)) (node (node (lf 30238247673875) (lf 918844280247222312) (lf 30238247673875) (lf 30238247673875)) (node (lf 11585104751532957909018) (lf 134699570364428) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690034767) (lf 101166479573034) (lf 53332690034767) (lf 53332690034767)) (lf 3277119)) (node (node (lf 4228112407) (lf 9150611975841031946284) (lf 4228112407) (lf 4228112407)) (node (lf 125907840344261) (lf 134701315325990) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941351) (lf 855780693203468336) (lf 135805726941351) (lf 135805726941351)) (lf 3375481))) (node (node (node (lf 10000343173) (lf 1026937272333533268) (lf 10000343173) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 125356808634426) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989319) (lf 5682263784414951669772) (lf 6375989319) (lf 6375989319)) (lf 2023543)) (node (node (lf 927837191354318982) (lf 8486511163792654336024) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318457409680) (lf 9150621005030519259220) (lf 97318457409680) (lf 97318457409680)) (node (lf 135254024700054) (lf 7010456384819777716246) (lf 135254024700054) (lf 135254024700054)) (lf 3227927)) (node (node (lf 6715326495144419672198) (lf 1035944469373550632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 1103489670777962516) (lf 1564735) (lf 1564735)) (node (lf 193520556818524) (lf 1071961175657136190) (lf 193520556818524) (lf 193520556818524)) (lf 3293511)) (node (node (lf 1008894837821472912) (lf 981894675969933364) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98531217785703672605851654) (lf 134702925807678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139051561) (lf 1071965575314260038) (lf 57731139051561) (lf 57731139051561)) (lf 3383707))) (node (node (node (lf 1368199) (lf 15435874315) (lf 1368199) (lf 1368199)) (node (lf 59926672416781) (lf 15301640256) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101190345) (lf 6051225687487578062860) (lf 15101190345) (lf 15101190345)) (lf 1153058410315284664)) (node (node (lf 1543675923) (lf 102258474123304) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461588500) (lf 136354743648356) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 909809594007109654) (lf 1794139) (lf 1794139)) (lf 3162407)) (node (node (lf 101715631349897) (lf 918828887084269612) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926223028272) (lf 1103486372645683226) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892579) (lf 909817290588504100) (lf 1892579) (lf 1892579)) (lf 3391835)) (node (node (lf 12013887651) (lf 1008926169741606964) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745223) (lf 720657313366704136) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 999907975236354118) (lf 1957999) (lf 1957999)) (lf 126452897726504)))) (node (node (node (node (lf 548875) (lf 837769590141796363) (lf 548875) (lf 548875)) (node (lf 56628540153895) (lf 109963377180726) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980291) (lf 87970057748488) (lf 13758980291) (lf 13758980291)) (lf 974931)) (node (node (lf 614411) (lf 981868287690702872) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 9150620998433449492552) (lf 1433647) (lf 1433647)) (node (lf 1794259) (lf 891789697939456012) (lf 1794259) (lf 1794259)) (lf 3195139)) (node (node (lf 3556941829) (lf 102258876825640) (lf 3556941829) (lf 3556941829)) (node (lf 9076653869361651826838) (lf 666609718919331852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 999883785980543002) (lf 6510321741) (lf 6510321741)) (lf 3473717)) (node (node (lf 119859250946194) (lf 9150503889449974857772) (lf 119859250946194) (lf 119859250946194)) (node (lf 55530505183301) (lf 1103492970386636836) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 792726998811541546) (lf 1892455) (lf 1892455)) (lf 3457383))) (node (node (node (lf 1089541) (lf 123154362794048) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 109963645616186) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980237) (lf 7305766411889671651336) (lf 13758980237) (lf 13758980237)) (lf 1859795)) (node (node (lf 647199) (lf 9150485864056349065240) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 126457528238156) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 765693306419363860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765)) (node (node (lf 10256632912558071889926) (lf 1035937872303685672) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103916399648923) (lf 1071933685383413772) (lf 103916399648923) (lf 103916399648923)) (node (lf 1576312652513787934) (lf 891809493980594224) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3408193)) (node (node (lf 10805829783) (lf 837769590141796404) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 1103486374122078256) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846502) (lf 999895880608448560) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473785))) (node (node (node (lf 11074117765) (lf 14228185172) (lf 11074117765) (lf 11074117765)) (node (lf 12550774955) (lf 1008916274136809536) (lf 12550774955) (lf 12550774955)) (node (lf 1695943) (lf 6272559594774731063308) (lf 1695943) (lf 1695943)) (lf 2040055)) (node (node (lf 3288473609) (lf 9150620972045170425880) (lf 3288473609) (lf 3288473609)) (node (lf 3557187619) (lf 9150593986731289870426) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769429) (lf 891800697216483350) (lf 66526963769429) (lf 66526963769429)) (lf 3408153)) (node (node (lf 48929945346057) (lf 14630469672) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356211759) (lf 1103503964429336596) (lf 35738356211759) (lf 35738356211759)) (node (lf 17248821471) (lf 108862389420102) (lf 17248821471) (lf 17248821471)) (lf 3342667)) (node (node (lf 123156108083344) (lf 1117002666804314164) (lf 123156108083344) (lf 123156108083344)) (node (lf 113812943986883) (lf 134703462678598) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040878283) (lf 12348883032) (lf 16040878283) (lf 16040878283)) (lf 837753102634795032))) (node (node (node (lf 40134926082057) (lf 83566373699608) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532859376786243596) (lf 9150503904843137646664) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1679561) (lf 693631314334793740) (lf 1679561) (lf 1679561)) (lf 1007675)) (node (node (lf 5570224147) (lf 116553870114856) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578646) (lf 1103458883646619656) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350219) (lf 765699907918315546) (lf 122610379350219) (lf 122610379350219)) (lf 3309863)) (node (node (lf 828746454143238280) (lf 1116987273641361452) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4765294659) (lf 134701315784742) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 828759099599880230) (lf 1859747) (lf 1859747)) (lf 3277151)) (node (node (lf 55528894275619) (lf 1117015860944044084) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166948361) (lf 666607517547266056) (lf 48933166948361) (lf 48933166948361)) (node (lf 1648378493358686254) (lf 111057654448202) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 837764092583575563)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116992772206690358) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 8412670160794827784246) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698504387) (lf 828753600028393480) (lf 14698504387) (lf 14698504387)) (lf 1007667)) (node (node (lf 95117487743109) (lf 8412535036313332006936) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449485359) (lf 8412670172889455689804) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 720658413683654676) (lf 14698569875) (lf 14698569875)) (lf 3293443)) (node (node (lf 117108257235077) (lf 1026922976333217832) (lf 117108257235077) (lf 117108257235077)) (node (lf 16644513974) (lf 738667312957390860) (lf 16644513974) (lf 16644513974)) (node (lf 761933) (lf 90170691616804) (lf 761933) (lf 761933)) (lf 3408183)) (node (node (lf 156136825372692) (lf 8486457131592242069548) (lf 156136825372692) (lf 156136825372692)) (node (lf 97926681079912863791333380) (lf 1103512761596231716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 56631493189671) (lf 855777393594843178) (lf 56631493189671) (lf 56631493189671)) (lf 3211631))) (node (node (node (lf 4630585349) (lf 13422878792) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 8043735281518988918842) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758931085) (lf 882780299661443080) (lf 13758931085) (lf 13758931085)) (lf 2007157)) (node (node (lf 1433745) (lf 8043735262827291246616) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 119860995244116) (lf 16040583343) (lf 16040583343)) (node (lf 14161600663) (lf 101165002719252) (lf 14161600663) (lf 14161600663)) (lf 3211535)) (node (node (lf 100615582834835) (lf 1008918473160097832) (lf 100615582834835) (lf 100615582834835)) (node (lf 102816351084699) (lf 87970863341588) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321423) (lf 107764488863812) (lf 15101321423) (lf 15101321423)) (lf 3547567)) (node (node (lf 12819095707) (lf 1026922976333217844) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167502018) (lf 134702926594110) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755045) (lf 999903583229689918) (lf 66527500755045) (lf 66527500755045)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 1026943869403299936) (lf 13221798021) (lf 13221798021)) (node (lf 837765199746654370) (lf 981901273039798336) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972619) (lf 7231790286609372577804) (lf 14966972619) (lf 14966972619)) (lf 2023607)) (node (node (lf 1187981) (lf 94562295316520) (lf 1187981) (lf 1187981)) (node (lf 12282388643) (lf 136354072559706) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 765694405930991638) (lf 66526426865689) (lf 66526426865689)) (lf 3277083)) (node (node (lf 84122774184073) (lf 1035953265466703912) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911309487) (lf 1103472078725873686) (lf 105015911309487) (lf 105015911309487)) (node (lf 17248821409) (lf 828753601907441700) (lf 17248821409) (lf 17248821409)) (lf 3391829)) (node (node (lf 2886000675) (lf 1035940071326974004) (lf 2886000675) (lf 2886000675)) (node (lf 13893165251) (lf 16442523736) (lf 13893165251) (lf 13893165251)) (node (lf 15973761226) (lf 999903577189843006) (lf 15973761226) (lf 15973761226)) (lf 10201653272))) (node (node (node (lf 79791760605869319544422404) (lf 1026904284635398168) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103915460059301) (lf 8486457146985404858440) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679505) (lf 87970326183948) (lf 1679505) (lf 1679505)) (lf 1711434936395595868)) (node (node (lf 14161191059) (lf 126450682724392) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 1103472077786349576) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 909815095994433562) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 3959676955) (lf 7527109346167288709164) (lf 3959676955) (lf 3959676955)) (node (lf 13624713411) (lf 104464343064638) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 891813892429758502) (lf 57731139018789) (lf 57731139018789)) (lf 3440993)) (node (node (lf 55528894341157) (lf 1117019159478976564) (lf 55528894341157) (lf 55528894341157)) (node (lf 110514274869385) (lf 828744803935240200) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958063) (lf 130849266532440) (lf 1958063) (lf 1958063)) (lf 1008900880973791243)))) (node (node (node (node (lf 1597573) (lf 954865384644313146) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 8412724203990356328502) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 765686709349597192) (lf 42336231399437) (lf 42336231399437)) (lf 111830139851395718072385586)) (node (node (lf 112159850864772) (lf 7822257240352062128152) (lf 112159850864772) (lf 112159850864772)) (node (lf 4228243495) (lf 8412697194487219961932) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632852) (lf 101165808386068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3547567)) (node (node (lf 954846693886673028) (lf 112155286831144) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16644513944) (lf 855760903269236748) (lf 16644513944) (lf 16644513944)) (node (lf 15101305045) (lf 855775199403425830) (lf 15101305045) (lf 15101305045)) (lf 3391803)) (node (node (lf 1302559) (lf 8412724198492798189612) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 101166210834470) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 855785096081817648) (lf 131407143526599) (lf 131407143526599)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 13690830859) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 8265123232001670463546) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 909801897425715208) (lf 1695823) (lf 1695823)) (lf 958517)) (node (node (lf 1695879) (lf 9150539907251877609496) (lf 1695879) (lf 1695879)) (node (lf 11215841098488869093392) (lf 123159530176596) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16577519767) (lf 891794097059708948) (lf 16577519767) (lf 16577519767)) (lf 3326223)) (node (node (lf 12282175639) (lf 13690830888) (lf 12282175639) (lf 12282175639)) (node (lf 846779546229620890) (lf 1103478675661520916) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1008928926708908190) (lf 122058140024926) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162439)) (node (node (lf 14966841503) (lf 136347495432244) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 16443179096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500754985) (lf 107764488405060) (lf 66527500754985) (lf 66527500754985)) (lf 3441021))) (node (node (node (lf 319495) (lf 15033491552) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 1008926169741606976) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 8191020978444014092300) (lf 16040845519) (lf 16040845519)) (lf 1693419988264583272)) (node (node (lf 11879587985) (lf 1026915279751708712) (lf 11879587985) (lf 11879587985)) (node (lf 29140480991253) (lf 126458870415456) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426767385) (lf 855766398478565398) (lf 66526426767385) (lf 66526426767385)) (lf 3490077)) (node (node (lf 101715094462601) (lf 15435874344) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015844192414) (lf 1103489670912180246) (lf 105015844192414) (lf 105015844192414)) (node (lf 15504023779) (lf 792723700276658212) (lf 15504023779) (lf 15504023779)) (lf 3178841)) (node (node (lf 15235063971) (lf 1008922871206674484) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 720652915320127496) (lf 1646665) (lf 1646665)) (node (lf 130857051963562) (lf 999906875724726340) (lf 130857051963562) (lf 130857051963562)) (lf 112155286634507))) (node (node (node (lf 684626317392527492) (lf 7379472332187444281368) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390243469) (lf 119860189937736) (lf 97318390243469) (lf 97318390243469)) (node (lf 1843345) (lf 747674509863337996) (lf 1843345) (lf 1843345)) (lf 2007261)) (node (node (lf 12013756563) (lf 900819985864507432) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 1103486371437723656) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253801626) (lf 7453250302382673575962) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522861)) (node (node (lf 6107389979) (lf 1116987273641459756) (lf 6107389979) (lf 6107389979)) (node (lf 14161600707) (lf 134705073881182) (lf 14161600707) (lf 14161600707)) (node (lf 107598678058756990325784612) (lf 101166210678822) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3539297)) (node (node (lf 125905692565637) (lf 7822257256844736544822) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 720660611901636616) (lf 1663051) (lf 1663051)) (lf 16040911023) (lf 116557292929076))))) (node (node (node (node (node (lf 548869) (lf 136348502523956) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 900819985864589366) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 101165808287752) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 17181819056)) (node (node (lf 106507) (lf 9150359763266782461976) (lf 106507) (lf 106507)) (node (lf 846773498580123788) (lf 8486529204579442917448) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698586323) (lf 891813890684928012) (lf 14698586323) (lf 14698586323)) (lf 17249018081)) (node (node (lf 3556974613) (lf 1035927976698888232) (lf 3556974613) (lf 3556974613)) (node (lf 9076653869361651925158) (lf 1103512759717183496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869901) (lf 855768597501820954) (lf 6241869901) (lf 6241869901)) (lf 3375413)) (node (node (lf 102265185853586) (lf 9150485875051465343020) (lf 102265185853586) (lf 102265185853586)) (node (lf 1613893) (lf 1103486373316771876) (lf 1613893) (lf 1613893)) (node (lf 134155788370084) (lf 909818390100131878) (lf 134155788370084) (lf 134155788370084)) (lf 3506533))) (node (node (node (lf 1597587) (lf 12482723847) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 900822184887844922) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939107644646129676) (lf 101164197281800) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2023651)) (node (node (lf 385041) (lf 7822320290746845429784) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 123158993305676) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269653364932) (lf 738671708655091732) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3260681)) (node (node (lf 30238650343447) (lf 954873077803057192) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104749883086422042) (lf 76974069055500) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913153249393756454942) (lf 891806195445710890) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309887)) (node (node (lf 6375596055) (lf 125355869110316) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 1103512761730449446) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 891809489148756016) (lf 131407143297191) (lf 131407143297191)) (lf 3408249))) (node (node (node (lf 11074084997) (lf 1026937269984591883) (lf 11074084997) (lf 11074084997)) (node (lf 102816082665643) (lf 126456320278586) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 720657313635139596) (lf 7449731143) (lf 7449731143)) (lf 8121147495)) (node (node (lf 1187857) (lf 9150593950447406153752) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 126458065109076) (lf 1466419) (lf 1466419)) (node (lf 135254830006422) (lf 693636811892932630) (lf 135254830006422) (lf 135254830006422)) (lf 3277079)) (node (node (lf 1253401) (lf 1117009263874179112) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 882786899080019988) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818520) (lf 891820489096872004) (lf 193520556818520) (lf 193520556818520)) (lf 3342663)) (node (node (lf 123156108132504) (lf 1008916274136809524) (lf 123156108132504) (lf 123156108132504)) (node (lf 12027736542807803314182) (lf 1103490773510832196) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500509225) (lf 111063023157322) (lf 66527500509225) (lf 66527500509225)) (lf 123154362793995))) (node (node (node (lf 1630343) (lf 16644104312) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 15435874368) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695945) (lf 6272586616372495335436) (lf 1695945) (lf 1695945)) (lf 136905708437688)) (node (node (lf 1812111379) (lf 4295393320) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 136354877866086) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 999881586957287446) (lf 52232909840411) (lf 52232909840411)) (lf 3211559)) (node (node (lf 6789122479188201341064) (lf 954857684640104492) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 21475369022) (lf 1103489671180615706) (lf 21475369022) (lf 21475369022)) (node (lf 15504007363) (lf 999889283538681892) (lf 15504007363) (lf 15504007363)) (lf 3440987)) (node (node (lf 15235113123) (lf 1026940568519524404) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 6124985639985762959368) (lf 48933166964745) (lf 48933166964745)) (node (lf 201218077802542) (lf 108858631192646) (lf 201218077802542) (lf 201218077802542)) (lf 327691)))) (node (node (node (node (lf 286739) (lf 918834384642424843) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 8412634131997808754742) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698520779) (lf 87970057879560) (lf 14698520779) (lf 14698520779)) (lf 974899)) (node (node (lf 1155085) (lf 1026904284635496472) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 126457259802696) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 909804096448970764) (lf 1728707) (lf 1728707)) (lf 3227907)) (node (node (lf 5704687637) (lf 918836583665713192) (lf 5704687637) (lf 5704687637)) (node (lf 9076653868811560468630) (lf 693631316683603980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794717) (lf 84669375381530) (lf 794717) (lf 794717)) (lf 3506485)) (node (node (lf 981886983952621714) (lf 112161729380396) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 55531042054213) (lf 134701180977188) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 891813892698193962) (lf 61029942616135) (lf 61029942616135)) (lf 3309929))) (node (node (node (lf 872488965) (lf 524299) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 7822338323837052616762) (lf 57727649128487) (lf 57727649128487)) (node (lf 121509793849541) (lf 855758701897170952) (lf 121509793849541) (lf 121509793849541)) (lf 1859763)) (node (node (lf 81605370723245044590002182) (lf 109961363914776) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 136353133035596) (lf 16040452267) (lf 16040452267)) (node (lf 1098999269653250196) (lf 792714904183635988) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195149)) (node (node (lf 10256632915856673923078) (lf 1117002666804314152) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 103916399583387) (lf 1103464382010146836) (lf 103916399583387) (lf 103916399583387)) (node (lf 1576312102422429726) (lf 96767761383472) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3440961)) (node (node (lf 12819112095) (lf 1026920777309929524) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289221) (lf 1103489672657010736) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071983720075411622) (lf 96764003287088) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506553))) (node (node (node (lf 13221601413) (lf 14227767307) (lf 13221601413) (lf 13221601413)) (node (lf 11745452195) (lf 13422362688) (lf 11745452195) (lf 11745452195)) (node (lf 1827023) (lf 6493920523659648335884) (lf 1827023) (lf 1827023)) (lf 16712130743)) (node (node (lf 9731940489) (lf 126454038577176) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 123159932829786) (lf 3557187603) (lf 3557187603)) (node (lf 53332287332377) (lf 87970997272598) (lf 53332287332377) (lf 53332287332377)) (lf 3424537)) (node (node (lf 48929945329673) (lf 1026943867054456872) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356211743) (lf 134700107366420) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321377) (lf 111061412544586) (lf 15101321377) (lf 15101321377)) (lf 3391821)) (node (node (lf 1335331) (lf 13422362676) (lf 1335331) (lf 1335331)) (node (lf 13490512067) (lf 134703462809670) (lf 13490512067) (lf 13490512067)) (node (lf 16040878251) (lf 130854232637528) (lf 16040878251) (lf 16040878251)) (lf 954846692946640920))) (node (node (node (lf 79790579942186610048679940) (lf 837753097467265048) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318390292645) (lf 112163608428616) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758963857) (lf 101165808320524) (lf 13758963857) (lf 13758963857)) (lf 1007725)) (node (node (lf 10134659219) (lf 119852807651368) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 1103463281693196296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350171) (lf 101165808435226) (lf 122610379350171) (lf 122610379350171)) (lf 3326247)) (node (node (lf 828750302635278472) (lf 11543150636) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 5033730115) (lf 134701986873392) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 7010555472807673069606) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 29140078370853) (lf 15033172020) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 8191020976244990836744) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648378493358686254) (lf 1071967769371279434) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 918828887084204043)))) (node (node (node (node (lf 1106053) (lf 12214919222) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 116560447045686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300482) (lf 7010510420318724866056) (lf 981897982156300482) (lf 981897982156300482)) (lf 811091)) (node (node (lf 112711552868493) (lf 100065759117336) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 9150539935839179931724) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 828744804740546580) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 83572884127876) (lf 1035930175722176552) (lf 83572884127876) (lf 83572884127876)) (node (lf 136351858475160) (lf 765688910721662988) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101305051) (lf 90170691747876) (lf 15101305051) (lf 15101305051)) (lf 3424567)) (node (node (lf 156136825372684) (lf 9150539918246993887276) (lf 156136825372684) (lf 156136825372684)) (node (lf 97926681115941660810297348) (lf 1103478676869480486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029808136231) (lf 891806190613872682) (lf 61029808136231) (lf 61029808136231)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 13422362635) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 8412670162993851039802) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738445) (lf 882780300735184904) (lf 14832738445) (lf 14832738445)) (lf 991349)) (node (node (lf 1695889) (lf 8265096191712208519192) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 8412724220483030745172) (lf 1450033) (lf 1450033)) (node (lf 16577716423) (lf 855765298966937620) (lf 16577716423) (lf 16577716423)) (lf 3244303)) (node (node (lf 10268893331) (lf 1026932871938015272) (lf 10268893331) (lf 10268893331)) (node (lf 855787295844221098) (lf 1103472078591655956) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321375) (lf 108864000491590) (lf 15101321375) (lf 15101321375)) (lf 3178821)) (node (node (lf 14966579355) (lf 12482723892) (lf 14966579355) (lf 14966579355)) (node (lf 7822338331541218279556) (lf 104465953677374) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498697) (lf 104465953521726) (lf 57731273498697) (lf 57731273498697)) (lf 3375485))) (node (node (node (lf 1105927) (lf 1026943867054456843) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 1008922871206674496) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 7305577262904345001996) (lf 16040714443) (lf 16040714443)) (lf 2039929)) (node (node (lf 10805715081) (lf 918828887084204072) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 8486529217773582450784) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 792716003695263766) (lf 66526963769417) (lf 66526963769417)) (lf 3375389)) (node (node (lf 101715094462613) (lf 1117018059967332392) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911309471) (lf 1103478675795738646) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564941984) (lf 7453250307880231714852) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3424597)) (node (node (lf 11208532131) (lf 1117004865827602484) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 8255242328) (lf 15503777987) (lf 15503777987)) (node (lf 15973761194) (lf 891820484265033796) (lf 15973761194) (lf 15973761194)) (lf 9060122664))) (node (node (node (lf 79791760605869320014209030) (lf 1116976278524985368) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 95119232770189) (lf 9150539933640156676168) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843401) (lf 6272631652368769122316) (lf 1843401) (lf 1843401)) (lf 2105589)) (node (node (lf 10403111059) (lf 136347495333928) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 1103473177297993736) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 87971265708058) (lf 122610245001371) (lf 122610245001371)) (lf 3244331)) (node (node (lf 6107160603) (lf 8412553061706957799468) (lf 6107160603) (lf 6107160603)) (node (lf 14161584323) (lf 134703329050692) (lf 14161584323) (lf 14161584323)) (node (lf 59930162274341) (lf 909828290939273254) (lf 59930162274341) (lf 59930162274341)) (lf 3473761)) (node (node (lf 55528894275589) (lf 15435874356) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490512009) (lf 7231799291609604079624) (lf 13490512009) (lf 13490512009)) (lf 16040911055) (lf 11543085067)))) (node (node (node (node (lf 1204359) (lf 954865381221548043) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 123157516910646) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710733) (lf 828759097586614280) (lf 59928551710733) (lf 59928551710733)) (lf 2023669)) (node (node (lf 918828891648401540) (lf 8412553050711841521688) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449468967) (lf 9150566957436944203852) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726246480931749908) (lf 855771900063236116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3383707)) (node (node (lf 116558232961156) (lf 116553870213160) (lf 116558232961156) (lf 116558232961156)) (node (lf 1531963) (lf 1103489670241091596) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 891803996422455334) (lf 15101305037) (lf 15101305037)) (lf 3440955)) (node (node (lf 2080595991) (lf 9150593961442522431532) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 1103489671985922086) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 891813893100847152) (lf 131407143526567) (lf 131407143526567)) (lf 3359091))) (node (node (node (lf 4630683653) (lf 981901276059746388) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 119859250413626) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 999873890375893000) (lf 5302214727) (lf 5302214727)) (lf 2040053)) (node (node (lf 1433759) (lf 116558433779736) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681310224) (lf 8486529211176512684116) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 135254830104774) (lf 909808494495481876) (lf 135254830104774) (lf 135254830104774)) (lf 3195157)) (node (node (lf 10671546515) (lf 981901273039798312) (lf 10671546515) (lf 10671546515)) (node (lf 855786745484361882) (lf 134702523645972) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843297) (lf 12349341800) (lf 1843297) (lf 1843297)) (lf 3211591)) (node (node (lf 123705863954585) (lf 524340) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172896167501956) (lf 16443179112) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273269289) (lf 108863999901766) (lf 57731273269289) (lf 57731273269289)) (lf 3473789))) (node (node (node (lf 581639) (lf 15033171979) (lf 581639) (lf 581639)) (node (lf 59926403964965) (lf 1117012562409111616) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214409) (lf 666609717644263436) (lf 13893214409) (lf 13893214409)) (lf 1693419988264583256)) (node (node (lf 1319057) (lf 1116987273641295912) (lf 1319057) (lf 1319057)) (node (lf 1387172460461703204) (lf 136354475212896) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12691792317210304249880) (lf 8191210135125922136086) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3522845)) (node (node (lf 88520954912905) (lf 16643981352) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015844126878) (lf 134700241453078) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876195) (lf 101166076330020) (lf 1876195) (lf 1876195)) (lf 3277145)) (node (node (lf 11476983971) (lf 1026937269984591924) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 828739306377019400) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693645) (lf 107759119564868) (lf 7315693645) (lf 7315693645)) (lf 116557292929064))) (node (node (node (lf 7379382255801213173892) (lf 7527046284777389129752) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511117) (lf 8412724213885960978504) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008919579920498832) (lf 828755799320117260) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 2007229)) (node (node (lf 14161240211) (lf 918834384642424872) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 1103489669972656136) (lf 135802102669479) (lf 135802102669479)) (node (lf 990912328639266970) (lf 765696604954247194) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178801)) (node (node (lf 85232590957989897410068490) (lf 11543248940) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 16442982504) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076771388835266596) (lf 1071957877524906022) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375461)) (node (node (lf 94569074278532) (lf 8264979114614571089974) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081294923) (lf 7305604282303086018568) (lf 50033081294923) (lf 50033081294923)) (lf 2105583) (lf 116553870114827))))))
set_option maxRecDepth 524288 in
private def p28772 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba43d187229e9f0694376474d8e521d32728c0471ca101f6022807c9e9b009c1de4f4b87ee13127a4c065035a0bf40a24f47835a03127a2c02907791ae609a81008a570f4c26240af815e14ac35c46f58dea0912707c0491c1d3d0e0308047010114ae3cb876d0a553d060d681b109853cfe35c80ae9da705747694f3d808e38a279dc0e11e7311340624f3781c23cd622780c48d5b1ab40494f3388b6031276ec14500323b72798c0d9018901f60aa807c9e5f022c75d4f2d8e7a1a82795c2b506bd3ca606a80a09e4f0dc42034f25852e3a3a791c0e11e3d3c8639f874b8f6a1d2a78fc2a301893c7606e81c28d67016405786b30f661a84039800504111d0616180c48d6f02bc35986b70f661e8c350874100e2001c1e14f1b80ca0a940624f1985d21bb278bc2e91d753c5601780929e27056c0e146bb815e1aec3b787990bd93c4635286f69e13033421f8f089e1b3c340574f0f88ea0312786c6b70d4a01ca35ec6bd015d3c2e077811e9e1308e41f4869180b21a42783c6b3015d082610482128f431eec3d0861c9e0b0164114803300dd1c0e35287029d8310d404e4e9980b200d41f780708ddb0164760876f0dda084400780051d313b0602c86a90d923b02392c7970e493c0e12b82c49d4f00540578ea70d193c060ec82868e8f1ca43a346ad8d5a02ba77fc1d903fd1ad635a80ae9dfb3bb41b54efb8d4a1ac277cc0e9025108fe190823e9d0b01947424ef7836a3a9277ac08b047d3bce15c836a9de311342d5471d8f761c72777c1b103913a76069827d1d393bb63d4872e9dd70a9410e4ee98cba3b9e33a87a70f761ee2378c79d0de13a161528e848ecb1eec3b2471b8c921974175822f06c91a7e34f871a8f531eac3d44ee58d7602ba3aac7bb0ea93b8e31e82cb05c13b8616582de86c706d41b14edf8b6a3812745c0d11d153b7606b815900f93b6e22880c49db3117429e4ed781663a2a76ac06101b601f237ac0af1d4e1bd2379c7b30de53b4e067807c9da31e8c37446a58f461a92765c05d045a3b2a095c05b02553aee02d8eba9d9f1f1438d47018c7a0b7c73b865c8d5f1c043574ecd8dea1c0638082bc9c8701147214ecb806201ba762c7b50d5d1bfe37f82bc9d731ed437a46e580ba3b12356c6b30f661ab234bc0cb04c20af2345c6e50dda1a2c34b86a10e8a3ae2764c6b7015d1a4605786b30d6e1a2c34886a10e823ae675c80729d8f1e8c3a04ec583aa084a761c37107953b06037800302513afe35787018f6a1c0275ec44b01891b163d186c49d7702bc35b86910d8a04c2382c6970e093ae600383c48d831ecc3604ea180b63a82746c06f015e3a3435046d58f2e1b5275bc3f307713ad6156835e9d670ac41af4e959d2a1b92758c19f02513abe158830a9d5b1ecc3724eab80c201f2369c7b50da51cf63d9873c9d5302bc3698ea78f6a1ad2752c2a706bd3a8e0d7835e9d4303a474fc0af0d6e1a44362812a9d3b013404d4e9b81de0512363c6c70f2e1baa74cc12900de3a5e3608e958f661a8235fc7b50d7d3a4e1fb84be9d231a5c37642098dda02bc34b86ba8403080400d82089d1f075410846ff815e1bfc746c7b30d653a2e025809a9d130a9c3034e87816602d41b14e8583ae0872041c06101053a0e03282b103ae087a70bc01d005207fa3dbc0491c2d0d763db867486b70d7405f835a8e33190c1d18521094d1a7634e87189ccf399c38d4e818c86199273fc1e103c618ca73ec50f0a8539ee09e830a9cf305f40ca4e778f4e1c263dd87088d331ea434c872f06c939d615b83649ce7037c0e44e698cea151473487b89ce31cc41b34e6f8caa198e31f86850cc51cae71a802a8d3f1a7c395836685db0d9c1768e6d8e561c4e3e287129cd71d54734c7bb0ee51c2e38583670d321cba733c7c50e0d39961708e378cea38dc385465f8c6e197a3abc6db0da31eac3ab469b8d361b42101c05104051da63b4877b0e411d8e3e287629cc703741624e618c7e198a72fc6db1cbb1eac3854e5b8f521eac3ba4e598032009c1db4e5783b6076419e4e5583b209d412a4e53897212c40804e5180c2036403e4e1d86f63872334c6870cd1393e08b8025040939361a0833c9c9702cc05b853c9c9319343334e47816e03040e24e4580ce19441ed4e4380c2035c0af807e9c831d0c71fc7970d8d38f605e802a9c7718e42c08e398cea1e0c71bc7ab0f7938d60ed81dd0c65130632884c100ce114c1ed4e338c9a198a718c0d7035a05640e14e2f88ba0312716c6270c5a130a715c0d7035a05640e24e2981ae01840b2807c9c4f054c07781189c4b02c40e6c0b90391071e0e680b3038d25f64be83411451388e31f86689c4302fc0e44e1f80c203640404e1d88a6105a263c4c70c5213022a6c5550aa61a0a2a5c54d0a961a0a70dc4c30982194470c4e0d86ea383270cc44d00ce0fcc1b983da9c2f018406d83f9010138560d8854f1c27113c29e4e1180c211341fb83da9c1f018406d83f900fd38362158e0b8896105a704c67506ca1ee43dd872c9c0f077c12a4e058c6e19742bd87a70f031eec3c04e038cea1bec3ce87be9c03147c34145038b4e37da23cc50309d111962328479018937fe07f81889bfb18dc2e384d70cc137ee31b86490cbd37e6244848b00550c8e33682d1068e0c8a6fbc1df0556089232dc6370cb5) (ReplayFast.packedGroup 6 0xddc1db50218a3a407e24284a8a03b0eb42c4501b881e3f2280cc655027a0c2280bc24d1c9940562af85d4a027146c20784f8a0230e1c253500f8caa04f4261500d8da21272805c7a9093a183432f50098ac615840155007890e13e2802c48d09f51d061608740a0070d0434150018a1213aa7f4c5051fd13ffe77683669ffb043c0cc4ffb9d9e1b5a7fcc24d0bad3fde33a86090cbd0d761ae82cb1d9e0c9a7fac24d066d3fce16583269fe33b9c32f4fef8a1e022404381969fdb113c7f5c47d01893fa624184ea86c70ab419983629fcf01743a28ec71d223b2400582129fcb03440624d09803207fa66fc51b09fd3326027809c998b33140cf8cde998b332466281a71a1133260d281a1035233227d1c0df1f45337e0d181a119bd3f8e1e28f2d9e5a01ca7f0c1b101be3cd23d9c05b0f6639040984fdf8c8208127eec035019a08e41f780729fb715942ea4fd9806a0f8c1e28fd79e5a01c27eac04301393f4e00f81889fa314e424684f89f9f06cc07b81869f9b13d46ff4fcb834a0ba40944f11819a08b414b81d51e213f2624685170a6213e27e3c0f11f8b06ac0c34f6584b23d92719c29703aa0c841748e329ea715b47a94fc38b3a168c3194fc1817e070a1bec37f06fa18ca7dfc08b05320c8437a4e959d2a084a77cc2e91df21b1c1084fbd889a0f6a7ddc485094d3ee6331831c9c6738cc1224f0583a23c1474a82109f6f018c0dc80c49f6b0a9c1624fb38a9e072a3e2c0510f893c4e0d68f129f6306ec0a24faf8abe16127c1c0451f053eb60ae8e509e8f018c7a34fab8dee1b1477c46058c0a1a0a7d4c55b0afd3e9e061847e9f4b03742a6847e9f47153c0e44fa1854e06f479b4e2f837a38ba371c1d304821b8c0fc4f9f8aca176a7cec4850e313e6e1b683c29f3301541db4f578372018c7ab4f9785ce0852717c2b51c5d3e562af85da9bdf37bc2248dea9f2714842544f918d421b047b84f8f825638fc3494f8d889a11fa7c5c2810d053e2606a843701393e1e17383609f0b084c3778747078d3e0e0b18eaa804300840ff4ecd84b63b32788c25b005e3c427c0ce35040d3dfe74a8f249efb116c1b983da9ef718fc18b4f79808e3aaa719ce330ded3dde12b809a9eeb15340e54f7381de05127b8c19f01d204aa7b7c04d01a20a0404d4ecd851e3b327b6ce390afd3dae01282069ed3035421a809e9ecf0dcc1dd4f1184823c440374f65851e074c766cecd04813d8e33a8f618e660d9a7afc51f03913d761bc83770c653d6e0378f499d2e3ac279dc2b506c13c9e35086c102551b8e37186f69e2b035c784c15f1e0f01147554ec38f7a1de42a04e4f81be11fa724c6eb1c7e04c2719ced11e491f1607787c382ae045a3e0c655061d1efe32a8306861b1b140984305860a18ac18647bb81d204c22f6c4490bd91ab604386ac8413017410447b9811a3c22345c05f0d15130626084c28dd30174374423f811608fa3dac08d1e4d14be224852e8f67110476147ab8c7e39223d1c0511c9d1e760338f3a8f37021c78a407380b201ca037c05900dd01d602c807480e30164038407780b201da2bec6390af915fe31c857e842301741084093810e024a120c08b048105fe044817e878f017c1e343c580be0f12202c08d08090f0e02f83c28797017c1e543c980be0f2210bc05d042d084e02e8212842b017410a413180b604c2096c05b025904be02d812e8253016c0944403811a100a171c63d05c50b8631e82e085cb18f417244a18c76128224fc63b093d127631d849c85bf18f416f424581160912203c08d080d197631b865c89d719ac27544e98cd613a223cc66b08f10c9e3368326864b19b419246618c6e198224dc63b0935090e04582428b0318e42c045798c7215e22bdc6390af51e6631f8e3280fb018c03e479782b63d2238bc7ab0e2d1b3e3d586ce8f071eac3c147938f761ee23a7c7bb0e9d1be63dd86f88db31eec36c468f8f461a3a371c7a30dc51dee3d98f068e931ecc3c947358f661d22399c7350e651c4639a87108dfb1cd437e46df8e6a1b7a3bcc77b0ef11d663bd87588ea71dec3a946dd8ef61b723c6c79d0f191d463ce87508f0b1e743c2461d8f8a18723c5c7c50f151ca6394879a8f231ca43c847718e521dc23b0c7290ec11cee394873a8edf1dbc3cc478f8ede1e3a3b6c7970ed91d7e3cb875e8d1b1ed434647398f6a1ce2370c7b50dc119d63e186748f7b1f0433a47b98f7219d23cfc7bf0ce91a563de86748c3b1e7c30e40158d2a0052349c69300291a3e34780148d1b1a3400a4f2580ba3c92758c0e900b63ac27acc0cf00863aaa775c0651dd53b8631e8ee09d03193474046698c7e19a22c3c6410b0d140e0328502843b019410e422580ca0892110c0650441087e032821e8447019411144a98c8612a21edc06707b50516031814480ff018403f408580c202122c2c6410b09162e320858a8b1319042c444af8c8612ba255c6430955129e32184a6895b190c256408180c20202333c63f0ccd199631f86648c97192c3314e1f808e387a6fbc0651bed3d5e15a8eda9eab018c0d6815b02893a6e0d6806302a63a6a7a9c56b00551bee386879d0df53b2e0668eca9ea306b40e14edd80c606b40ac8edc9da7010c0318ed29df3068402e82e91df13a3e36483530e4f1dbc39346e9853a06841908e8f06a6)) (q (ReplayFast.packedGroup 6 0x2fc42ab4c37834a3c625f8c16122752f9e2a3906b0a9e019c0308be717e20f946054bf18a9e01846074bef80ce01845f5cc3b07be30da5f3c54f00c2303242ac0b1002e027240ac485208d201e85090b88f93008c00b86430c820eea3bac023002e10cc25283b68d9f141485b46b587d20f8c6ef468d8a423eea2d9c60f05c1151e2a3885c8b331e9c38490b88b2b165403080670b662faa2cad14b224a01840328be717de151c2ca859910b62fc42c985c110b2445442a459980c601842a781688b2b16542cc87d109ba216a2ccc0610a9e2f922cac06117d9151e030853f197616545f6853f0a8d165629f9125017a02e4033806309ae132c42484c70a7a40cc2a3ccbb224a151c26b84cb1092448440386550a1e20542a28c052171151e03085470eea1ea436781510b2a309c0b08c0c8b2b1f246fe87d2824b15742c340ed8c5a189c26240eb8522015c35a8ee522161a3474885990b2a03ac07682110c3a04943d2865b0fa537c614e8f189a3319448904cbd87ba02f405883e307ce377c6f8847f083210ac65e8dec997732ec8a28067229a44fc1f88d191a9544fe8928067227e135c26c87d302c235328a6c3e707d232ec8a28d511a33058468c4cbb9976452e1f483e719853c8638482e4997b0dc421f80bd0172163429e84e51e420f2a65dc0670b6732f41f88cba8b5f16cc31385aea293148480f514580ce45141f8914787ce370a8a2cdbf07d237327bbcf77057933ce679819118e5450e32086829943019c0318ccd02923282815c4850a4240aa88ac6512229450620785d4a27f019c6f3513d82c2407a790cf21080544ee00f8017022d3a860cf8ea09fa702e47e951398f4e44de38482de97fb43043304bdd97ba06445fe51358e163b8a899c50b0a8539ae73584a09fc7004c0028fe2a26300d40388395872a44be39c86a2a25b15ec3088694824b049c0928ea6a2571a8439e83c29fb30db47ec512980ce018c2625127a1760b7a381c7030579447605e80b900ce018c88e853ca24b193433151238c9a44860338063223f1214262511d891a131288dc063223201846035119993a05246654e499c92085a68cc0b90162072a602ce5d0ee9300e601822f18091ff611882391a311f2e3fe87caa22f42c47714d5b845a08a46ad511580ce0194889c55d0b6142b633f90aca2233aac00d821ca21f17442e985aaa21b384432a837ca2170a44104468b8d16084a884c3410671441e1b683df078544160e89103853e084a880c043019e01fa698c45b07b5348e698822d1a4543fe21890fd86ea105a27ac4f5031d43ee73f821ca1f3139c0bf50f783520a841a947bb833e1eea87ac297042d3f460d281308813146c2048fd0a1e7033c04050f1876601442c450ef9ffe1982876d0ed020e043c45c50ed911e04244ef50eb88e20ee23e5c7cf021e1f2a3fec109020e1ff2874c0650189439e3d387810af14396323865a884b178c21250e3890a438632a8632a1bf011404150dd8caa130a85ac60d0c1e42d286dc1af20c540c61c79030a083157c7ca90410ba943662ae8584a1af1d4c3c3503b8b0e161402a903aa1ab157c3cfc2490bad10a63cf87510851434e32a84bea1a30e6c1d5802a9e9b00647a650cf8bc207c415c826ca19b013c0514e378c7a38da865cc151ae60f8c6ba50c98aba431e1e985b09d2b3a5403950c583ea0b8a861c5f10c0d43063d387091dc542fe17087110f62197a85ec57b21771e1438650b985920b82295c6510a55100622186ba87ff0ffc2008ea69c6f38dc770500b8a1618dc26687bd0d2a1d6480550b78906127285ac49d21670b84858c7110eb542be017806ea15b3f7c14450ab8f3e1e142bc50a98aba18ca678c66d0f25327e6788c9f032231c2850c71121411a7634e87b0a14f0b2c73250a5891a13fa851c02f00e23bec3cd42ed8c920b441a382eca01b403434a50a18f62197284fc19118e942766598d030322322284dc2ab03be087a84cc3ef046e15d44955097854a424284ac94312660e3449342678c7a1c243c9826705c907960f281e70c65424e045828f1dc942460eb821ea11f10fc1b883cb1e42101a846c44306e2165c1e5508b8b2e0f22844c08d08821dea843c14d025d42160da8333030d420e06e9081835e031283fc0dd20fb06c4062507b854609bc83cc1d904a93de606b8f789beb16ec6fa8d8b0b2e379a83bc3cf005541ae031906aa0e70c6c32681af20e53f5e7eb83c2a0eb316c0a68c42a0e7072c343906ca0e31a1c837c64d20db0c4c332506b80ce131a796cf2d079141a62738402a0cf014408e50658b4e0892831c2ad018941861f6905f8932137a82ec36f0d1a1a8a82dc72d06cd3a7e02d8e9ea0b3096c0ea8ef4a0af0154015505583a6097477a5053812e0a1a828c4470b1e0f12357c6af01250efe22983bea09f034c04f504d9cba1cba825c55b0af51dfe3c5877ea093147434150478a3a129a090c0f1030d046e09080190235411636c87728e33121c38c5043855a0d82820c2af1ca90efe1bd83da876b0ed400e83bea07f1a14341503d81aa027a81dc375076d40e616490378e220b7a81ac7590f7940ce28c8487095140c63aa87810af2185c24d502f8a220e44213502d890e12b2815c3ad095940a632a84c8a04f19541845025874e408e24284aa86ef18b42c3858500aa) (ReplayFast.packedGroup 6 0x1d9a81fc63f207d444600e8204a217396c2a44e679fe6399c77051038e820a2a2ccc5991bf543e67ff8dfaa1eb0ec40fe8588a1e7397417050ef8c6e18ec4f050e38356070a85bc1ab0189427e26584cd1511422e08782e4a113043c842c4a121620b92841c0f1023d419624e90598c360b821aec66d06b93b9e77386609fc719244d84fd7835607227eac31517793f4e26584cd13993efe26d90ee9a4706847df482d8b6a20b23fec7fd1a453f36246900e8f67069c3d94ef9853a3be26a8c0dd039100e601c8d5097cf0a9488847758eea2f9a7d2c1a321f13e8e32190e29f13111c8454f77854e420a11fc299047d1ed621f87b48a5f06a42974bf7836e2fda3e3c1b70f8d02f681080bc9ebf0acc8324f05837a3cea781c0d501393b060d88fa28f3703243cd44f5836e13d273cc04321e539de0db8fcc9c0f012c7c44df58556381a6f8c5970d1537b6044808b1fe537a622e82af018937960fa826a9bc7075c10e4dafa1a63a6a6d4c487208d362e15282229b0b009400c82048d6f1adc000800d1fad360e0eb82209a9b18bc2d84d478abe161a696c36d078d1a2e7f1868a9a4f11740de853c9a3f075487a4d1380a2047a679d09f19ed33a628e84a899c7194c2ae85aa99c327240878a72999b195425c830a89eb03fc27a4cbd8d8e04ba650c0cf1fa931ce02280ef02aa046261bc48709f504860db81209833142473c4c0b8c663d745ffc56900552fde22a84f70a792fce2b5840d0ba92fbe01880cd00dd2f8600e811697af19442d5485b83ae089242cc24d0505210e2ef8578905b191c2ad90e70cb9151e2ad85b50cba1e9c3c087a10cde15e2035c597220500860318547004201ac41683e707d233a2416c06300c2040c5fd83df17ee210c835806300c2153c5f947d78a4212b23eac5050906126a3e9c7730a911f1e27b81888d6b07fc2c441cd8fbe043c3eb406b8a8e07340a4810300c6018403581690fa901ae5f0806b039a151c0a4810300c6018489287d31c4a05a2035c02110b6375c2a38103039a0f741f386b5186e1f1c32b863707d2019c0328bd71b1637b421f8371197a21646fa86470c06196c6d787b100d61ccc41681a506cd216e01081cd07ce0fa433087af0ef21f462878548817b018c03384c7017a02e43e8484387ba02f405c806700c6008c00b84c710860edc3e8d0330a7907362a381cd0042040c3e88be107ba02f4058847f1087452489288430996134442d47d18296040c033806300c205a426387d10a622fbc5ff8fd318151f463e8912509ae1f4a605c06117b92fbe1f28bee839b018460680b117c207325fcc36b0a921de439847278c5218c4187435381ca04aa02bc1a70255008639383530a8e019c01080571b4e0fc46d4405797f21c9c2a3835318160524066810307ba02e4033806500ae30dc63983f11b0a378c1488ecb0d423e8c60c8de898e7052406680b900ce019402b8d831bc20a4476586a11f4630646f24c378046005c619c42b1c1a30b681983b69833069c8444c0b80ce018c67083f119c52ffe05880171d812fe61a9806717cd2f862a7906a8aa308b41488c3680431544033810307ba02f40588023002e2f845f3847f1f4a0edc1dc8553095218b42c3827b00412f8605c80b108e2072242ac1a51be115461ee80670f92154241fc3ef178d1c9e1a9854700ce20fc6968be110aa019c3938d4c97c3019c63980c900c633340328d1f0206328401880bb017202c400f8cf3030e0c7c5fc8d41034a0a7478c82291a260b1412b826f17c2349a5fcc01f0172061c18f80bb0162019c8428d271e062f8603280671a3e075414b80c91dea1bdc352806f0462353241fc54700ce018c66680e500ca347c0818353194202e400f8ecb05221a8437986c11f96350441f8c7319e642140c38d27063e416241fc54706a6019c0818ca100ca347c76586a90e0a0a4411680cd0162005c7bb472787de10d46a34551978e0fbc5e74021802e00821a9c54700ce018461c806100ce018c5fc83dd017202c40118017029620fc24b849918660edc6058f5f00c2019c58083530d0638942a8906a86a70184033806317f203940328c190172007c782812b0d921c9c5f08bff030e39dc18f8c2d053a0ba41a94be180c2019c0118017076e064421a8be0907f018403381030172007c85b883f03122ffa41fc06100ce040c85b910b17c22c040588017013a026c605843700ce018c2639149107e05f440e83410d0615447124c0b80c2019c605510b80c2019c7e9819117fd42de03380632066131c29891251087210c26b88489cef02e400f8e769e0b0184033806317f202e400f81a5033e30b45ff8e778652061a6f3c62d0959377e29084ae9bb719442644d5184c2024a107c52701d71dc4365406b852208b406683e900ae3544764814700d63b1c07583cb001e083c75d4dd98e220b922a3c5471baf148c8354dc18cba39dc1704d51819a08b4148877b1d3e1a84001806e97e30f941f58c3297cf2f9c6eb83f11bb52f9e1f683ef1bcd1dd61f183e907ce377a2cac1d50411151e2ca854717ce1dd41f38bf107d235425f8c54f17e2372a65dc5e103ea0b9485d85808eeb16542a38be70eea019c2a78cbb1a951b9614b86e499772f9c1f885470b2a1dd42a780671a9930ee1148f048eeb1a241ee80671bca37041f68dd90eea))) (q (q (ReplayFast.packedGroup 6 0x11fa618cda5186208b46c04a718566087a454c8a9114e136c53848a989aa13344544a838a1a1522456ca83115a48d455d42278466089c60a526f9fc2131a6d1cc291b4608b46be5267a1a2499632a849105ae18ca90cd26724ca4862693c13d201e131c24783da8f83349c29e81bb0f8149b609c81689cf7195473d526b94763b844f15269827a0c121aec63d06b9499e5488ac909962b7a932c4d1099a2a12931c347114549866b68d5b183d1ade02f86b6a053050c814525f81e603d4319525d81f218ca92bd2571ada08c460f4385891e0e124ffc2cb059227fa92dc53b09f5348e0ea8d22a4b3018c05c835f0609132629b8143099127764ee865ca4af08bc11c8c148047005c011806100ce0ef41fd51d583ea475243ed25709a2135443e52579302137444052558ca216b27d8c4c51f6212fa929c9d90a0e27a2928c0b501660d82927c31d06153fae2348feaa49b194c2d64473872211ca37ec6fd04d911ce1c78a6c88c311cc23080c49173136c45c524b859212a4924c1031cc9449e893857aa48f19443198bff8ace2ffa922c4d510e548f62f0863903ea1a543c18e5d05ca0b7c0818619247a12b2921c0551f0149062da85c312a148b69168706a47f24d4283894aa27307d489c896ea47b0e1c2bf46fd8dfa1e22436c1f110d94136265838f0fa91b361b3904d05c111be38486cc879b0f341c2445f88be11ba799c0671e6548ee26184c508b214f291cc04b023943ee15990faa46f161402a81fea46b136453b5233818211fa918c48f079e0e12917c48f0c6548b63b184e89cd739ac2a04667a1a21612188c3110ccd410e19e9043067148ae2668ec2a453157491050c78ca2431a913c2b3043948961648e64a44715742c4522187a62f5a90fc13d0f81486e00d8029076d42a632090a89fef3fdc38882df0c2a183c7f851cba396486a541ca831159487626684d109aa22a290dca750b8e2512541c4cf09a62a0a90ccabd09ae29e27e9cabd09b622fa4f6ce9b1c35277632389f6938f0ae41b248c7918e27344f684cb13c1231e4638fd309ae270a463c9c709a22772456c8c7115a132c45e5217a41e0cda7a7ccd91af2309c6d08cb31b660a741748149019a3d3a90ac6490c8e288a909c6371dcd484619c920f85b20b6c015520d853a30ea732c63d1cc93fde3d88ff6a0b3416427451758902186c8ba520b83de0b7a904c2b30b6145d68ba84aca40f1e4c902c72d06d5480e8fc819aa403024458a51ff84c20b92879d0f30c12185485f51fd9c0a1e9c30c9136a24f183c8934699868a1a628fdc103203d47e631e86db0dbe397433a861505c147de2878194a073178481c51f583ea07cc46d503983ea40e28f9c6530ad218ca8f8c521094d47be0fa81f311bd2b362878509159947b60368150a30b030c8c249e58a1e14244f250f38c6e43ca8f5c6371fe147a6284850f159d479e3178336a3cb0b4c7d151e38a32121c253903323c30dd48efc0530771464e0488196a1e7464c34a860f21e547762438519094d476e3238aaca3b3158c0fd8586a3af07bc4a751d5a17a0b92738c6dd1ce12a8e2878aa2a3a7040c8194aa38a2a2a8a605c653181547462878515154d274e287851513a5473e28c8487239b015402884aca07318f481c51bb83ea46ea558c5090a1e2ac234cc6990cb9472e2dd8a78a39317843c951c78ede1d12805c10f2015471602a83baa38716f44a551c18c1e0b7a8d7c513235d46fe0848892a37b18ac31785aaa37707bc4a14be781b22f9a859d0b309411e3e3c78744a27307cc470478b8f161e9276fc55b0c8e3b7a73ac3451ce942ee85d82e4a15319548544dfba27237ea8dcc08f033546de2688dfaa36b19441e984bea1af123425f4427884e435c2bf519b8c8e466a8d9c04d014546c616482de9bb3376433a51afa32a2b6a1c1c029003a0e0a81cd0390ce946b622b80c48ea7380c13546b581221ef43a9842687070e0c1ba86b4a32b13348ca4a938a26143c28a8a92a357013404e51a98a26145454c51a38f0e1e24388875923460b8a8d3c2b7050546962669158a1cb16d487243698dbe1ccc1a08e4d066e05cc1a2819706d2023c15b8286a347186c24f51a182e640128cfc495030a13ea8cec08f0515466e2da865ca3331c3c38887590cea184c24f482d8bbe20b28cbd059093d46560879158a32718f47f85159a16a45628c8c3310c65463e726918d866e06d40c4518b9c7215ea89cc2c92271462604c8286905737b441548039fde200a8c3c6510c6536be6d784c694033b8c17082c9140125562e385bb12a93c86790865ea2f714848bd518581820d828c1c4a706ea00ac07884a8a30303c408b517f8c6e18e44f8517d9f8e155a8bdc3ad094d45e60da835ea2ef036c040517582060b82237c46f018945ce15b836a9dfb3bf432f5171863a2e128b7c66d214f18f4853516d8eb21e1a8b5c17d1a0545a61c183750b09459e0f381d90b0d4596248802aa2c704f426351618c5a189c25f515f874a43628aec3870b09456e0d980f70311456632f90658f4e1c243aa9064a2af1de42a45155a27219822d9c7930d2a1e9c72e85b30cb9454e087819aa06b40d424f515186ae0c22790cf210f4d453e01582db229b1244319514b81ee131a8a2c491020144fe02a8204a22b41341b54eed86d63bb432e47679cba) (ReplayFast.packedGroup 6 0x211490488498c8218fc32184772651211603180c48fbf1904310861f0c7e190c31187df10922b0442285bd0b8e2afc539938127052126310861f0c7e190c31185b90b8617145628849270a29da3efc6410c42187c31f86430c461f7c4a189470b8216d44938945270b0f4c9c1c4c50b5612fc0dd845d0bf211ec06253818c82190c53983d3157d4bde01f92f6a34f194c1874365868e0c8c1b2823d234d4dfe2898e64a6fb337c9bdc12109f14de60fa9126a41348242d553778096028a9b2d365203d4dd60f99126a58f4b1c01552cf88ba4b3a641c1b719054dce2468380a5cb0834972537180b203341478f3ea6df12149b6c655027a13129b5c51703111f0e242901f0f86129a9b4c485201d4d9e810851d26cb014c2535363849a0cec19b862f01fa1f1c2ed4d8d8aca36329a9d35318dd4d8607880f509f54d7e2f88fdaa6bb36c42c98d70842b0a7410a4df1888e37c21cac03506de10741ca935b819201ca9acc0df0aad4d5e31d85130f254d5600e8080a6a70644677535192ae23dc0fa88dea69f07bc0f889f0a67b00cc99e534d847201da9a5c03300e14d26111821f05fe39fa9a3c55f25423cda3e1c0ef00a61f0a9a2c1e504a94d0e22a90fca68313940c4533f8aba386299ec23300dd4cde99b86a6a677478c27f53398462164c34553378ebe137a99ac02f00e14cc600c9330864b0b441925333836e061a633c08b0112319a103c583040d4cc601383b89c67314c6218c45189638cc62642bf851e0afa997c0470b0a0812709c1bb1c254cb60ef82ab04394cae6f18047016a3aaa08ec04502394ca656b8abf099a2b82882c591220a1bbc3c885c8841300340098208a38f471c2f442ef80b601741775327881e337a992c533089613e28f5c4d50a2647aa8fec13d02dd449e8fe860b224d47f68fe865ca647043c2899158a64303343818072a63f0acc42d49759dc225d2103c055040d4c763438798a637159c1eb85b0a63318c431584c291074c6444184cd1101267e4cb899f099e221a98cc4db09aa264298bc5650b594c5622585f30ba94c4e20a84f8a6231244262530f8b4e0fea986c5090f251da602a929889d31da4274530b9fc2113425f53098356037c75e404186de01043494f0d80b23c32983c1a706a54c162229106a6071b0c35f8110a6030aac06252ff887e0dc41e141e784aa079c2ea52fd81ee1f1a97dc1ad02b6071297cc1a702614bde1b683df09320e4a97ac0d5089610b404e801d082d4bce2af85d6a5cf4b9c3964c378a3230da978c0cd00e5375e35380708f9f15947fc450b8a16469205ec64d1c4a21746eb886709b6133400f80170caa4bc408b80bd0f9d4bc6031806125d70c540b74dd79bae44944334dd79bae4baa977c62b0c5213ec3408338a5db14343c952eb90ba191432f87af0ef239f2973c71d25cd4ba608790b8a5cf0b2c19252d189b64b42972c2d105d54b8e1d385849c7338e442144a18a261282970c51909f14b7e168834705d53fd61a08ff4a5bb3fe412691e6a5b70e9c86c52058b4e29c2558c513156121661a088588073032c01c514d8a2e45328bfc63d22fd0ffe04683fe8bdb0a842f6471b8c6e1c6a2a3c6390a8d10060468400807b00f41f2836d0aea12641cb4ea181123a828ffc0470e55445613291fe84cf445477142658cde09941339204a3ff1e4c34a872d1cba47fc1b551c98c72472296cc5070d294b5e0878ee2a5ab037c76d52d39832397e72f8ee29fff3ffc32e52d1820e42fa3abc5090906042424e875718314b3e154907e996732cc613814919b13106024808298731dd461a8c3918814b360a080eca5970504262928b09854b260a0830aa58f369493b42fb85f618ca962c13d201e4b0e3189026a5830f645ebc5f717ad4afe1598606a57b18a43158100a57715841d08584a57318bc31383088b4b169431952b78906127a95ac1bd06bd4ace32985b0a56306ac0c75287a50e29a27d3c0b51f4d4abe919853ca45f195491746998d32487a956c1af208545362989004a23344646034d918cd619b451f4d8d8be2175a6aec6512299271e1a289c69ab336446d0825b1911320e0de833898f319ec303425d98f23634641825d1ab931e663c825904c2320263ccc7904b63562955c50b0a914aa6183921f06394a9e1a389b0a54b171c2dd895ca5473694870c48d21c14a8615182a90bad49862af81250be241ec2eb5233816648ca8e5c55f0b0e4984540c0550b0924a68e584cd09a22a042de8928a53f178c55052378c5e076c91b529d836603dc0a24d09804a342294dcd87187a08b46d5529986ea00aa94bc3751c154a5620b8455098d0e061c084168e171c2c16f5293984e36841168d78a52306ec0b450ef8c7a43ba947d11d20d54a36158821ea51711641ed5289861e0c52943ca49068e289293ac55f202a176c0ec927498730f8461c5235a46a181a942c6531b4a18ca941ca8f0b7a24c26adc90b12360d1c4914227844e30446ad8d54a5030ae4134527f83de3b8293ec30b01f618ca93dc1bd098d49e64a487d51299357e6d08d5f04b2364293bc655229949d62ed92738bea0952938c983099a2602930c55f0bb63bfc2c34ff18c6e48547f84da585aa369292cc065017649627b4c04f1ed1261e4c3899f0996265a113c22724c148d6228847e9b4b0b5c0154d81889e)) (q (ReplayFast.packedGroup 6 0xc7459f4635917a2cfa099c2c3003218d446682c10032020400f861f0c460fdc23380c5026613125d0cba10b22164c5e84ba1974e163c5d046358586008c5798b05124e19046c28af50032233401386430c6a0eec57f8bc78aea2a2a31ac135003e187c31284671eee0c240b08634958b058458188bd15dd249e31f831515f523367558b068f9318fc0388073028e08dc8b846358c4a188c21081ad03560402210c4770391024e46689268047024c011842117962f1c1f28bc88843008c049842107ba190431f864305861f241da87b708c610d431a831d13e23c7c09c938a93e3190433f8643051227c48e248c5a136425c144463597762efc1f48afa884318fc18a8ac517762ee41f487b715f5008e04983dd0c42187c31f82c10c06008c18a8bb9118a386400d93ae80470b043ce802301260f742108aff160e2314029884488430b043ce8ee707e206741738093028618d45af8421025d425618e90269dcf024c1ee86410c42190c5e583b50c0610ac2ea409381260fb4575c3ef17a9024e0498b0500462f3c1ef8bd4812718fc1f08093062a2eec0118afa81270fac1f08bcd05ce0b0401186030f3a2bac583813901252c1e31f831d15f52bae31082730bad2b1631f939693e300a400e90ac8c6b18fc0a3831d177910861ee825707e2108459293c9179110861f88e3f0d4e1b0c76286410c7e190c064802f0f3601bc28a85c50b8e08dc4f88ac1158a4212049c147033a008c210812f01262cac1f78aec88432bc41f78b60812700ec1c3802307ba190431f86430c6a0b0c12b86c31d8a024c583842308420e2c1c68ac1212a171c5758b0507da3b9a583c79b15e606fc7c640938d921dbc3618ec50cfa095c20c843b01261e6c30183bf014e02a458388c38b1a17a2011c3dd0586020402280492796230c5a280231791230e16083dd0586020402293cb07d61e744618b7aa7972d3c45e8bd4a793013c462429b853617aa5fcc50f17f14c5e2f89316982329d46b08d7d045230a253aca75046208ac6084a759aaa08dc60a49cb94ea043c4e552579c9a06d419b4da3837e155a607d2571b45300e0db84ef03151ff63fe8c03181d46fe08791bea78f18cc19885daa78b03f40c353c389320f7c4534bdd829e2f729e0ca1714760d1c52d53bf8bc609aa9ded2a1277717d430353b98cda28b29dbc0490101036606c808489db40ec1da442f885e13b49a15187890a461a9dac3f30b09454e0489152a6ff043c9bf449d8906042424e4cf399e6328a903c637240d4ece18e8308a7630e9c7dd53af843a16b29d6c02f0b964d6c3c886aaa757143c7b153a98cf61e629d3c6791cc14e96287866d240d35363158d4ca74731242ba8c54a74319e43cc4de78a420eb46f3901ca73f0d0413982a7067a06d406253758b864dd251ac5090a2628d251ec5090a1e28f29cec02b030a48429cdc55f004e093416d8ff91f2a393422b8185082d4e66126834110b24e5614480d301390b3e2b181fb20390416167810505c14e3e28787929df73bec3cd52898986116426251bb835e409a89bc1d7240922f60118bbf272a4e3c45e88c31aa127ae89b86190af923662ef9126917b4e3c45e816511b227ac0a380230c7e2c145b08bb30062039406680710d421b048dd812ca207187c312863f1eee3c6c94448d993d64e549c788bd0046188430f86770c7e190c31183dd0042231c46184c50986116446c8165160a0fb45e580df1c324b543038f1b0b592366081867f02da035c73c938d01022e140248bb90932440c46c50a18c9242848d85397862a2efa9cac9eb271e187c311854f098547d62188cc893d74e3c45e815b00462efa4b4c8f113d607c44b451d7a3ea475c4ce5393827a05a29c4c61905bd46ee173831491b346ec3208643271223628ddc6410c8646ea99bd33700e14e461fa84c4a71f008c5bf538d8c82011c10281d9040219fc73c8e1f050d1d7639e875ca717187c31184c4a71307cc4c948bd80462dfc45e80d71186070a45ec0232712053c5824891917a043c44853899126043c32188bea38f471c1e453798bc24de29c3c61f0c4614ec0a184c2812f025c145538587f64e0e06a9381886a3322562c6410c7e2b12985c1a506a548260df85370aad44a631f8643270229da84fc6491ffd2aee0878aba9e83230c3ef861f0c464c2c0624ad98c7e190c4638641130e07d455bcac1213e2b624fac4d113e929ce53f909f14e527d626b8ab691d301247b348c58c82190c7b348c38c3e188c7a048b98c8222e423b84d5099a21242da88c2917319043218477117616d445c8ab691772ae426d88ba9093133426a88c4908b187c311813b098606c40b447df8c3e188c89440238fbe008c42484d10fbe1904466810f11e621142da88f4919b043c474484980461f7c31f810f11ed008e3ef88490b72170c2e2938300462334422c61f0c420f4c2d58623097e117426281bb0bf211ec42248cd8c7e233408589f480471f7c2dc85c30b8a4e0c320863f0c86119c23d846d0046482408789f4a413188430f862307a613142d5813b24114e0e31f9381821e273296ac5f925a948262fc80c490931f7c320863f1092134456248498fbe190431f8849158b043c4f848498b7a2b1490483d310914826320864319c12b16320864319c2188c30f84bf098a06ec310847b089e) (ReplayFast.packedGroup 6 0x1eec3648e91042e07445e88210842f2d8c624400b834a016c17480091d923aec768800f042d0026004800b1c9130ee7608c4697b30374623401396620f22008c011002604ac363821297af1d0c3a28e3f1d2204ac007821297a308ac62f4ba780c23cc25d0c08b05323b225cac15b18a12e461488297189e3c8c6264b8d9eba415a5c5c59318bd2e266268c49189e0a1412c823511b92e1e0d78f1c97030594628478f85fa31422e4c58f18aa4e8c1f090510f1e17225bfc075046208dc6258de318912da617b8c508b2b022c2ca4b6786c631125b1cf3d18a11ca61178c5e80d7165c2238ec71da20f14009806a8bcf164411786e50dde1ca42c882910bcd2d467f08c468d770a4402e86ba8d6716445a886b296c3037c6234b55988612e462e4b518002002c74a4b4d988641d478c4b3b9656314259ccbdb16630f9c62d4b2b988e3d540ad80f7188a0684629925120e52c7e62f822b18923eb462848b782ba3142456c59706da111c1e544298a1a178c21448a9915a22a490e84dd09ae22da58cc8851163178c4584b138bc2177c4c74b0794b628ac3ab8a6090ff177c43f4af383de27ca533ca67148e0d1c5114ac5944229941a38a4492ff25fc4b9834712f5225e44b92631149296669d8c07029a332a4e5ca5b14c61334534499f935626842668998844705340a78c94826704cc2d382b30b9a0efc1bd8065240a088c00d846d1c3a4e1c95149278c46130a479c48d098523361a09256918b296408789bc9107220c4cf4881a37e22fa422c4bd0c651f7e6d290268f9304ec0b6477b8286437231ac635020e04244b346359102043c43d41e3a6a63272099d20503c6176a011c02302662c1c5798ac500462bec099c1330c7e18d418e816516661ac645e8b7a8c6b2ef431a81338266190c1618f83023a057c5b843d18c6a2ef2139c3d117ad0736022811e81572c1c09e892681272e3c45e8b36804702ac31f8093063a008c03481330c86073413989f102d109ce0ab8b32839b02ac31f8093062a0c740348103272502ae31f8093062a0c7401182730266187c31282c30582056c05581bf039a3934751830f08d23c6a0e6c67d0c46062499287df220502ae049863f063a056c0b0831505ce008c13986b10586095c0558b4b16762cbc0e98d511fae06740d78b31210e2d0c094c6c31d7208fa055c0930c7e0c740ad831505ce051c01182730d620b0c12b88bd17562d7c0e980e5015604a43618eb91aa23f5c0d78b69047e2f12049c6b116e207340e38477012507365b882c3058207347a381ad17a107363218133004627c4034816c812719043218471177e0ed484c8bb8804718fc3218023028e0c7408d88448047008c31f86430586073418e8093023623320e6c0230cfe1ac40f582890266190c1618257039a040c3bd811f00a61f2406490a30a2a2ddc5bf86410c7e190c11b85752132255c4a188f308ee46944a947c98c8218fc3218b1f165608dc2ba90991286255c47984770a2646544a7477b82c2054c3e48643023e005c3bd47c98c3e1894184932d16b22c645da8b9b01920ba4906477b835e2f4483141cd80461ac402c82c3058207345858603010e032499a8b4f16a21a8411b8b331d822d3422487c91662068c3bd82a1053e2d0c59c81af00ca3fac0e447c99fae108623b8930839b008c034863f0586024c18a842124da180c011867f0d6207ac14486210c3e190c16182c10f3a16ac46287c908ce3c7c0e6823704522e923e4c6210c3e16ac32187c913962f645e785971749108616182c11e81024e58c8bbf0322024c5b88b6303561082422c8cd029e2ef2358c6b104de2d82358cb67108a016433f82c30582095c1448b13010e032401780231716051c03890a30d42180c3588ec1172a2e245c8841d08922e342258f4716aa069c3bd82a1053e2e1c5c081af00ca418a5c5c63f22e1024e3208643225233842e1809296cf09cc5b0c6210c06175a588c053023d27c6025811e908b18843018b6b04de175a3e4c6410c7e2e84546892d0b862a1a358c0230c061904310861f0c860b0435883b507e616ac3e4821f227e2e4c5ca8b8b17020a7c1188df08f931904321801b1e891ace14f82310d651ac60118257083211b421a89f104de2e4c589802f0f361ac435287c88267190431f8d85108a2e9c18e816116d6009c00c86410c8604cc7a6846d077504ce09980330c7e2e9c18a82e7108a0c740a3816101e203bc3208d8500320b0c5888b6116ce08dc5e54b1181922c4404e846d18752d8631f8ba7062a0b9c18e8147108a0584077813301c619043218ee707da4d2c35086c11e9211dc0968b61046e15d44a18957099a253a7a4c64121322dfa773c63f174e0c54173831d028e211407880ef02662da40118b5f1e924d2a5b3cb671eb62d7261dc64116d62dfc84c8b76974f0b0c5d3801f0e822dc45e8c46903912e9e4228643174e051c08d4ba7818204cc00f82c1004a211407786411b0a2e140788b63174e3ddc5b84ba796b2187c3128309176a08745cd822903a23be2422c63f174e0c744228bbc974f051c422813300d219046c280e3171e00cc5d382e7026a05b45af80ab025238fc353802300ea08dc5ea40ab85ce02ac05281a518762f1417b8ba2974f18fc7ea4845826601a400f861f0c4622f44668845026e4a243a048cd8c7e)))) (q (q (q (ReplayFast.packedGroup 6 0x311c10b8bdb061b017462180e320ea04b207dc05d1886038c01380fb05520a9415382a318c2312c6298c4d061a317c2c88d1f1d220fdc3648bdb20ea3f2a186c3db0b1a3f44122c6c71a3d03ee00f800501f501ae002806b189e0914625830d06a32f6478d430d80d6313c1228c4b054a017462181a50116016c0f08025087a116422d8f3f1dca317463087250ede43dc17385ef0b1a0892122c05d18860ba418640fb97b20312035c06b188a03fc07e8025161603ec62585a9048a0174621830d834a07840718e8f1fa103ee02e8c43034a078407181d505d20c3437b87231dea0d4415c8f250dd638fc7e8406b80ba0d1411e817300d6312c3948e3280d7022c0f0805d1886069402d823d02e603ec79f8e3f21261dbc012806b18c2230c02e8c43034a0c860f080e3004a3aec122c2e7044101ae15985a700d503ee02e802501f63d7c16b914481f731842248c5d0bae18bc729406b844a0b9c3dd405d83c2038c58580f701f203ec6228089080e1a440358c6105520ad415782b3189e314c6268c4b12260c8402e824518ae12e462e884518b23e942208ea8848b101c0358c610566312c12282af189a07540f08019016a0aa462785a51716084a2d2c22d116e2f6a122c40700d631841598c4b01ee311415a8c53055e313419081d503c2173a035c40700d6313c15182a5189a312c12286e70b4a16343728b1f03be2f6a2d2c40700d6313c1528c4b01ee31141538c530546313419080f9067e317c2c88a46848b03dc622840700d6313c1538c530546313419082a5189607540f0824480d703ec07c8025161601ac62585a518ae16a40a082208b4b01ac62589130d7a2f6c5848c5101ee311407c80fb03c2009417e85a504412c2611c8c5e8d7b101c05a8019116d01ae394891300d63174224825f0d221af43c7cc5f0e9b0fc462d46bd9612317a035c78f1226097c348805d01ee311404481e11d9212e462b8b3100d51a4620380c3016a03dc62281e1003e02940d181a118ba311c6298e2f042e3ddc1588c6117b6313c625822d0972315c5988df0880f00142038c5302820d822e7c6e7048b3ae4122445f800a08bc1188c4f174e2f6a203c45f080e2cac07b8c450d22312c07c80fb1676017458584bb0c66173c620440788be2cac07b8c45011207840d086911896017407c80fb16761af43a68b390daa038c5858c5d19c231642738fa5064231342e78633080e0dc425e8c5699c3311402e85d11883348c6264b3b96162cec62e84450882315c62c88458b9a211259dcb0b0972315c59d843f18b12cee2e684bb0c652ce622f80f7188a068404481e10d22312c02e8b2b1e7e007c002843d16c20312595c01f000a031c76d445f81ee31143488c4b003e0014630845f018e0314226844f0896315c62e8c5909ce4234670852e88bf318407b8c4503421a44625805d01120784595878f1e7e3b243b68ec7026e117c62b88ad1f1231541ee8c411671117e07b8c45004e007c00284b918ba14bc27284e718b23ef422f8e1c9657194407d80f916161594319478f81f203dc224844718ba394c62b46918f1e38a22d4c5a10b5218ca2d2cb0b0b4a3184223858d0112317c1f48b3b0d2107865958e4d03c20b5c58582a10532318462685cf24ed3936595828d1c53009410e4b918f66310a2d2c59f0b492cae625801f053e3184002845117210be60d48b2b05f2314a65ec79d18ad325611692f096d30ad40028360961b0aa476d486f8f2e314210ac2e9197a08522f6ce911a3d077e1188c5e800b097c62f81df189608c462381ad035606bc6218c4518a60ba464a85ed1df21b2471f80051d221a9c437858d04292c26118829f0d65244e066825e91a7033499e486f80ea0fbc1f48c551c32315a2f6c1ad0356310c7588c4484bf2e245ed41df83be06b462341df9712077a0f0cb6918a5077e6218bdb192a311c0d78c53036231740d58c45017e077c10f821d1c5216341738c611d621b243b785ec83bf311c0d78c53035631147268b09161a07840eb81df1892313419f832110de06fc489890d0a1e066c36f86dd0cea1cc412f88d322e60a1245bc8b71d5539365c48c5f17b602fc11b82391892313c8488c471cc609bc6c64e2998b638a462e81b1188d38a69028c57017e08742228e290286310a724c1b924f538a60ce80bf043e0874902858d05ce315c62f812f07ca1b2c3a383c899c31db43a14c95988e06b483a4be7801a31341e5858d21352f46173821c8bcf019c062906305620a9c6268c4b0bce313a5c4c217188d172606e8f46842f32545e88c57042e317c03087b718aa0db46288f3d1c52006c00c879717122f9c53885c918c12f9e10d926e97133144714801b18be1edc79e93a302ca085c9968be70442488c5c44c9598a232545e8821718be018479e8c49046a313c152926e992b085c3c78edc97a3314406b816507ee02125c0c3f726aa384210bcc4b18be035c10b8c6117a2313c5c08e51010a3aac62483dd009208ac64a4bd197022f4462b8c5f045e035c0428f7907ba0fd46248c95a746441210bcc4b18be035c3018c4f17a2315c10b8b81010a3de41fa93a30b162e225e8cb8118be08bc62d87b718aa0db41f2859305223de462481d11f092d8e1ee83ef07b60dcc62a421788b6035c03090db055e314c0628f47053a06ac6218c4505d2) (ReplayFast.packedGroup 6 0x1c943b686a1042a315c22380fa842b2e245ed8b6317122f6c02ec077028e017483a4057853e2e245ed8005018610f402b8cbd01f70fa4345405797122f6c0008005002203ec02b8745028e3a447cb814484270014004420997122f6c11882371896425c624400397122f6c0008b0b000600d40198c5518923a140eb8b8d05ce0c045c841e181b62e020c7c00506a1029e62181a51699015e6238b951226313c002806902621e7462b83e9018e018c5868c610b1e3cdc62385c9000205147238655097e119431685ab1155004683a8c431226313c002806902621e7462b83e901520294053805718ba3cdc22780651896117c2c9801117ae0f1202bd0751886244c627800500d204c43ce8c5707d202a4052805701f60f2403285931895015e1f487430e8e38fc355812f00ae0b9c0018b7e82632f6c4898c4f05520a941518c61189631342c882310dca1bbc3a3813118ae0fa47c4413197b6244c62782a5189608c41548c610b220a8c62686e50dd61db439282a718a6311c0988b9500bb0004002814509720b9c62e90f70a5e1ba418f84e500b904c662190751226313c1528c4b054e314c11882a918c21644052821481f700140638913189e2c34630879d018a315c225801306e23162035c73d25fd01760c78c4480270fa4828400d800a01949808c4d0d421d2406282b318c2110c14d400981c22c32000c00118ae03ec6228009088a10fc62e8c5909ee385462340098012317400680131896000462b805d188607840358131041231842cb800b18a60a9c1568c4f189a1ca437286ef0e8e42344568c591c1a3152098c0c30026312c0048c5d0002315c02e8c4301c602944898c4f061a0aa4151813118c2313436485970bd908260098c4b00ba310c0f080e3056a0abc6298c4d034a0ba4797406b8026312c0048c5d01f6311402e8c4303c2038c27b8c59011a01ac1048c61056a314c0d28f16841303ec622800918ba13dc62c84e50026312c0008c570b2e423a035c0c30012317402e8c4301c602944898c4f061a04c4361874b0425004e623821717b608242c6805d1886016c03582a5189e244c0f082ab189a022c1588c53034a3b2476380010026315a109c0fb188a000462b84e509ee1ed462c420980d60a94627891300ba310c1588c53034a0aac626808b064101ae0048c5d001b007c5a84009804a0024625820905622f440048c4b04120ac402e8c43034e000462b80fb188a03fc07e81e101c6009458592f90d961d1c0358ebb011602340068c4d18b20f2c2c682250ba60c0c319406b804a01aa104c0091896009410482131226313c152806b80d6163410f421398a6084c0008c5701c60174621820925f21b2c3a386c50012312c0d380fb188a03f402d81e1004a3aec5d0800d189a0f2c155858d204e0892109c00118ae038c02e8c4304124be436587470d8a002462581a700b607841098ebb17422f9a109c0fb188a03fc5858913189e0a949a4858d00d508260048c4b05ce0174000852301f6311407f80251bb60882004c05d18860024174824518a500261048c4f0002315c1098c610b2e087402e8c43034e0784071806b00123aea122c209189e000462b821318c2165c10e80051f0d087602e8c4301c60a8c1538c4d18a60ba412292f884270874109425f828e3c74623421d8116023462685d118b1084e1048c4f05522cac02e8c43034e07840718ebb05ce0ba45b48c528413082412f41278b2e1ca409342099226017462181a70002315c0f0822d03bf2e2c093cfe704120f2a07dc05d02e64af4000931080d7000462b805d1886038c00f8005018e0314227844b18ba1ecc62c400197122f6c000858d01f60b9c02e8c4303c2007c0358c4b05d2314c0ef80a5034e067c0938c5d188e311422c83631eee313462781d5045a084c75686a108b5077e0358c4b00ba310c07d82e918a60784000858d03be2e245ed821d000a0afc3ce8c4e857f000415f859d0b4607840ef858d17122f6c02e8c4301f60ba4629821d05ce009c00c801f004a00145858358857f078448981df000216345c48bdb045a1654626805d188603ec1748c5305ce318435d808916cd087615382ad189e3134489822d0b2901ae5c48bdb03be03ec173805d1886016c0128eeb265a087462f8c4f189a0ac4489823918a606940359093068e1c1415f41df84be01740ef9075080d0d668a7835883bf10f407d82e7004a00140ef80b518be08e41188c4f1e36312a0efc21d03bd101e20380a908b71e3c03b4407815a017462180e31e4d0c3602e8c43003e0014203400180ba310c0718027089a0f6c1fb8bdb20ea000405680a902563a5c22d4001804e11341ed83f717b60fcc62a803500ba41d462f83dd1886038c00f8005061a31740d3812b000238fc06380cd0d4e03146278075054a08c4625430d889a03ec02e8c43003e00141868c4f080f3e840708c531e360ba4625430d804e11341ed83f717b6317c02e8c43003e00144898001034a311c62980df1c5e179c63041df83be312a000c027089a0f6c1ee805d18860784071830d02563a7c71f80011bad0c3602e907481f7113400c840701f645dc5ed40fb81f6313c489805d18b641d41868e3f0d4e317c1f8934c880f01741ee84071c7e1a9c5c48bdb01f6313c83a8913269a317a22dc3f320ea317c74c8c54880f)) (q (ReplayFast.packedGroup 6 0x1b967a985da8d931e6418a45418a1a1502363c6010d051af611b83ef0aea4eb235dc62f05ae0b5433346b5890e103c9be84ac8d6716d432387008d234374869814120ed1a2e0c3818d036e13e22f7c0b51f810f0e289908881531cfc35183c3015201c22f6c347149d179e11b857500ea44bc1cb45dd888241a22e7c1d51f5608fa2e4c6950c2215e22d2c535089a131a2d1c341049a4e6c8c74597a6f642922cac04b1e05159e07881ab031114be068845f8096027222dc9310b862a2a203c6890d0510060e38d3a8797176c144845721fd0f1e0238082878b1bf42bd4363849a0d04144435983e60b2c38043518d123802190c68920910c369af8d8d1c3a443a09cc13905a64542183c5f10f9d0c0e2fa8eda85ff0ebc3eb42a38c223812133c10704cd0a5630686090a26403212fc2a30c1e182c567825f15a227a44a685c303e60b7c38687850afa15ec14a85df14fa11b455042a983e6253214ac38f05520a5217ec48f07ae131217cc67b0d024822179c56707ae16aa15fc051008e05b212fc2f3057e192450d864715a615744a6864110a619142d583d314fa171c12f8dcd0536436212fc64715a60f4c53e83d70c92286c42984d104be2ad402a84851b4a16a2179c647024a2b4a15fc64715a6157492a425f89a2097c154c4851569097e268825e8547191c2f88ad285370bcc10c927717190a561c3838f04bf411c55a406d80da30a2122c5130212403210bc02717c10856084810713b5084e03282b32359084642488ba8413115483e41df9966077c64b814f17e9077e0a6814b17d1063e53885d6800701940014131890a45ea093c5e30d6903ee2f180910a2a1d4a053c6fb05bd01de1d18dde80d7094c8688fae80bb09342ed4057881e176a009c62f0c4e0c1a006c0bd251d002e15a9080800f03c40c4400585d20842001c1d7171900065b08001000e315c0338003001a312c1488b8917b608b44898059000a11340058c5f018a0abc626808b00263b242ca86a50b1a3f7470c8c548027002c0038c5700ce113400280c5056a004a005cc5f00163164630800718ae1134001800d18960a445c48bdb1226016400285910bce1004009cc53034a06a45aa400b98c200040038c5700060034625829117122f6c11689130026314c00583bf07ba317c05386b3097206a462e400b8b1a00340038c57000631840098c530002312c1488b8917b608b4489800b188612e462d8c5d0352317c1f886b28027001c62b844d000a179c62f4001800e315c0338003001a312c1488b8917b608b44898005087a0004053907518a6418c626801300ae318470c8c55006a01bc3508c5f1d5a16443724057800a001c62b8067087a000c0068c4b0522244c5c48bdb045a00040538c5320c63632009c01318ba000c0068c4b0522244c5c48bdb045a00040538c53000e315c0338e2e8027000c0068c4b0522244c5c48bdb045a00040538c53000e315c0338005089211046308c59056a3af2000c00718ae019c5c48bdb00060034625822d000200145858013028a0b9c25a84b918b63174224844118c2316462f837b1d7a0fc41578c4d1e4a3ab43508c951fba00b462a8da518163862009cc5102b6311a003c013015a001a009cb8917b6000c489800d18960a441168b8b01f6317a003c01300c6015c21f800718b1015e001800d18960a445c48bdb045a244c0ef400797122f6c0028ebd1662000c0068c4b05222e245ed822d122637c46308c5f055e164c62686e50dde3ab43a386a1078e001c64a40138006003462582911226004c6308447024d004e001800d18960a445c48bdb045a244c62f859307d21ee462c85d1189a1b9475686a120ea01da006c01300062e245ed800d16120a341598c6107ba244c5c48bdb0002015c02e86a100ee3144623879720e901763a485ea80af0acc630844918763172006c01305563134001891317122f6c62f8239001a3d94624400d8006004c1598c6118be2e245ed82390556019400081d7001a1da462a83ef1b1a0efc496858f18ad00360eb800317122f6c00982ab0566030c032800118b200347ee8c5500aa00ac1bc85dc802701940028ebd18b2015c0098c5680af01940028f388027019400280131e6a3172009c06518be000c5c48bdb000a03142288c610b1e0a543dc801318a1000e627800318bd004e17c81a71885004603380c480072e245ed80030b1a08240088c4b031e425c1228c490066113462b858f07d2318403984570d4201ac62c4011800600142c8859318c2315c1548f3280072e245ed800300ca312c11887e50006019c03286030b5d000e5c48bdb000200145858003046208dc6258c4918a23c6c74281d705fe0bf421e82f300222e3462a844d18ae097c7ec4003842631845c48bdb000a08540018c4b0b5e015c78f80c5189a04c415386e518a61bac75687250eda1a8402e8b890e9a2f6a001c215042631845c48bdb0002001478d83d918ae0fa4225844f18b231741b880130e8e1aac0018e85189200cc10b80750022051c0a2400397122f6c1b880130e8e1aac1f480050ca6000c12f8074842b001410a8c4b031e0a9484b8c49048a085c65e424597122f6c000801110de311a10ece7f043d085e5c48bdb07d200cc21e8f2c842b084c6308b8917b6001414f80571e3e03146268131054e1b9462986eb1d5a) (ReplayFast.packedGroup 6 0x316c1a08c59024205cc13a866d18be26fc31b87bd0dba40cc3cb8a5a98bf09d462d8637068219b43c9877318b204842918c5f13de39f4266903313c5317e336827518b638dc0f5817306ba08f431b87bd0dba065c903808f18bb0adc1424c5b868231640908173224a09d456f89f91492143c31e866d0f7a1b748198797159131661a08fcf11e5315e4fc8a4915921a2e336868a98ab3ad41424c058cfe3012629c347064931462878abc989719ec6254c4da7820d9a605c63b26ae1dcc28986750dbe27bc44985130d02042473e8c0b032931160838880848b041c28982450c3639925edc62f0439130624684c08d17144c08790a684eb09d45ed8c4484eb09d432a848d0d1604f426286810682311462690a5077e14c45ec853b0a7219ec3a090c2989f3a241af4c4d8a761954246867f0cf64f141be928b18863f0c77b86068d171a2c62285310cf63134892831c989b071c71188a91a75312e3a08606989327bc9918abc988f2a9c4ed8a98988b09d42468681068240147e790dc988719fc2d4830e9883276c4a14c3b891a3f5c92d81c897ef397c3cb4a539476276c524489d821e041c44e44c1898213e2204c13701d909d613a840914a614c429d8bd90e822fda529c48d202509d61a082750d16294c54c89d91466284408786cd85920d1c3664c0b8a464682602c5a906152fde33d860708ea0c0a345c68b0d020d04207848d26fa4522345c3410d022fdc81981030cf62f9c7dd83990f321a2c13a8c05062609d41a08aaf146609d44ec8aab1dc61c443d8919b04ea092c6c68aac980b40cc08188ad26c2148c55789d90ce622cc5538a3309b6150c6028ee297ef1a2c1a0868123c612342cb8bd7266212b25fac74105091ece32687b31d011a2e34083410cf647741d0868b23b20c4a14ec29d053235aa345c67b0d020d049d891dd075a0ecc3cc82750cfe40cc5f388ad038e03bc2af9265062e22cc0418a5887b30c7410e427586821a0433d83d90d16476495d831304ea4772189d01f17ce2e9c13dc0bd224109d61ec868b20660ecc95d867b0d020d049d8867f022e44ec5f380ef01e6071c2af8d47172a4a8c7c5827b04ea360c18990df18de34ac6928d1b180e296478844c1891a40147e784c0844b37dc11282b325e52fa631584c48d17449434542f185e20d6a345c68b07b22fa45fa853124312fd65ed8be9891a0d0434090051f9e38b470d858497c338640764753a1620b8a345c34107b21064345867b0abe1d4c29885390a764ef423d8b3197b203123a9c681068212348028fcf0986194432a831506b60d047e785870b0a09ec0fe8d832106131c1fa8b308d17157c2c3903b20810f663a983d9097214e42988bd90a76177c5f08741224a1a2a53fc9f3139346bc561468b8cf6181c181847b13910f665f487530a721234340853b0a621a2c8528be1082a29fc26283db1b1a09d413c83d894ff2f643a085df0cf6193425b8607139310641da830301b6486461c8ac313922a244ed8a7e97d31d4c5edc5390a7614c45ec87410cf62f6a5ecc0bd22391a2e3a9853b0a7214c42918be10bbe10642468681068219ec5fb81211f9e1a2c00f874117b22fa45edcbdb0c0d2fa6876867b246a037c06d81688ea72f8420c848d0d020d0480284f91f9e131c7169319098643741bd84530ea619447228be90bbe2fd41a08fcf20d62f6c0d584c71c2205a4876831719392fd61a08fcf1c5a19ec2eb82710c0d2fa61a08681200a3f3c716848d2632437426384f908a61d4c841811b008a3f1c9754be18cf61a041a0903317ce1064246859723c6129c5f4852317c12fa634083410cf640149b08fcf1f8e22b47e684c707ea1b240b74be7a29a14c48be4be1868240cc0818bd897b711ec1814bd98bbe19cc5228adb13e63b8c38787790a890f662f883d901c231e414543d99b1a092420c83d926be38741e98067018a3e3429d8689229a145c984855697af1a2c27f4bd181fa06325d3c113022a00aa3dfc51d0f7d1f3e06f87ce893b141424e4005853a00125cac643230d2e461a09362971b022c9b84b8b83623eca5c4c5131ff92e06287819696ff14fc12f42f38ca20bca103c1dd040d2da6064933496cf00bc9ad4b63854e3a8a5b0c65126352d560a5930696a301949804b4d8a32401a59dc08718cd2ce6242936696634a4c7a74b2b80c247fa58fc2d724f91f06342906c88bb11743e04b0d8c7a3fda585c63b2331109e2ef84268a8f191c2a34b098bc23792264c655099127b616a91f293b7144c8ca49558b822552489c0c10391230e1f98f8c9177121497081888e57014439548b7854a41fa456c1170236014c8ee48ab82c6437a437c3731d6d212619a9189241d211608a83a909551f9684d833683d308640f447a1858e1e823ebc399094d091631d82448f9f114400547bfa6d21ee681084850e52411a190c64306411ed61d690d88f671f0c262479da39e3e02250c10f09411e5e087851303291e3e32884c4828b1efc0a2476f821e296a136c0910a2a380c13647538c7e19349b986328e9b0e942c247459a12344a394c9ed0aad1c9626280ef1f61193e12981e886230b2c17143098c9e0c4210ec30906160ac410e472398323fec192470186b634ca37ece6d05d51bee32486eb8c6e3ba2374c5e103ea1e0438493890af51b9e02b862d264d))) (q (q (ReplayFast.packedGroup 6 0x38b47b883ff0d96374c3b8821389ce1104293417982b636ca074c0eb0cf61a040208da30aae4d640b9814701d2032c0bc92c504260c4c10a8cd886270a4c75084411b95084e33d81790d0201042ab81730426085674d909c842719ec07586810082368c8359359017a131c71683ff1b8d05e6065829303420adc075867b0d0201046d1906b0aae4d640a3853f017a056c0b284c71c5a1134109821502f20c4c1ffcebd06f6387423582490bae17f47de4313a536339461e88551b0d08566738c3f0aa23622109c2b716a20a140eb92050bad05e604484e7088202bc750805917f503a61498147192232240b0815b02ca00046318be31ee2033471f8ea10d4e11042248ecb191e324c1098c7c80830c4c0208c8901d605e42a7804101d205bc0b8813713e10106189854f0a6a14dc044817901d6051c05e804100b2085463a8ca325ea09e4140827f13e24e0c6a78d291a2a34bc0718d4903a600cc82e88d2842b01a405e83410206039c018816900c604f425c835b0112352c6a181a118ea016497a8279050209fc9c180d5018a0a346a78d291a2a34bc6a4836f087e074c0668ea6808303ac2a7831300820854606815d199d0856081854f01d6048c0b4821501d332842358e788083051c05e83ff1ee238fc02080e902c62f8c13c8281183a074c60940e9800209e41408cad03a6329a020c3ff01d2016c044804102c614a2020cbe325ea0a049c18c3d1826010461a4529811205cc67992f505024e0c65f8ca7008232e2189c54f02f203ac05e8257062634ea1ffc3ff02ae058c5fd43ff993205745f64313811e153c0b98cf3028e055c0b18ccf181a3dc43618e3f1d8a1a9c3cd8b6908320f741788d49083a0f8c6a78e1d1a950bc672c8b10842b05cc679417b8caa3abc3ef417981d60d04340867b04ae1efc2a781790f8634ea0bcc8151672408433d87bf0a9e05e433d902102c61efc2a78d3a82f31214340867f0cf605bc0bd821502f1099e06490ae842b044c2428067096e38641b9924702de051c1788ba71cfe07946678d431a52173c690417b824233da0bcc7b326de0c520bbc215116a043c446415182a222744454151820e04244d940eb8a7e02f41a086810cf61d5c0a883130aae1dcc0ce81ad035e4c647168177020e1a2c08d8b07193632dc64c8cc101d628d451d9159112103ae1a3817d0f7603ac29441779182228c0be8d07112e3e8c30988be82a305dc340854f068202f429b818b0eae33dc044817d02f205d453088c1020e328c7718d3b02361c3c242904716721f0c34d8e0d2706045c66781511a9e31d407980c9114a099c59a8ebb05ce0d1c5ba41778a9e02f41a08d910a6e062c3ab8257104e20a44518a3f020e142467b8ca302f605dc08d8485208e2ce47068e0f2706045c6a78c0d18ea03cc064802f114a27fc1ff8d2f04e200242ec43ff966a0ffa5bac35b1a852cd6146829306be350a4ffc829104e28cc356828d08c1229633f843f0886352c6a98fc31c310ffe1ff841f059a3992448d31d14911b5e28481950db61b5c72e876320b11d5e05e83410eae14dc0c589e9136e05f42a78cf68eaf02f41a086810cf60c4c2ab8773035a06bc98c8e2d137e27a444989b70eae05f44f18d071f4622923b9d3590386155a345c4851c36411a309d1bf0a8f445c36743138d0219ec9ac90e30aad09d64488109020e278205ec341017a45347e785311f92123426184c70ca211dc1df424597ce408205ec34104ea4494122865506261a2c32880bd13de29045318add143e316c1a391d11f3a2a142dd909e817b151c05e89be8a8f1a041a0848d04ea4494122865506261a2c3b988a5017b091432a83410ca21a042468275224a1914189868b0ee6299c05e850f18b62814164924b25a2184c44b901f094e165c0898115070e4a642a391d91589229695389b68ee718dc1ad88a50ee626fa452c8a514562824287866d2495229631b835b0ee74eac5db8b75227a0c5a345cadf13f229a45248a250a1e18f46304313868209d489282450ca2195418989ef14822af44ff866d26fd0c4e62b90ef062619b452989b686270c4c4df900b14b50c4e2878ff11ec613349e04245a24a0d0413a848d0d02316427d85230626315c877848d048a1a2c4f789b713c6143c336922a8d171dcc520868b15791dce529866d0a1e1e4c39687730f4e402c52d8a3b1cfa4e9471b8c4d243204f42958ac71292191c29cc2350cb909160e385390236311459a88a511922af426a82448a7327bc4db89e30cda133460543138d02123462c84fb224a0d0413a8c5f062612348198103042e22b407780f3098a14e431b852317b227bc4db88930a1e19b426d8ec297b32294520866d1dc60b2c3848e650e5a47441b38f9d068a0d1c9458c43143d229628790f309b645bc451453994c626fc452850f09b643ca189c34104ea44943408c59214a123427d8c5f0a7614e433f901f022604545ec84a702064a6418981e51c6a2fd453189bf1456143c8b74bf58c6e0d045fa89ef136e26c42878c618cda0d1c7b14bf586822fd452086cd143d2fd628791f90336023c5fa4c5f95be27e4524850f18b70b2c336924920650c4e819848d0d02129c02983750cfe4a8c33d856d062531661a08c590242316c287851320662af262dc34118b204848928c5b136e29048198a5298b7) (ReplayFast.packedGroup 6 0x78426286310a5a3cac18741e19f7a078422181688a5b0d0417c867b0caa18c4627830e88c319541a08461098e131429b85350c6214b4187835f01760ad4625452d88c2131c29b85350a530194182852780ca3fb2230c341017a195415f85370316153c70c881508ee3ef422181e102d233bc98e831c86272f7444043058566312a008c47d00210afe2618477091e3ef2140cab5021e27a2121c2810b09088e11e8c5c842b148c10a88c1117e090c4494215842a135456a82b113f108564f182151569084e8df8881020e278a0e6c17d02ed07060d79319212904be98e812e8347046c59c811682a3088c5f2412f825e04f41a0804102a2068c0e681c10a6a0afc0b480db018a036c09e8655017a092418292a10bb64bd4109828508d63d0a182c13d0cfe18bc076856522190afe0978341008205440e6867f057e2ce440a936f060a159470c42bf8cfe01041a08151034607340978535057e04f432a80bd08861184012849124ca0b5c6c284c50aca0f6c23584651c16165412483130bb111861a08041034604bc0a881cd0a6a110c09e8655017a047c4f88d130036118431780ed0aca0c4c1ed846b08ca382c274c2490bb1118629a80bd08c2002414282491fd911862ea879f08c2084a189c341001229c41428eb5243d0afe09e855f057e49941898d130b15110e013801d023d0c4e32a8b110922499499f84c4857f2ce440a811320120c12097c31d025d073632a9121103a209410784d50f99070676081a2834b04a417241a382a204bc32a86810cfe19ec9ac906b057e4c6471684c7089a031491781a3061e0ad423b925507b5068e10d84771f79054609786810cf614dc6d1831c825f1a0433d812f0a6e050c2ab9319237504be0978655068219fc92c8151090a2ce48108815042e045c1828da501de4b34602821c82a319ec340812f0ee60d040a8811b0a9e3272097c655068219fc17c813d03820c4c09784430c620b5c98c84c5039a14d40d180c5034a05b2097c017003e018409741cd827a05ac0e691fc8383070406d91fc888740647598e7a862704f432a84851672408440a912102260c145ff8bda84e30d0413889bf0626110c05e9021020628ac170870f0dba30645304443858e0b241658fa313f50c169328fa3022e0c146d24379847a3632189c31304e2189c890837887ff4a2c076431384e2189c8909021167212141894379902a408459c837907fe03bc23b900921d50ffe5f0881486272ffc07784c301da14dc29a859d18950c161b9936e85ef19fc092855d0742497c39542bf8aae056c0d6877284e3296c98e8341017a0104138825708ee0afc4be89bd118a306436d8e5d25ad0afe2688a2713720ac60be810f17ed0a0680481fd0b1509e68ec866684e34c7452f84d108ee292a121c50902fa120c9168ee2847f144c0be848309d20c9210ac17d0dad084e70e83810989083e09e865500ca019c05d84c506be18c490f41a5834a00741e78080834b04f41a0817b057e01e4021928b04360c145b18c5482f736940bd41a38682058492c81a316c60d7c75a82b11cf60b5c4f88d130509068e0b0813d0cfe4ae4934926516a227c468988b7050905e64d6810f13f904a64db810f147503ae4d8810f142d03a652d876f0a8d01061a080bd01d60be40c580411a0603a41a080bd01d60be40c5804119ee2d8c02080eb068202f417c818b01d209c467f8d07053209fc59d8c6d01c2051c760816102b605948358d0d1936331c2638e2d198a3004985805b07fe032436281291a1504be08f816c81d30d0405e80eb05f2062c02080e91a02340c09782930522341c17b8cfa825f0d0405e80eb05f2062c020812f1802059467b412f868202f407582f903160104074813d198e0b9c6808147019a04bc68382f719f608b467b86ed1d82069c686412f868202f407582f903160104074813d198e016c32a82e7028e0d140d28cf7025e070476086c520d6343426393191c5a113418783ff16a2342c67f8441174103a60758341017a0be40c5804101d2340a094c4411d9103a633d86c8808303ac340867b0082155c074812902b6368433d80eb0d0201042ab812902b604f474d817304fe4272094c0e901d619ec34080411b4641ac9ac81470a7e02f42638e2d07fe04a416084c720d63ce2094cdad1b5604a466b40e981d619ec34080411b4641ac2ab9359028e14fc05e834101d2083c2638e2d02f20ffc6f58ce503463dc4365877106be0ad46f7852c841f04f41ad4179a0d6051c263844d21b605e41078ce703461104109876d171a0c4a107c14720d6131c22690db02f20a3c12b819f1ee21b0c3658eb90ee2084c107817d0485083e10784430f9e37ca107cf710d861d2c71f819f051e3a845c680cb187e32446509383083237741b7840282f3366c66a81298346083a074c0eb0d0219ec0208557028e14fc05e825701d24bd413c828102f2068410a81290a4e08fc6cd820f19a9149e6b38cd1041f139c220820f1ee108fe0a381d3047e1bdc35286c511a63dc4189cbfb02ca3362094cd991aca33940e981291ee108560ad81591b8e0a4c0d08c2700b203346e5808909ce110405741799baa374c6ca81a309ce1104293876b0eda1b145c68f71185e38c466e40e981d619ec34080411b4641ac2ab9359028e14fc05e80e91baa068c0bc8cdd098e)) (q (ReplayFast.packedGroup 6 0x195c529412d86e64a2a088c31d193903fe242901f26de2e9c1b984a681d302f41a08011147a019c00f80e92216197c30782e122ae1c3a074c6810682136c26b80ff002209ec07440ff890a129c1c3901f00a6226408b8f9d276203bc44d889f105a14ac45040e9868228b4340901f090a129c0898053017a3e741cc8ba7252e092c3724067868226dc008806713dd02ee7388c1880cf02f44f48067002202f44f2801f18321b6c36f86dd0da21df43988063137e0d9c1a380bb0a46151205dc9e326d226c2033c89301d200444f78011017a279400f89e909b6306436f877d0a91018e26686ce803f07840588011017a02ec03386570682018c46380ff003e071c0e68cf6803f018c0f0813d068202f407f80110cae02c405d88c700ce007c4f2868113d204448b540ff831a03fc01381d4822305f40a38cf7198e0594072812d18021b0c71f80310d7e1a9c0888223137e27bc0be866d047e01c42e38214847f0aec5fc422391ce23c45f78bf8842b484c33087a70db21d543b287d51fd20e1c20d83fd13b22e04047843a80c702c40818011042a01840318e2502d21f2a10ac0b1002202ec10a89ef099a278a10ac0b10022312405e80bb0022279447c82152216198210ac1e10176170c2de89f3019627da0f0c0bb003e26c20eac65517a2062c8ad80c1036e40a40da8c4307b503ae6d2802b0ada3e8a05dc10f0162296c081801f0d02407c07581030d02407c087894902061a0480f8107110202f4008810300ce02ec340901f021e075455e8281027a02f400881e103e629fa0f0cee10e221ec40f084810c1a14ac32e85c30b7a2afa0f0cee10e0e1d8c0be8e67047a2ac423c84eb0a460ff471685da83ab043c05e80110d02040c05d901f1562019c00f863703c233c43d381d5042a284a0eac0670cda02f400886810206407c55881e11c6e07ac092863719e21e9c08793a503aa05f455986470a7224fa0f0c10d021e02f40088681020602ec80f8ab100ce0d0412b8d4703d63b84383870f0e221c243b186dd0ef21ec439681e1042a0d9c1b58349069615142918ab5188a212c4a4817d0a4a403c15d8b810d5a120420f84ea842b004442e894101962ae4107c6470b7a19720f0c10f1899032e33f91d921b2157493340bb821e02f43408103203e2ad41078067042a043405e80110d02040c80f8ab104ae05f411180bb02fa07841a485c10b8e08fc770870f0e121b743bc872d17022a0c1b580cb0d5d08fe0be81e106920b2c3e9871d0dc60c9a111c2cb0cc245543d387b103d61b6438e873317020c9c1b5808f0445085608780110d02040c80f8abc841f195c00886810206407c90c41e1a5ce0d9a0eac66d274a38dc33a835d056e07ac36f823d050a023c5c040e9868226da033c34102061a0480f8128803f1a04081901f068204a4008801f0206195c3408067203e272a033c01f00ce043c4df4067817a007c340806681631a048fd40678206407c52a80e91375007e1a390f9068e0b443248257003e1c74191832506ce0bb4397814b1ee21c5c36182eb1d720a5c0ea824080cb0c540b5401f868e416a008c0bd04e24c74032801100ce02c4081902103c20d1c168801f021e1c5439687a70e3625220f0c34713d205f40e0c69f064902e622b84168163040c81089f9021e2b22033c06504e2004405e86cd068e27a40be8722802f0d1c84f401180ca02f41a0867b0d0200446c8931d002e019c52486490162121481088150e5214dc29a8a3f136e0b242848dc11cca02e451685bb03c2291a05cd3b11f3a29142ef8a32816301941a0931d00ce292405e90ef146a19246c88a3f136e28ec16490b9090637049bf87070e1e18742b887590ab229148ae849e80cf0d040819021025101960088341017a281450d89b125a6040c81080ea803f0b44384871d05c20c94081817d20420a0200bc01104e202f41a0906b0a46005c8918829102e21344298347047d005e107834100220d6c0338065003e005c13882150162040c08f91211052205c431886710121914168834726ba3702058c2150682004405c835b0162018c030902102da1f2c0e181c0842b004418a420f80c6018400f8017002219ec68c811f041e1b240b6420f803e005c68c811f0682004405c835b01621f2c0e1907103830c5c88d8897196104be29b877a8083086c2fc92548023004423b84710caa01042428b392042205489082f7077221bc9b78216808300441a0804104260be410782bf025d010623e84690022192c340867b0082155c09785ef03863d1c0e0412f8d0219ec2ab906b002211a417c92d51895010602080110c9604bc05e83410a6e085410782bf88d207867f685f9189502ee53c89cf056229f2008c0110d02010433d813d0282068c81081430ee604bc05e80bb263a085205dc13d0282068c81082128023195405d85370022205470c911e81770afc26340118cf61a0400881e11d821dca008c65506821a0433d85570b4a14dc05d801106be13143188527061d02ee05e80410b4a1954340867b08fa155c29b81e108c204bc05d830506261314318830f1c5e312a189c47108fa11dc08d81731f7a0074781807f062605440be88c0860b02ec2d286810cf6155c29b830483c3078423484771a4e0be429441e18caa07842218ec1057d110e76084c683c30be432a834108ee) (ReplayFast.packedGroup 6 0x1c0c3728339139e0b6c087847900011b969e3864d0ce3486459346678cd629f424680a314de157c333903b277219ac53e81730146190453c855f0ce23e5427c805d065e148c4c4903f080e2a1490c9193208a44ca333c0a30abe19ac53e903b09fd0cce1a08666814719ac53e93b90146121c2d9866b14fa028c8f1800d0dfa0ccc9dc866b14fa061453780a30a32121c5458b4d172226240488723065e273c37281f5239e1c5458a4723a77219ac53e86fd0666028c5a68b9113124d7c547817314de14642438a8b0ce2184481f8a91232616d436d87832022210a199d3b90cd629f40518519149e2a2c1a2832906660c8481f8d8d150a2a4454785b51f7e427c457801f14191bf63358a7d01461464243933a866330dc0de8519090e13fc32182510662174c371d0e106c1028e3358a7d091a19ac53e80a3277216ce00693270306103c23a85b3060609442ec4427801a4c9c809840f0666176423a8e2e814729e4545866b14fa0ed437180a3091a109a051ca6f072219ac53e93b90d021bf427880a30e4309348f3805c8dfb1a049dc86710c2a19bc19d89cf049a043c4c48b0b2189109e53c8a6f07224ee42138b91014726240488b210146012c37e8b46884f4ee4574866b14fa13e427d83fd0306109c5bc81c901a20374590841b01222622213d3b90ce2184434490031312273c04881f5084d1b8e3358a7d091a19ac53e87210a2e4494371472194f22a2c53783910cd629f49dc86710c221c841a083291312273c27f809103ea0ff42134721876a29e45458a6f07222ba4203903f0dc70ed453c8a8b14de0e4457493b9152248643718a8f0aca36343289190895b0ecc87884ac8e2b433402584ac8e07028c866804d0b151bf608789ce88e729dc2398a888ddb0034249931300551b8e337861121ca16d487346d78c661b460068f528d93146c34146c581222c6a35fc39d23e10f1610c924c853f0a7c1e246b98c622fa2357c517080d1ab628c902c8043139420b400d804211dc006469f8cd64b62033c2c900cd029605280708d3b3e445b4469b8bbe156c71c4021804220d2345c2530679199e1269017067618bc16981bd1e763fe230ec633066a4d12309c6130c3a2b842e28a8c8c3b16fc2dc8a888c2724bc4ab85b712b516c6317862b0c6216c487d91bc8b9f17542ed82af268916ce2318f0e8b5b2c2c17086150c3640d22d2c64324be128c39545a18ac6075c2c3459d868e4b9434e820e8ae301140404551a3ae25a22a3c45326e5151609283ba8a731284087875280c3011c030917689e7021c0468c6a88ab13cc22a83808a6b0d0419b452d8caa131407686310269149628e84ae89b337e42564135a45e4b1a030c7b703ae1364296852503ae011c0308d83026a0814804932e8a5b1edc0eb83f701da4cba294cba709550e5e24c803f072d124e24a84928a4f14ac24791648927124c0154525808e08142ae932e89eb131c246853c89b3011c75580b521221edc0eb84d90b3e4cba26cc4f52656011c75580b509b2424227ac0471d5602d484887b703ae168499744d983ae338c10244cf808e081207ac0f51a2511e66898b110b1110e621c8cc888df017422b8ff888c319b4524441f8ada092c2eb441b8682093414343ff819a08e43818fdc878b03246f842818ab607cc140435f8ad615b45d3435d87fe38b21a5c4d1099a260a1a4d13911f207c40f9896e864b0004656825b195d0c8e56484cf15bd0c4e1ad920f20850bee6d282fa860b2c2c17042f99206242426689008487090c8ec90d085d7093497942bf8bc20ae40f883c4857713d40908c0309510a5e315862f0b590a161428aa90bc62692142c5e10bbe2632140c5b90af909ee8bd862d203909c616b86b8847f1bf41b34223820e4b4a0e0c17d033102c60be8c52802300449d480b113f102f639086dd0f2d02c61a093a90022292400880bd27522b5496980112752043c0588ac883330d1c0e0412d820e3b8c23784d923d903a60858546803f121400f40cba18237f2033c6491b81007e253936f025a4da2008c0cb00ce03a4165801f002202f477187070ec63b3c0cc82231b821834323825f0a1205f47f984eb047a0ff47cf8adc8447007c03380e90196066400885c712a50666771870f0ef2135c3e840cb80ce03a400f80bd01960664771870f0dba0b2c336850f1832399453e868127623e7456885df15410666033801f01d23b8c38786dd0196004405e8ab11832469455a40cb80ce03a400880bd0d02088c0658a4d14ba4ec41588a568197088c008885d00ce03a400f80bd1dc61c443d8819902fa29ec3668a1901962b2c107894a83330664033801f01d23b8c3838ecf0596314c111801110ba02f453d825f1432370406591c315950666033801f01d23b8c38382cb0e1e1b743b182230cda004434085091cca066454293b1047e107c7f48abc847f019c008868127620754623422380222b6c03380e9003e004405e8ee30e1e1c4436e87b12336088c60c8aca8447019c00f80e91dc61c1c76782230bbe004405e823f02fa29ec2368a9a847f0de47f9422380ce03a4165866d003e004405e822322de3704284825e8447170c7328ab10446142453d42239f3a48fa10ac19b052600e601c8ebf0d2d078631b85b283ab0e947d740e9802203a41a08a4081d30d040748067039b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6f491d49019f5e09ca462c13d118a162a473d091213629c484b80b518f2228a469c21f14e24352463c39b0756190409e88c70e8a160c39193b507f2458c70a8168918f04f4462cbe10b0d0bee55c85bd12810a6e17d827301ea436409286bb0cae0a6a17dc0f504e64b6c17d48b78caa4b2a45ac5851f32161a44ec0ef022e014444e48ad836a3caa452d2331ce5228e8d5828691431c0c7d1489fa576161431685630a5122762c5889b8b0e0ecc3b548438c5e210a44cc39f0b09210e91b858681eb03d41e2479b8ac20d722cfc47508c603121e2d2a525050bce05b891281eb195c13990d9024a01542ae864101ea0bcc95d84850ee103d686c812500aa0e7c38180f5053715743298641215249940018843249d03d632090d9024a157402a839f0e060a6c09e83ad0f6e42a409a80f5078a1e6c0b4429b827a194c80c829b061d0bce3298641076e0ddc5b082f307ae167c25f489780c20fea419d03310664772448c5df25d922368198c370a324d847e78fc502dd1f9616987e5243d09ce139883490a713344299328911716d42e19241099a2512440d09b21220a0a433c5151529214e2de8942906b20d442947df8fbe253a42ec96b1326276c4ce485392b221362de8ae2906b16d42e1895c8fbf16f456b41a192aa06844aa87df1255079e0f385d882d705ac0b7804522ed1e3e24385190b2d17de2fb8ef088b718b427c42978c86121c319427384e6116c32b82968dcb190c1508770852f0f4c4148485063a1e3c0a182970bf2119a14bc485236a0f4c3c7829708ee2132233c46710a509ce22d82fb04e50c0662389d885f7194c1e9813d05f6458c29580ed092212342d392b31db208640d8852700f249b458883fa84e7116c23386e508b60f4c139863106021e3a139c45b0dca086c13986530cae11ec0628143037a4eca372c27308b60f4c2d78d4d0bf220d4429435586aa0d5c062427388b60f4c372916104e51b96372845b04362172431c011051121761e984c70286214e23d80c48dcb116c1e99161256516ae9b286e4895f148425784a9094e0e743cf44af8a421224150879f075e12ba2d3c62d096216aa200c657063a100222dc45b0b8e17044ac459f8b4e167c3c781430602438476c484d84320bcc242814100564d9428c8e12852f16bc14b8ccc909719e4303484996720ee440a48438c5a12d495948358a6e14ec22e479d890e1e7214ac109052914b60a0852c85f704f429583d30c5a458c959853704360bea136c5e304d920ce1cc879e905b0864959479d8c861e72414c3d326dd209e1a092dc8f07123c3c1411981e20462412c7171521091628e82448f7314743dc471f8a6223ca186c65106191c5e2f68717141a28b4527836703321cb40be870914fa40cc08190b9139d1c5e5068649104a28b45458a4f2432209c629871f0f521c5c8cd92df151e082c3289316904f05cc0be914d14f9209650685ed21f2293a40ec4150ba9205e99692548bfb043c6e045fb8bf617f406245ed902e281c40b85ed144d205e5168347141920261c3810320451f7e2de8a868fa712143c147d1854212a23e7d36111591f3628a850f14d51f2e05a8e208f8702dc06081c28b4b4bf4262400d801a169226cc00d09b11efe0068de88f77003485b452d801a14b2249c00d092504d600681348a5300342944527801a149a1afc00d06bd03fe00680fe81d70034075472b801a1caa3d9c00d116d1e7e0068ba685ef003417b4243801a090a0bdc00d02f50c4e006831284f3003413c479b801a1f3a3cbc00d109101ae006806a8d77003435d4209801a082214dc00d05351e560068bfe8f0700349234691801a1a42181c00d06051df60068ebc8ed300343b44009801a0022005c00d00151dee00687de8ee700349cf4771801a4a123b6c00d27391dae00690088ec700349a34757801a485a3a9c00d26111d0600692ce8e53003494c4723801a4a8a38ac00d1fd51c0e0068da48dfb003490746f5801a4842372c00d23051b8e00690d08da7003486d46c5801a3c7a338c00d20fd199e0068f768c3b00343a045eb801a3f9223cc00d1fd911960068fe0866700347174331801a3cda062c00d01890bee00684648057003401542a1801a37e214cc107226906862e185b51259028e006866b0cda4ee4419883714fa028c320855f0c3a29bc23c84870a3212b40d0818503060a84209841509ee483c0158633039e094c72292f30606031c17d853513121c0c0488b29162e2c7459181a90532111437a42fb801a028c9dc866b14fa06840c2861d08f214642af8487095a0a8420a802b04a64bcc2fa8641241e060c37142a1801a061428c855f090e12b47ca8253257600aa0d0c00d2772028c320866b14fa187423c85190abe121c2568a6f186e13fc19984151312483c0d0833f25e63c1417d87030d890686006866b14fa4ee4051861d08f2146424384ff08261054320855f095a483c3198e45186e0ccc4c48a6f0cda094c2e8833100561c0c0718091161e2cb458e8b23088e0a842f581a10f2a1b4c0bf461d801a157c20785db04a616cc24983b11f5d11e63358a7d091a19ac53e866714de028c2af8641277211e42788f9500ba09444c487030c3a0244326866b14fa145c33844798146157c81d866b14fa199c28b868114de29e4051855f0c824ee402e89890122) (ReplayFast.packedGroup 6 0x12146d74be983e642825f2c4d116c117f62ef89330bfa23fa5f1c1f116152dfe2ef893d14662a640f982cb021e399c6e0817302fa45345bf4be1849a4e645a68b17003200743568bdd0c5e2a7c80b4bdd80ba11bc20b4bdb8722278a585c2a316161baa4c7d379131d196e56188cb12b6196a40bc565102d2f669bc89e2968f0e442c0454189ae150258cc0db246924de5a3893691632a5426a887f963222c443f499d8bbe2a542f1899d13b625aa07ac641090e47744f680f489931ca42644bd18caa0504248923a843b050410e4bb7890a14a2108c55f0bb608449794ba785723bb25d0c219061d05c608f817097230ecc1d088a0971b1c5c2c3465b8216196a0f4c2d503d12e2e2428655027a48ea200c485203e4d9410b840096f319043914b758abe1c8a168c2d1064d2d86087865ba16a419432d43cb868209341e542679df6099a5a6d399009e0d8a464c1b7018922be26688c889bb137453c84d5115d0a5626a8294968f177c2f088d6922f2b5c48b493791ba178c49b4b358be236349af932d1c3a16ba596cf591ca20a1a594cdff22b6130a54fc8cd031109f6026827c886f02d416082ad114610dc143469b8a2a142454f45a187221a6a110c5a104412c9e2358e0a800f09340034b23856e4672587c2b5162911ce3138629161e2c521c5c38b08e52c8631c8f6c963b092c54e4b1b8bae17642b58416962f4e64025836296270c0c2eb4acb96262b2a58ad179256a13ea40ec6d1103a00aa587c2b5055a175a585c60b15192c1e2ac8aa895d3156c2cd4ae18a263142511c51314452b5e2f8856524412b2e55585e3134d2b063358ad495731b4414b4007867a2ac40034ab7a53a410c0dc833895670cdc1b08ab1866e06d419e4a9b877e3df42ea4a738f9207220c0c18109f5298e6038a9b1a69287e5208a63068e287a4faca7313ea2ada54aca950bbe17844c54a9da72a0a0a1c5ca9d07162b0254ac9930bc62a52554c5db24e617521c5c38b071e2aa254ec38d071e2a5a458c5e111612a6e1f18d36951b18e48c54a89804e146420a8bd6950f10342ed48c989aa2322191c32311a129ee3368a4494d7485432e437d86fa131252fc4b50615212640a83731091292e52584c294bb36341df4a579b02131a52ac44513f5294e07088c2946b0dcc722477598721dd45f88a348f0715946ae8783005529361df8d312029221e072930306a521f62b28b9489a721f44cb84d3110d292e0608f72948f009c1dd487783623b62439c87709ae21ca40bc5f1102e3632515ca2b1b9910ee290843a948735e40a68cd28b1f163c2c885931b89163e6ba858f1afd28f636885d69477014c1dd4a358eea2faa515d1471851289e946830a8e3f195409e871e91431dac450478b8f161972511c5091569286628489e89427135c5418e5b1bf9283e8e98dc08b9319743d387a90f0217220c9cc53032633c2503ce790515185e30b849e859f379c1d682cf03fa13622fec649059217f24ffc6490cba1e9c38491fb21711e6e0f991b08dc315745ca41f98dc207e238bc55d0f35169e32885a68c27195c38b459d8342184a29bc6470b390a8e30482a2825f04bc29b472186821c824fec0df171522662b0889889e7022427947978c7a44521e5c3cb0bad172631c85c88bcf016474643698a1e0da2196c32d0f2d00ce01985e686b3170c1ac41278a2a049a4fdc3e926710a8e33782a28d6b146c35a49e5891a165a4e5c0df1e81261e3368e3686970d2c4c349918d12400a1a5d2710696135c4c848bf9eba014c1de44dd89a2137445f49bd87a61944242872520450a5631b829523d526ee4a29227245109f613e904e9373197c77e87a7056e1b648dc828a91cf145447348f191e2133447649b38a2614544e849ad8a2a283a4c6c17101de05ba4bec3a70b1525a60da8f3a8faf12a43eb879e89fb060c4ae84fd0c62320a4aec18309fd16c631285b090cf144c433491792ba24542da891692bb170c2de8a4292b72b0c26a88ca9117010451085b51445214e56384cd15b91f7e445865710a649043ef4955943e133450b494f8a26143c50949358a2a143c49a45f98bf216ba4a2c65121910c16164810f07220c124a0c5310f7124fe09b879a925f144c08790b2925b4e0c145492b81a20a1a3c7c78f2065244e051938f150914de29b87b88fa7190c3e949039b7e0fa461349018f3e407a473c509153922de45b890a918f278c6fd8a16918b124c0c08cde916f37ec47c48b58682228e4518282913b1924164810b09aa42fa44bc0d308bd09ce84d827290e3225c8894691890a19044f686908dcb124445b4691a1b203d61d080f48bef0eb42c244c9892613e21e2c02907890f5e2c18134878b009c00e82fa84e7087c152828281eb15741d986e4808303d423b80f504e60f5c02083c4880322dc08b404188d211f42ae8041018a04be242812e87af09cc07a83c50aba010432a85f708e211f41bb88b5018a0f5c26443d98c82157c932418fa136063a17dc6e305371dac2c242118be643f207ac29b01ea09cc32b869104224b8c316862705f6227481242fb8d7619041ec421185361a4420082110b7a231417d84db10e1231626692448d2303d41398691113f0e9c44f4691853609cc07a846d0d76190432a813d118a24041d5839b0b061c8c463824323b2239c2488691243e)) (q (ReplayFast.packedGroup 6 0x2b5c9af86572432478c1864199802a07ac2ef8edf0a2a2c348938637111646c438687111cba1e1433a869f0c2215fc1c3885323ba2b4a0bfc01503d604b42ef91270b824dd4210412d825a170c2ef801503d63b7c40b88f482eb3dac08b412d8a2a177c00a81eb1615005605d8d47002a2aaa086c2d90c9d02ee05d80151a8e05d455181d1021a04b402081e1020619542428107119604f49b793692066408c91d8373036206dc9368271009203aa096c12d02fe2f8400a8d470c6e2b1453d93ab15b505fe00a8d471546269c0488adb2406040c31b903320462b441c3866b0851043609680bb03a2351c00a81750bc604340208acb17c22b6c522817f25a62ff456884db0446232a0bfc103020e232c9b482bb02fd04360cc80151a8e2b2c5f08ac51442291414c810c833300546a38a2115962f84562909e82eb02ec81081031a8e00540ba81d1033201040f088e70e3e14c43e74199a042040c0cc88151a8e1a244a087b926864d7c23b81a0833300546a38067135a07820bac0bb0bc600546a383210022269a05dc0bb1a8e005453f40bb8176351c00a8867033201040ba40bb9a8e005405d8a7e81d30b4c0f640bb817603a40e8871f0bc600546a38ac3134e2b440fb82b1148907466a3801513e506664f98a2105922b0c991937f09a211dc051417595862f9c4f940bb81d2051c09680151a8e178c05d899d052a27cc1808649060a05d451b810d821a1b320bac859060e0adc3ef8efc821b04341648649068e0664176823f0e1605d41a981d1045607e436143058cae4c8c4fa8ad70fbd0c0650a89db14390a564f98ac313b6043c0338a1c81770c041828011002a351c32b8295069a02ec50087070e221c2476787b10e5a0d641b28a37236e245c41243598cae285499184d108ee209205dc9af136a0d1c1ac80bb13cd0d6634486af0ee60d6c5a1434d93e6043c5614305802a351c4d34301802a351c4338301060a2f94087806708ee282a182c0151a8e2a5450a80110c9219743d387b10e3a1ccc1b28295146d0c0600a8d47135e25ac32480110cba1e9c3d8871d0e660d944da829590b20c1401186ae81d300546a388670cae43b408d834d00820c5c5a0829501d20c0214ac041052a43cc9128659142a47ac44a429593be0a5444740e99a8e0054876811b0cae0d340208317167e04b443385e306b20de400886af060a2b4456188cb148a256c0744305860a4e64317801d17b90de64428993113a25c21acc9df111e26bc4b584d50c9200444dc4111838e04421a6cd47002a219c32d89f28603071c64e422397c200442428519206647744f2936502262c74394417fa6d24dbc2429023206609c41b9934301d64d7c1d4928a825b351c00a8a64820b00441a140178722127a00ac017002a0c04082834d26ea24d40bf4105802e04146a38be1159504160828301002e00541a6812d0a3228cc550822325a622cc081936f26d22e2c8118e1d036249b41b9935f07ea4a2a096c105002e28cc553812d15420d3e8fd92d2825b041451980170c860054020848715120d3c8ed89ed15ae240453788b3025a24f21a7c2cb141d0d3608289d88603041400b801513b214743218041131e00442034017802e04141804017a352005a0fbc2d30609005e08280150082351c0fb82d3060a2b2c00b937903c2043c4c54017802e23aa182c3632732405c7fa885901a600640da818926d611bc299841308b507de02081f713b207840878a9883ef01044ec8b7f06f224f451991db06b107b67fa8e7510b1064e08782e50aee465a082c515002a064c1698041020a07dc2ef85c9070e07b4375864710fa27da0f6c66b23ba27a2082c0150082041402085df26ea07b20fbc5df002a05fe020817e8327064c00a851503ed0bbe2b2877083ef177c9ba80410b9207841c381032046177c02081ed8b920e444a44193802a01042ef89b7020a145433686370b9219d41c386df23ba408c4f48103183105fe2e4880903c104162ef89b317b6172200bc5c312ca2fb45f14015802e00542e18a1117d2276200bc5150bbe00542e193750cae0c544d88bc10df5005600a80170b6a170449c8ad71249005e00a88ff0c92247431b865d0f4e1c2438e801711d64de440392e911ae24cc5f08193121d005e00a88ff123a351c49b88eb0bfa2f8400b890e802b00542da85c103da351c47c851502fe19241648305129220d449889531b1a2cd408292d10a32121c470887904961f5a0f6c0150b8210820bfc8fd15ae241a00ac51502fe177c1a6912703da07dc2e481e1070e0e441c4810305ba242c32486fb0cba19ac33687a50e260bbc00a89490d5a14944a5434d82fe23ec28a85df26f21bec18288d50cda247c5f0890c82ff14542ef85c9070e0e4447188ed0df619ac8ee88ee820b095c81c8f2917dd0056324865d0f621ccc3d387090db204147768fef06ce0054349834f069a1c1436a817f0d2e2e02556caad15ae29ba5f8c7af09ae455a2e4c6370b92182c30490aa860b14542ef830497df07d49004bed8bc2177c4b24be7821e07860f086090c2a3702327c56d0c9d2a262438a88918b006446246e5804e1b920f4c56903d12a1e2b58a868d7f122435f42f785ee436245ac0b3116909963398264927f157449f47738a2e2f9a019c3ef0065034e06987728f9f14643e7903297d7) (ReplayFast.packedGroup 6 0x112c87e80cb013e435a093d07b0c0d027e063847b0abe4b8c7d783f907e6351c02a844b21fa032c3148127027e00940ec81fb25e62c4c04f85f50c062c440e781b3098d073e97784c703033d1c3fe8d5b193d04fe1f98629089643f43b4914b09f619e49de8467027e131a093ce8503ae08943b490c31b1a19e40c08b50818f3ebc6a3805506ea112c87e855f1f4e031c5bc8de2818f351c2258faf21fa157c063864100aa0dd439140c79f5e0dd422586410abe351c87e84ed090e032c61b81271c8a11fc07080db01aa031c727864d049e073c0ec8315181e0a4469f8d3d053a06a414f8c1f1b3e29546b6429f89060a7c2228317010e0aac37f431798f627ec5ef42ab84b6349214fcd8f1d9a321a148cdb5184636c46ce8d711b6e1114148424f8abe3ebc22590fd09da121c0658c370a3216aa093c6331c6a03f43b440cb8896157c32d824f024e11fc06d8faf1a8e0154320844b21fa0dd42af865b024e1c8c1278fa709da40cc006862b0dc2216c2af865b0196049e34493bd08f1032e2258faf21fa157c12784ed2066049c1ba8d47001a18ac08191250cb61d8c27b8055085e0e1c29186411c9e1c8c25d829f055617fc2e89143067e00444b789ab11c225ec06589a08557157c2eb91670f3e0c5c52c8c0f10e634ea14fc103053e27645578aa71422135c2cc429f820607ac1fe829f05ca274c21287510eee27e42a089ee853f1c343a891d10849049e7d7855f049e13b4892865b089643f427b842f070e0ff4051829f0bfe450c00882ab0c7a29bc09389888557028c4e689c112c618dc093429f9f5e0dd42258d470abe0034722912527061d8c02a85d718f2459c37a87690f3e0f6418b85ed181e0a7a127c65b0ec6112c7d790fd09ee351c02a81eb06ea0e1c2af84550a4619041ee83f307f24b8c23b847b08ce0c0c58982ab049e435412891250e4608f43b48f2903920d1c25d925c868f2a4c98892bd02060d1c4bf93c1143e39ac9e0863b143e1334557846101f50d1e32c83468cb7112c7d7853b21f919666188659047208c46b74659984208bc60b464f81a246aa14fcd71184636c4642829f1b71184e7de87748bfb076412a907b27750c4680b862f00b902f6165817d062202f41fe8327047a3e52188c10f02fa0c443b38fe88bf70d042af82eb049a43d454387570dfa0ad40fb45c383ea3ea22dac63d1bb116ce0088605051512ce25984bb1c690a46066829113f515e612482888a674ab488445258032291a274c2a10955120e02c805f184911be6ba84451af509b615c826c82f70eac1cd817b0dc5116e2f5828a866f426c9468336843b190431685610caa1c0c10e802a82f705041c4817b043d114649588a283cb1c644198487003638d40f243898caa0e22214c40f2395109e83c8b12884319042308ac105a6157c87044118abe4502206c1d7031d0a5e24385190abe0a5c54484ad0e0504d62c2858700aa04d21cfc39f07621c0a203c95f0b722b9a1e6c63911210ee6087899681ff12144f680fe865b0cb443581f310f50e2616b92c883cf102c22881e686f3050c3bd436988220e641e64365828203aa14ccf93077212aa111c0110532088a1aec2d31fe90d662b5835c869f2abc1c88ac8868f30246388d1d1a820a7c6a241e583ca2a72196c1f510d90cae2fd85d6801728f42ed845700150c167ce8521003d0c066c28d12856315942fd922084e31034015423f9c6a00aa115c8af1fa50706096872a83332fcc2eb8253005504b6014911081a7103c3c7406781a604b40cc85f1060e11c456b812d0aca450403385c1014628344e7898923d240e20ccc0670b6a04b40cc89f708e22b744ed8f9d158d066603385b50b822a3a069c12d00ce17042b7846d0c2502c61a0824d10b20d8c54380990dfa1d5c8c280d280cf066409680670c8614840e08307242a19743d8873304560d141b3819904e208fc09680b103820c1c90a865d0f4e1c24504879b124508ae1268a870682209c7fa833b0d8e0cb20e0c12d033209c411f80b100ce14844ff8a1b069e2812058cfe30cba1ec439980b1049a2a1c4f789bf06d20dac37e82b70132106a058cfe30cba1e9c38e89bf13d226dc05889b080cf08fc1388199025a07041268307150e485432e87a70f621ccc158822b00ce42843b781eb05db0d8c0f680990df90ac61839215049a18e44f789e9137e278c4fb866b09060da42ad87a0838309c40e0822b0c92019c32e81290ede1ec41a38f60838308fc4df89e9136e07044d8423f825a066411f8299881e146c24690a5202606dc2ff84e90b3d08fe09681990022088a115c94f045507de1268ab2833304b40cc82990a4207dc4b789ff12e507de32e87a70f02178411f81f7090e16ca14cc12d08da0664138865d0f4e0a644d0899913b625ba14cc657243218e42f08bd91226144c81841998c9206647f1423f8cba4de43d38a19047d0a566c6832b10f909c6238812c847f4de48e4866b13d108ae4aa8b61142d088e28d840f0d92188c31084f919be45040db81f98bea167a0fbc521090e103c35a8bd7070e0094583857883334de44b9417f881e0174390862d084d04b62b7812d02fe06642da85c1155907461268368833300540f590a1142105fe4ec812d802a07ac2ef812d224e17040bf819903a22b5c3e641d1833200542ef81eb161a))) (q (q (ReplayFast.packedGroup 6 0x114c72283bf1c3a11fc2a3856514ba453429885170c660cd426041199af200ec6548599173610b470e903302320fcc1fb8d731afa3ebc60a8499019a35b413e8d5514ea15d44a14119885a3874229847f0d5e0044794406f9aee148c6bc803b19523054018803d0b32112c037811908fe0f7403886a10d4e1cf436087490ebe2d54669815f118635d42378d7d088e0f240ce81b90b1e1adc6b885d10539057e225859908fe0f746bc803b195235cc7d78499260a35d470e90331a3635f401e85991e8e0a342fa8d7f089217a42c687df09c1046601d8ca90b3210b463d81910cb6346a037c4710a7e35e401d8ca9182a00c401e811900de1a9c3af815f20c235ca0afc03b1c1a40cc23b84ed0abe0ed208ccc150076057c70690330231057e29f8d79007632a4018803d1ae60fb424c9336823311dc27683b50b063042057c375185a387203ec59923e9016e1ba804907f230ca01dc07d0076046440a805b19a603bc03e8d731af231cc60a83ed015d046602d8cd300fa35cc6bc803b0a7e00f4353875f102a31cc60a83ed09c601f402d8cd3007620540778d1301c711c400a405b80fa35cc01e805b01e233e40718693182a00d47c883bc81c701f46b98d7907d635f202dc07d1ae635e42cc805b07ba0fb42b8405b9a36016c67c8d79007614fc01e85991ee21b2c71f87610d4e137c24b80af1e123052057c03d0d91016e02d81191af6069c68d8fc700fa159c8ee811b02be305418f84e501c635d42cc844d0f76047c146803b0a7e00f4025805118f635540438b6901921a8405786f30892415431d8d7e8233346c2a7803a81c700ec071807d1029038e07184710075038e2cc845f18f60f0401d81a319a6038c08c846e834735e403e8d7307be00ec01e8c73182a2da4350873d260a35ec08cc54f1a35038e6bc807d1ae60f7c01d853f007a3e6c3a18e3f0ebe3dc42718cf9002a03c4689407d8076038c28b807d1aea04647068d7680fb038c252807d162104662cc81190b32038c21c8c7b033f35e401e81c481c7038c6ba8d790f6e30541f387b7182a4e0c63d8053007a2da435086a70d821d7c0cf8497023e03bc078865919a5067e6bc803b0a7e00f426f4119982a18a478340e3807611c403e8b11094638643288053007621bc34482f7228501f603e938318f501f60778cd301e233e401e807d07ba0fd434e8c1480fb03bc66980f119f2067c0718d79007a04ac71f86a71a36390c60a85ab16d100ee03e8599007610b422f403b80761a4c60a403b98f600ec0788cf90daa0f7401e8b690d421b0407783a2807701a401d81191a26304208cc1a31ae61b5401d8d131afa0f7463d8d550aea11b400a93ac80fb01f41ca8c7a80fb35f42cc803b023201f40d186d5182a35cc6bb836f07ba00f4064841d226215d46aa80511c4e346a1cac04b00763c2c08ccd77034635cc36a83dd1afa0464025804500a231ec60a8d55182215d41ca411999a635dc34b803d0daa0f741fb8d7525fe1d0c71f8f7119f200ec31481188d2f334c0d18d730daa0f7401d803d182a00d41de86a10d823dc436643bd982a00f403a8b690dbd068e36a83dd007600f402983f907e630546ba83bd034635da1decc151aea35e434b8d7d06ea112c1de809f1c92111a0d1d383034631ea36fcc7b181e3a7460846d59af200ec3d592188ae315c460a46cda10633e2364cb6913e231ea34bc03d086a10ac63d81c51aed196e7eb8cf887473dc4669403b8b320e8c01d8f8d1b022fac68d403b8cb61a5c6bb83dd1ae60dbc24b803d1f76381c63d803b083a0e4c39b873b0e7a1aac97f8b691aea0fdc60a469787461664225847f0cb6477470e83fb0d273c5468d465b8746166425188c30cb60f746be86931c1a112c223853b186e06cc70d44479aea16640628303051a35fc2c78447238d1a4e32d83f9182a0e8c2cc88c31aea35e40298d77007a0714343cf0318f519963ae84e08cb70e8c2cc88c31aea35e4029803d24663e9c3be8d771e0631ec0e2808118290e8e1d18d750d1a10ac9af8e1887470e8c68d46599ee233e21d1cd79007a1a3421a83a3085631ec6bb8e43038a3052314c15f1a35185e1f28d7c838b0f9c0d1c371087e44ac5b4403d8b32051c68d803d182a290c0d681c5007a30545218d79029e32a40a380ef034500f668d86290a9e35ec6bc81471c1e35cc30b83f71afa35d4982873f0e723c547bc8ca9007a3552314cd1b0c523c54654463b855e35aa314cd791a36052c7158cd28c2f051c2cc80848bdf064467c45ad87de35f22d5c3f11af9166606f8d1a8a832d3c34144bb80824de2133c1eb1a8d04063e185ef0f763d1c08041498292099a241c7330dbe0dac591819a88f3098c1b544558c7616b2217c247050d0b8e17191a30e1e15fc3ac861686cb12141b290dc884b43b403382748797426c09943b98c5a18bc0804347877225b219fd351067e4d3c8f7896c867f255c9a789a486471a1c3324317853e416a155c55f049a162c1e5805716990a7e3aa870926ae064e2898192852318c43148ba0849f273c7708a2c844b152c95741cf83fa07ec015413f984635c41188db6825f08ac19140cba10a26640488a98818f1bf419f409f8abe3ebc04f84770d1211f427693bd025e1df204fc09f08963ebc87e8faf1a8e0154320837516e9027e7d780c707e6) (ReplayFast.packedGroup 6 0x4ef407e84771536190410885fd049641ec72a88d304ee0c8423e87b70a9639641788377018a131c0c690d31c920602080c12725e503f693090c281cb195495440bb8a3602ec33d840f01ca13f4128859e81db1c8c92840e78692256457989a6817702ec072406f865a01ba072c40f0dce17640c181f88193144c5b040bb881e146c05d8683065e429205fc8bd171d02ee311851b09f2257423184750d8a1efc30340ad8a2e13e42c2842b207502a62af805d03f607f49cd84150055029610680088143027c24a8b1480fb191c3c5859a80df221444781ef10e900b603789451a8e010c892864107ba0b9c1c48009015201f402083c515ce164c05280bb11ee02b463f8bdf190e3c940508ead00561a84016805100ea4094000810b128d02ee03e806f001244944a2804115ce16440218c0f0462180c61540ad80de010c03e804100120b9c2b783dd015a306c79286ef0f22172a056c07d008215bc1ee93ac814319540ed8a5f1c6901f6054806f00120b9c02183dd185202840528c8b00fa364a054c04300de351c1c486550c8201343b582791c2e07fc3818e35061612d47b483fa814b01bc4a28d4703b205ec7d740a18142050c09e806f0086303c1c486bb028a2e1c69f40a180de195435d830a80fb3dfc5b3406f8c8201bc2ae8d4703ae26ec93286e321b101be6a38d8303ae05ec2c28d471b0642440eb8e83212e18bc95c821d203205040268051017e02d4538847718f20cdc0e5818703c5016608784548087351c01980470ed60fe42c2403f95ce4a1c01d403d804a14b2019c3f9006500ee9ae8db6806700cc09b858507ee03b201bd2871a6500ce0238ed48063055c8334013836e0ee401540098012016400983f31ae5004e00483dd007632a401f8c150062004c35183bc802700ec6548d79093200f401f8c15006e35dc1b7800900620f746be80331aaa166439c8393083210748d58c7a801300fc60a80091ae616b40048d73007e016468d80371aee00ec654803d0b3235e48118499114e05b425e80130832107463d8f8d08320c8c53b864f0175004e01e803b0012408c6548d731af21264453803f02da04dc3e480371aee004c6bd844106de305401883930e6e1cd420185dd09ca062467c4013801235cc01f8c1500b200ec654803d097212c40b68d79095612641f688a6801300fc60a80590b3235f470c800919a64e0463d8043007632a4072803f182a00dc01e859916d21a84360812b2616069c6b88d7b06663f6a004c0591c3211346be803b195200fc60a80311a3600dc6bb808d007a16640d684b900863d1c6bd87ab051a11040378d710352004c0048d6d181e03342f34013a4aa157400980719522019c545406f8b323d5c2b29254807f1edc02c83f71a3600dc01d8ca9007e334c0ac8e2b22023f2463d915b0bdd00fe01d8ca91af235cc24c80371aee0dbc01f805907ee346c6be83eb1cf231ec20e83930e6e1b045aa8ec11af5016602c8d751a3600dc6bb803b195200f4037853f0a9e154c6bc8d7b00e201f40ac8c15038a0f9c63d92ff27061d0c6b9875f20bd01f601b8d77007632a494e901f1f9233e4273817680e3346c2cc8059035a070c09e805880df346c02c80371aee35d41b8803b195200f42cc8e2b182a00c46bc81c507ce31ec97f80a927061d0c39c8d730ebe4bdc24c841909c246ac05d405980b200dc6bb8d7500de4bfc30b8d7880df00dc6bb8371087e1cfc3a5840480b300ec6548cd3006e35dc6ba843f007a106402c8d73083a31ec6508c15219600fc7cd87430e8e38fc35580a506a5016620c8d751a3616649c18c7b00b230541fc84c700b7153c6c04059806e067c6bb404387e235e201bc03718f601640218599085a027202cc0591af600dc63d8d7907fa305403780cd1ada10b408c827d1aea0f9c01d8ca9007a4e0c00a8d7309321994982405980b200dc2168c7a80b300dc63d8599014200ec654807d1ae600fc02d8cf901ce022401b8c7b1af200f42cc8257015a010c0268c151aaa01641f68d1b04120a341248d6b03a6090437b86a50d1e01c41b681191ae902b601b868680fb00dc03e8c7a80ff006416d90170135016e01b8c7b07fa16645cd842d00b635ec6508f29182a01bc0668d6d1a3609fc2a68fd680b713dc97a40379a360ff401b80c91af606c42cc803b00b633e427b8dff03124bf407e816d0201016e01d8191195100de01d8ca90b322e6c01b837b07ee38440af85ef0aca06ac3a9805b06560944958405f86f6114c722805b0f8e23cc0c4405b877e009400c80fd0f0500de01d803700b635ca01bcd751af2017c03f8cd307be00dc6be407f9af200ec654803d0b32056403f80491ae6408c9e1405f9aea35e401d8ca9007a0f7402d8d731afa126401b8cd302b2017c6bd93050e861d7c0c884e119f2010494e405f8a9e38aa01bcd7506da00ec654849900be00dc043803d0b322e645ce80e5033a35ec0d881a3220e34b4056858f06a6221c7c787bf0d861b2c1668d6b0e721d840e983970d6613820d1c499006e1cfc3a187390ebe0e4c26f850d084639a20cecb551c824c120afcb9b0b32057c215837b08a639141df848d033a068c47940c9982a032403741a3807632a46bc8d7309324524238864b21b222a44fa900f00ce29dc1f68c1502b2346a0cec03b195213dc2f7415f86f6)) (q (ReplayFast.packedGroup 6 0x304003804f0022095c1e081e3029600bc0ed8c0683c70044190414b878248cc7d383611a66052c0edd0df02aa036c52b414b8782190c603814b094a34d4531841d1516019c536414b8c0a34ac69f829307d208e499040c1809e0c548118007090a013c079902102960304452800720464cc4819818903c5030606081c502764a740d6831b03c507162638a350985052e81990211c96001c6c040f38b2a4e0c81140378636071c69f40099e020a2a003c0110642089c0ed804f063600241d48399074e3e7400381c7006e1bf40fb80b5038900de5628700800f089c11482470012076c027831b07520e640e38d3b000e129464e8037038e004437e831b156e332c0a588d0800f076c027831b0452002400883a9203e045c0798007006f0d6c01b42478452002400881db009e0c6c1d483990a3240cc3e781c7022e0e4c29d80f30626410c01b4229809e019a113c1db009e19343e0400983b60024811817b0f4500267dd867903b6013c837804f03b626f47ce9023044e225c4318df7102a477410b8e0b112e00240708f06844f00447dd8f9d204619e402781db137a0a0c1458df71942117c29780b31ee6089c837831a83b712140ed91dd204621147ce804f03ca2b5c0bd912506be2edc1e7830d0452362c30e8315040a392400a8b17007d08a60ed90231f3a47740f2801106be2edc9188fbb0452174470382868453076c4258fba83cb00a40f241dba24a3e741cc81db0a3207942528485108a013c015813700ca0e6424288451f3a076c28c81e5005604dc252851d05e643f4114824d048e175443b8e1a848f38b460183b8845300442ed8b1b08a21d0471641e58ada08a20edc399090a21147ce804f0022190c80f912506be2404125841f01722a742fa86c703ca076c14381f7062a32849c284b7111908a612580b8844b0e5c01541c1a39a08120a0c053022b0e8c08b404f81060b5416b804f022a0504015837b26de045a0a0c08305aa0b5c0278115090a00ac0a0837326da045a0a0c1c1010618bc08a82d505ae00ac91886430caa013c169832326d20e141ea8141002208920e0c08305ae013c08a8116828300ac2578216822b013c32180510096045429085b2822b013c02986550712013c028801500a6012c08a8b39008a0c740e38d111a6a31bc60386bd1a7d013e819804f01060504317848505fe387481183a926be2a6a027c141009e0154811404f8282070402790228173175c05c85da838300442bc828b0caa121486984c502860cc20a0c08305aa0b5c00881c1028218bc39485d50c0624b20e0c08305aa0b5c0a08b910409050604182d509d1020e0418fa30ad6157c2b6887d0caa00448119033038205040a1915b202e44fc015804f051609cc752824725510706041848520463e8c32a864306160eec1d486d6810719547d1856d0ad6020c2af887d0022121432181c104e61e7c36b8053008a012c9b28b3923e2218c33c85d31cc2002600a81c7063a002469a8d11180e34e46378229083a24ea041cfa30abe05040138025090a195404183bb0a5214ac33181808107195414c808307134e9c7dd4083803200940138299176e020c40a81c71b0a190c0c0831d071234d45318d3f178e344214cc027003212141d182988303050416b80250caa060484a43a3877a0e8c0a08655004a124429582d7078a198c0c043c58caa050416b8fb9204d0ef61d1802707b228ec99881410caa190c988852108020e24325831c8713124416b85a907110e8e01380250f3e0eec72c852507460064012839e8777050432a83f326210e8e01380190a8a1b921cfc641073e0f5a1b6c36d13dd09f60e38275193900f632a864107a609f401e82f10dc50e5e0ed81d9153e395a1c9ce7726ca4604254437787260dda1cac3bb009e0a2a1c9c21702360f6c945848514950dde1bb811a870714440f982e38bbe0e44171437f891a151c94a436986d24cc21bec673224d0dde242872486e319d4590871127110db67708a4086d30094257852486b340541ad809e86a7183c1a4c0410cb90cde72e833584ce46c2197c55b0f3607cc2dc90bc865b1e040f989ea844f29641138878863f42ec18f4323822a044c5448703157100f600c803c863f17842e1430d89120da2185c56506b1005e2888016860f0f14096405b81be016a17bc0f31a250bc62b4882c859f141495b42cd804a2312160c6390b410a76247837c84ff0f74269427d90e2488a13bc4830eb50946287826104c6480a123d3a1203d02a616980a90b4509160f5848284832a4454289db14f108766c2818880bb157c02e87690bf64e6a106cae117ca2af2104c35506b902866c682490be2107c9af8565060e436407e903b0dc619e4050830c83ef0d040fb41f9862a02920e9c55f24ea0e0c20b80c3016e030421341c586820b0412388a283870d04160842e836f02a415541a781b602120d1c521059d067e384879a830f2f3c1f18bca83030c74513417b874e3eba0bcc51f200505de243837682bf05e417241459502161a095c0111145049e7de8e1906fe162208cc5610b1102b623880ac82031454062c5e30d2902b6056855f262a031423e810122d2105a080c55f0c821abc8a68183065e2c4a062c0ad0abe01748e540ad8abe16142af858708ee1a242af80c50a62091424680ac818b1a2408085f30abe) (ReplayFast.packedGroup 6 0x1e9c03e80410cc2013c42784cd09a2217c23b883680fb1f9c02587a7048e083c43288190c9219742e38ad7106d012e03e81f70112012c1698083109d012e02581eb00fa022412380b100290226044804b03d61c741238d4700ce0b42044c1f700fa1c74415804f0ffd012e0258247011207dc03e8709011a026c04587f9041a0c42045c70903ee023404d808b00fa091c8d88067100a157c0db92bb17b9026e3ff91b11021022e045808d00fa1c2412385fb061902360258709048e0d248e0880a8117012c123808981161c74384882f011202346298ded0ff1022e045834880fb1be403e80e901360e141cb83b904d2351a074c1eb00fa351c1cb409b80961c2412387e923620b7c1a987ea811b1fec8d8880c81171c7438480890116183c19382df0ff501f6025871d0db2091c044808b01d2023407082ed01360a641a4860d0c8a183c03e8297064e208204dc6d9009603a4123808d01c20bb46a381eb0e121be440181e910ca191c8d883490262026a0f4c6d9009603a44018247011a038417681250f6a07a486c40e986420d0c07481f1052a21920f8c0ad048e191c32e85bb08ee2a2a074c24700ce0b4c8cd887d10c902367f787f48097202c38e86f9010e022c6f6804b011a1fb458482d10616351a046c1f1009603a438e808d03d6081c13d82d0840f03a402581f1011a1c746f68206811b106438e8ded048e125c3b287090f02022404682e505be46c408186190c36183c406828700820b442be8e05070e19cc35a84eb104107c6025871d1bda03a4384881b03e21fb411391b1009e2032113c71d1bda012c0f58d4705a2081e0f987da83e31c7437c808701162c241c2826705a1012e07487650e121be4044808d010e022c0f8804b040e089c0f582e505be040c30d86ad05ba0e14135827310750b76044808d0fde0cd43f9422780960e4a103c04b03e2091c074801503d31c2437c81eb040e46c48f2809b901e0e143f5404b83e203a4025809b075a080204dc0e90e1220bc02581eb05ca040c16f861b03e21be4043808b0d5a01f43f992810fc501f63b28089011a4002025c0e90a4207c4384807d075e162c8ba804b081e1d9437c8089011a021c045809a8097148438483af22ea1d9437c8089011a021c045843b00961ab404dc09b161240043f9409b81120234800885080fb03a435f80e903e20c4c04d852100fa094c3e8409b80fa094c01582c901120234078809b1d1633d432185d31a8e497c32a82dc8137094c01580f10f3e091c32b8089010e13cc63485d323ca0c6a03ec2c90c3207a4113809b167603c40158d4700fa0b72113c089011a022c67e85db01e21b4204dc40b0862162c16e807d005603c404d8ed7016a089a16ec323048d07a616486190a42091c6f381e905ba10c426c807d0647019c40942dd811a022c6ab82dd195507a6043808b18ee0b74000407d848e0104012810d0ada07a40cc820b10ca179403e4313848e03a43d6878d0e120b840818de7062618b424582a10332094c08685e504160c8c02081e910ca191c57488608647091c0338860862703a438482e102063e4a176cfef10ad07c641780e90f621ccc384824d03e22a1c176834102fe083412681eb05be0b1c80b8ab1043907c638480e9048e07c4106c2ab03d60b9416f8103058e068c0db85a281d31c7436c824706260e240fb88390646207c0bf80e9108e157c2fd874d0ffe02b402088311fde0832074c24703ee0c4c033804107121ec439988410ffe1d9438482470112023407481eb05be449c30d82738ce613aa074c247105e09cc074806683ef07dc4054389872e351c0f583b9071209a604680890eca3fa40f5871d0df220bc043808b04d20ae43ec87dd0fc637b405d830a87731be4417808701161fc413482b90fc10e5e37c882f010e21841cb87f1219e1f821cbc8610df220bc043808b07122c2486787d8871307dc3f4431386260e221c9c015048d0e2640581f708321c7438486f9108e351c0f583850fe21ffc8d88ded102202a440f4385810e022c9df43138e9e0c4c42743358a0e13aa198c24722be04c441b84d1109d0c8e6f687fe8627023404385df205d07de36c808903ed0c46123830d80ce204c8d8880485a320146f6882284e71d9438e8089011a09cc1868ded05a10c363b2871d103e37b4139430b8fda1d9438486f901120234043808b03d609ac16f86730bc6186c40d84eb24ea103c41042d19fd22082139c089011a09ca14cc71d0112022c14c87f905a21fea14cc71d1bda1c2419a880c850f206c0d1881e84e71ffc7f48800848f21a4342879910d108a6216903c844f02240458b3b0bd633b20dec1bd166107de0438b8883e3195c01741e5849a1c8418889690bb1076e4f7937511b5052e2b7820081e712ec03340e180ce01042f0937901e607c407085c9070e01040f580e1002a1a3447892130cd619b447780bb11c903ce033804126f2178458580e18a1e27ba06dcdf5026503060e78b1d005500be02780c1005e3a6c06d800701c2110a06dc007005e2054452402f809e0c54017407183ca0812017c0c1000e013c0178071000e478469a8815089611fc06d8c0707de34fa070c37323bd00be07980c1000e013c0088257005e34dc4248f8d01c2494406d8d2b051634cc603829300a221bc69a83ff1a7d00be69c80f318de)))) (q (q (q (ReplayFast.packedGroup 6 0x4d415382a5255104d60118e630c8208040738b6a82030cfc59b40d380a63d9a062c709058e482a051d125018a2a2c5488067018a2a44069898901462a2c04787a7139e0a7c0278a7881a7023c3d487a700822a2c31b85e10dd2028c080935703c227044e189c50176034a062c0c5026a273c0568a91011e1e9c384893124fe28b42af91e5048104d64e780ad1522031404787a70e12157c09a898313b626046a381eb23ca093a09aca91018a023c3d387090abe19048ec858703d60b7c1638134818b2a4450680c51a8e07ac52789cf05920cdc8d8872f0e0e1c444c487130f6201742f6871b1261031654880c5141a273c2af858703d602b48508dfb102e24a2062c55f015a17dc50689cf0f9a18dc0518337018a29ba02ed1d9055601747d741ed85b21a2a0f4c1eb06d9035e26880d683c319ac98640c989a203220b8c98d02e101ee03d8318834b47141ca41a38b7a171c4c2419f88e6027a0ced19f099106460478a6a83130d043e582f30f76072429983570671025e161809682cf3b840d241598abe4e6c1268f9504f240ea0a1cfb5246903e62c380ad1c3e2c62040c0bb0101016604787a70c6e1e4c335805881af135c55e40b983fa351a047c08f015a0d2432380b9011e0104330847726be035c26e813d01ea03e4238837e81f31c7c9af936d08e2387207ac48f06f64db206bc643090a14748108b3905de03fc10b40b995c611dc1a486470082198454789dd09a24de4563804f1351023e02086610692182431b80d7009e023c0988d4703d603d426b89ef13422a9c8e880b9018903d604780d70692191c020866101ea2b7426d80f881eb035c0478d4703d604c402783490c1218dc01e80f514de273c8f480b9018a262207cc8cf113e2a3a047c0d7009e010433083490c8e03cc26b80f9011e26a40708ae281f32a2c070898881e72b6c074c0e11341023e24283d30a56023c0a1846681af010433083490c8e191432b92190456214c09e803d07a614ac17891630d72188c24685a71db221dc293807924da0fec23688be81ab190c71a9243040612aa05cce5d0f520d4c16f404b80963c32057d11902ce2342053c05f181d023e10d85f8802f0e440f985df0706186430d857f22da005a042d0c707a610243ca40818402005202cc0311cde2b52026c031224a2b52018c9e90062266c02680f315a10136018899b00b229f47d7817b070e0e9455a929f009900c6018804100b229f40338ad11a8e3ebc2af8307074a253405c85bd265a431c569403180622b440428ab513b60202042c059000e29f2018c2a90062428455a804f1435016602c894d224a2b542e386610f4e1ec43848733011e2b440428a1b13d207cc77086e9147e266c169824d202e2984466821d03d902160478ad1129a449456a85c700b2198404287a6811f25348928ad50b8e016433087a70e12023c6a381eb236227a2047cd47224a2b5402c81eb014e23044f4808f15a6191c0838f20814f25348928ad50b8e016433089e903d6023c56986470f5e1de45308f21014e040c15c899b015a2b3c9918a83156a068c55040a7929a449456a85c700b219843d686f10476082c50d87a70e123b8451f82d30c8e1a62047ca1b0aba25348928ad50b8e016433087a70e12351c0f589e91dc228fc04791e51569023e4a6912515aa171c02c80c913d101664a6912515aa13442e384d7156a2b3c810881513d2040c1c3805900ce32ec027899a810b067c4f44081815a2b3a02cc0ad15a1013624b8a2300b100c68928497156a27a40878a2315aa019c285804104be078432e866f053e1e9a006c00d089201346e780311aa50136006844919d5003622082570c06003466b8ce50ba2335412d825918c60134668400d8c06110400682571b8e17446ac8d5f009b0134114400d8c06110421e800d1b5602046cc82af010a037c6a740859e8e353a040cbd304b609646478d6501aa353c0ad81ad1ede3dd2006c00d1a5e00c606f8f12801b111422080a7001a0dec2e885cd006210b402b808518ea037c0d681cb06562c9c1df40318b9a095c2e88e1d01020964018808518ea037c7a8408582b631d2018c257045246cc00c8b8f00623452040cbab190208a400c8d29006302148708f54801b111422080a706f6174421e808f04ba173406b8e1d00620fcc02a84ed1c8a00340574031811e097412d91dd01020c94077803081032eac0c88cff0102056c69440d7811e097412d805722b61f1467f81910649029e6f08da7014e323412d85d11b2d029e12b8229009a17446b182591b2d021617a80f91ea9020694e82f521c1017e02f80d71a7d017e0428081276e01146de8cb5014e374402f8dc31b9a067466d81591a7d017e0538dd10102011400c93b7010a39e46de8cb51b9a322c5df8d3f02b2336c5aa86c30e96064468281ab0312017c2728dc9083a0dbc2208402814f020402280191cf232d46458d3f032206c468281890f8e13bc7e48c3a81371944889409184ea0104212408d8012133a045c44f119102261c382ce810f0c7408d827c8107275c048896c80fb046c2c18051022e190c92f83a70ca21b9418c404b810e020c123804b0f4e01f41a4864710ca183c02086610662351c41e81eb070a029c40540878106091c02587a7105e01f41a4860b0082021c43082bf0fcd020e3fb82470096) (ReplayFast.packedGroup 6 0x42e40f58103069a02c403b8ac503423ffa006c2e700ce00242c68637134e003401880230f4e1ec438481e10e6627cc23c91b080471924007c8350cb900361738067001202ec522853712b1002600482e700ce2b8a004c2e7102d001602580050cfe003400786410402011c7ef862300460024769861f09860014006867f001e190410080471fbe076459681630046002476980cf1e7a018430f862506660c3c01c400f806a22f45ea8035001e003400280230c7e190c0248bb1171e08d44a388f7021623440b28b7a809322f401ac643006a046c011867f00920a2c00786410c7e0402024c0351eb2001201ac035001e003400280230cfa190430f867f0cee18fc311815d02c62cdc59e8541046a255c2ba9391168900d600280230cfe0124503803480934e340024035800a39e4002800d006a058c0ae800f0092014c05f800f0c8218fc19f405380462cdc59e82610001012605180050c82187c31f86430c4626944cb8347071e2d140248f67098900d6007800d000a008c320867f0c7e190c1e39101051609d401a8100801f0034002800f02ca18fc18e400f8d62003a01cc005001a057431f8064801f0034002867d0cfe19dc00780a30072058c5a584d10a82190432185c10b7617c455f4039834e0012007c00f001a19f433f8677006a2d2c02980390a8206ec002863f008222e403d82b08073014c00680351696188c01c852b1171014e0068035000a18fc0ae80390082019201cc00d006a19f433f86770a81003e002861f0c463a4c0074035800a190c0b1811a801f003c32180a301ae0034002861f0c4622ac01a815d098500d6320863f0c862f540488b4a801f19f433b8556801b003400780050c3e188c1e881551e95003e002861f0c86188c1e8811d01de3d2a006cbbf014600345dd83e517790036051800d17720fac5de400d800a190432188e8800b001401c800d004619dc303844f08ee11ec0694005800a00d4312863f01ca024a002c039001a008c33b860708f6001429d8302800b008c01c84770cee181c31280050cfe0ce401a800d08ba003a002c00d00a6001430f86230b49014e0298039001a008c33b860708f60abc04540538c42176a025c0230cee181a01ac03908ee11ec006844f000a008c30f86770c4613140dd92bf1661003e320863f01cd00160118005001a116401c861f0c4a19dc31f86430c0e2c1423b847b00a6034c5818af115fa003c57b830f030e0ba417c400f8072008c33b8607001e4c3c15983cb08cd003e1f98038800b003422c8039004619dc029847b08ee0fcc303806901a600145e18baf16ba0334025814d10aa2e7c159846516ed001601186770c0e01cc5d98005046e08c45c19137172d0016029803900d2008c0398b57029a003422c847b08ee19dc30380d3175a00d41ee80750d421b0475680ab172e3f2c00780048157008c33b8607001a0acc2328b6e80e700d40068459007211ec23b80230cee181c06983dd019a012c055807281a70ad40de404b8472012a055c6a90e0a1a8436080cd00a601a405580d30526036c0a68b5a81a7034c15e40db804619dc01c8607056611ec029800d05260a3c5ad8ba90a06022c1738eb116c9034e01186770072181c159847b001a116412b90e9001a189433f8c8301b502ae00680ab1d822db2055c6250c3e0c3c0558147029a3dec5ac40ab819a189430f830f001a02ac42a8ec116a502ae31f8093862a2ed2034c0230cee181c01c847b001a2ec45af8bd5019a08e41998bc516f611944fe82b3028e21545d140538972003201cc0390156024c2388068807300e40518053012502ae30f80390c460034051809307ce02ac262805387e2014a055c8bd0c8618fc45484b91692055c5dd40938072024c5788207117a2bbc0ab8afa8127028c091809315fe080c58240938072190430f86430c4622f426280d315dd00e6581800d00461904321803901262ec45e483b527920dcc25c8419164a28ec8e28b5f1696054c0a48b8e81272bac05140698146190432183b500d100e65e680a307d22f52006c61f0c4612fc00680ab007211c405186410c860ed40494039815600340518039012707dc0f8403982b6003405580230c8219fc32183b5086a0dcc20c8a3b238a06940a98093026a2c9401c828d13962dea0adc00d014602ac0118bb107e22eca0a9c23904662e4a025c22d04662e9489b8b92801b187c31184bf0c3e188c26180230cee181c23b847b02a63d5c00692fb16f900360a9847b08ee003497d8b72801b02ac0a9847b08ee008c09183dd035206b401a815b17622f54066823905264c84006804a82b711dc0a98123039622f40ad41cb8c7e190c09741ad87e64bec5bb415396e202ac1068bbd02a6028c1f383f100a62eea0a9c1ad01be11dc0e5815307a1083630f8926829309840a440ab8c3e188c05584c2840f008c57c867f0c7e190c45e8aef01de48e48338aed05162bd4130888304fe11dc051415b82b605840ab8b5282b72ccc0ad8b2e84070fac1f78b02826b028c32180d715b1014e33e867f0cee028c0fb813500a622f42a04187804608c41178af8826b190432183f31ecd01a60348135030d07de1f883ed179507c65758bc8826b04d441f8b00826b0f841f48afe81cf4a1c0338ac4804704d4011863f062a190410080e7170904d630f86250c7e)) (q (ReplayFast.packedGroup 6 0x3742ef857b0b0218641c882df01c626cc8e4896681c7177c31b80e281bb019c020801503d60a8c04787a70e121e04031856f01ba15ec825861905be25944ea91c90ca6494c3ce89b281bb17844ba8bec80c7037407080630a1e19cc0ed406380c6037403380e101e6023c3d7877902122222079c56f01ba03ca084c4db0a910376033806301ba408459c811510290376084804d0cd6019c04787a70eaa018c2b7863701ba14243c98a951162127443f40dd8212013428484190cd6019c04787a700c647242848067011e1ec439987a70e121b6431a812914b6259c17281f301ba0d9a094c66b0eaa1b3c14f84d51125042603382d300c6029c8a6855902e604a405d8067011e1e9c36c8781008215bc00a81eb0af619cc54a887f02120652094d01b090e15bc00a91cf02ea33a2071c3870d3e36a402640dd842a0daa031c14b002a11c406e814b002a019c2b7806281bb019c169814b002a034643e8304819b26cc3c940858326144c5f3406380c6050a040c5df168d019632b855f028a02b4097808510a5012618080148027004c2a780130092041403a40498122004c38f81bf0caa2ca409e9319202e0804071401380920534048813d0caa0104009806502720bcc0a98dcc80cb004c024814d012204f402087cb1d464b0c29580a301ae3732009c049029a024409e865502c21f2c0328ea30026363412a82910199004e32a82f30f960414570808f0f5e1de43d38709002623cc29181b10ce217ac0a9828b0a8607a2009c7cb1d46004c00c8fc5009a010406f81c90362131c1e980a301ae330c687817d0251004e32a82fd0e06004c8d3821900550196048814d00ca02040ad406581220b4c06f8188809302440ab82f30092019406880dd0835012602487cb043e1f2c751809105e6055c008814d15c2023c3d787790f4e1c2409e872721ba148c0d886710bd60a2c0f5836d02aa49aa024c7cb02ae024400d802500520b5409981dd03ae029c90f80491d4504ce04882d50f960bcc0ab8011027a057490f909b110218743d984c70266107a0aec1af0cce116a0abc14d0122055c2918fcd02b7013453f8063811e1e9c3aa80e101e625bc4cc810f00c5055e0a68091011e1ebc3bc815701e603845708657133e150a0abcae1011e1ec439987af0ef21e9c384885d02ae05544a18ef314b5055e4f78abd0aa2422a0aac4cd0a850536048813d0caa013c9b48485036248ec0a6879d060a00520a9c0d7014614ac1e984f4829b146407f4147828e1e5c9014149a29200ba0a3c67304ca066c36d86dd1cba1cc4172825106d5050e05d804c826b07ac13b41238762162a08fc08f00a904760fa831e800b001425940ff800a03fa085c00505dd040600286ae81ef001414e40ed800a2642073c0050b9d036e002872a81a700141a840cf800a1b1a001c005000503360029344817f001459540ab800a4992053c00521c1024e0028e7e80eb00142a64073800a18ca009c005004a49945e880131c59019600883550fc901860028137097a08fa02fc51b00990156048805500be0174111806080bf205c048805500be028c05680d7242a351c0f58faf070e10a432f804d0f4e1d543ea88c680ab02442af865700be028c05680d71a8e01cc02a83b709da40547ca935f263e385c0f5826f062a0192039cfaf0121017e40b80910cae017c6a3855f1f5e17dc0a28eff0422472c04f80ad062a4944016814280bf024432b83150abe3ebc6a3881700ba17dc0f5822115360d6c04f8f9504de017c032c06500ea029a02fc0a300be01ca048c06700f5022e34487b880f7003451040778186079a02fc0a309ae01dc32b831500bd01de32b80a30b8e01042dd881712a202b42ce4075814601d42dd85bf12bd01d66a381eb01462b9c02085c7120e37ec47a40739456240c1f283f11849019645b895e80c33ebc6a384331c1a405482085ff2285015e2af81451a8e10a470b91cb1a12047c0028d4708263ebc2af8145076e103404f805701da3ed202bc55f277a3ebc23d8fb707f20192016c0570abe00b42ea809f00c23ebc6a3855f005a175c0ec86e307360ab4034c55f028a124c33d86791f5e2c540ce81850dfa320c1ec9042805b01a4030867b0cf2157c0a28faf1a8e12340168b0f12d23c1472b819c80d33ebc030839b00ae19ec33c855f028a351c04f86010bea3e540ec84930dc61db412a84ff0b2e234c07b803300cb303c0ef816d10f1018602b806123b2472c04f80050cf2015c0bb806509f601848b392f30052157c0a281b5056a1c8c1b04065800a01846a391d92396015c0bb8e350cf619e427b8e57033d0186030855f028a17fc40e406180ae05dc2af867900c213e47d784fb028a00940ce83d9013e22b41ac40619a8e342402b81771f5e39640308065004a234c33c800500c2157c04f8473163e0d6a032c679057613fa02bc55f028a351c44c840f0822015c15781d900560b342cf406182fe06da029c3a107661c0a025c38f014501261a08224808f019c5f8808e807300140bc403587b2157c2428521095a03aa018c3570439008e2b6802504a60b640f680572319003e2b680250036107c0cc8342801b0024173806714c9002600482e700ce003400a81eb0b1a27cc41a90a0801b00242c68649001a1e9c007400d85ce019c4f9800d0012163432487092362) (ReplayFast.packedGroup 6 0x434d40c580020e2a05cc001158102a60008460814f0004142409180024a1a047c001159902360008a28810b000454b40818002275a03dc00114a101e60008aa480e700044f040718002257a037c001132d01b600089aa80d70004534406980022aba032c0011491018e0008ade80b30004512405780022b2202ac001146101260008978808f00045014041800228e201ac00113f100ce0008918806300044b6402d8002237a00ac0011211004e0008946801b29cc0b8400b85a601ca004c029004e1bb2000c001001a004c00a800901520172004c0090016015402780008017002c00480548017004c006800b002a07ac04787a70e123b8405681cd148100260068001002600540fd81eb0172002c004817b05f60564018802d041d00c6006817b002600040ac801503f6157c05c82fb00b21034004865707b20c541ad8a67006604fa009c00d03aa004a016c7a70e120f6402b4013801a3ebc6a3800123b202e41cf8054801b00c403d8001001600c4047804f0caa1e9c384800d005a005402481eb1b0a04b417290ed002601e405f848d00e100b6000800b009e00b2006c001009e0034005802d806211c44e4400d80b200040278011002a0ed409680631cf2387c046400b801a002a009c13d002605a2006c0011a8e3ebc8ec80ad13de02e4006800907b20e7c12189d91426028a006c059001a08840048657136207e44fb400d806200344d7400b806227ca000c00112de000402c800b03221ec439980091de626fa005c00100b200242de89f680030164004803100020804005802d03de01044268034808300c432b811b21da0b94652871106321ec40474035801200b40f780010402004c68b402d80160004100801500b2002401889a3132621742de80c908d6028a005c0010402005402c80311f3a024408f87a70e12002c01689771dc63b84083830500dd00b610080151f3a195c02c859d01460024018802d034e0c740368884805b005404882d301a1002e0008201002a3e7408f87a70e12024432b80590b3a00240f7920b1ac20b1c068831c800300b4004803503de157c0008047011e1e9c38482df058e3e8c0b34001805a00540e98e171a1200040bd91cf01d60152000c0ad15c200543a2802d03a649d42098d092366002401a81ef0abe195c02080550b0a010c04f838707560d647438eff0bea3edc0058169042604bc065800080af46c4770815e8083023c05380c50f4d00b601a802d0abe479400481ef011e1e9c38482df0c1e0b94020810f174e296a016c657062a157c02c804700aa00542c2817b1a1201ac108802d00ad00d605680650abe1d3402380691a8e385c01a40698cae0d2c991899880cb157c02c8009002a103403485bd034605ec4ca8065264501a600a80ad010201a45704081815a00540f5805903221e9c384875505be186c034855f0cae16141c3899f09362662034c1eb00b206443d3870905be0b1c2af817b1f46015202cc81700d2023c3d3870900b2020416b82d526be09c416386310062021417089f2810b00c408182ff0699020602c82c7011e1e9c3848069002a00c40f582df13e5016602c8471010101662b28b9500d20162040c565014e194c039856526be4c541c040698aca04946c681451dfe019e2b2814521b24d7c1ba81251b1a076401585f105d6092407e842b1c1a01a404f40638c26028a02cc03114fd002603188f900b2157c004805523ca019a031c05902f60212004c009006223e40318c410012018c018850f11f2245431b8921001a241404787a70f621c2467887331dc20dac131804f11b9018e47c806300aa023c3d387090102246a042c8f900cf00244ed894880c7018c47c817b00ce02140208d4703d622da042c6610f4e1c24040406791f200244ed891080c7002426b84db014621e444f8009099a2522004c06300b2002404787a70e12019c4f78a410103099c7704067815a0162031c0590012023c3d38709015a27bc0318abd021e099c172406380b20024169855f1f4501660188958808f11b402a4009801202b44a940098062248400489048063019c074806700c6021404787a700b207ac3848047010227447708031145d020602082a3011e1e9c02386370bbe236406640638082023c3d3878100b207ac023808101c62762018c0630ade0d04169803081c7010404787a703d60a8c14f403186ba405c0808030810b011c02c81eb0082023c3d3878101c602043aa8709010a2762071c041011e1e9c02c81eb0546018c0238a5b157a0f3404787a70e121ec44e88ee105be28bc16381d080b30054023c063002211b4051806300ce15bc07180591b0a023c3d3804103d604243848ee101a629041be804682130d0416980bb049a463a079c52109b103a6027806280b3018c033804f00b1035e231820880b3018c238822315c211b405180d700ce010402c8d6900ce023c3d3875501c607cc2bb927881c7019c047847100c6013c4f787af0ef2278c26692aa81c313e402640dd986e0132031c067011e1e9c03180e301d219b41e680dd1f3a028c287804680c7038c29f80e100c625ea074c067011e1e9c3aa870901c614fc070804100c62664074808512c103a603380e30a7e038404787a713321c2496b896e81c703a407180630686034a071c067011e1e9c38487810f52010400a81eb0546))) (q (q (ReplayFast.packedGroup 6 0x3e47de802502d2016c2634025800e001481092bb0766407c05c800b224a40ac00d801f0b061a0409b813b004a008401580c124e9009695d8583076602dc71e81d91625007e09285871f7a158c49f871722c238f409d80ec80370c6c0124005a24a121400d801f000a02b4253807d004b071c07a8d3e800b007c00d8fbb0742044c003912500160c5400280c3016e073c6f182c5276e303c06e4005815a04c4003802508fe002c09d8131224a0c5400f801b1f760e840898051090a02d492880610f3e378c04f809b007e00140ec88bb018d00960059125062a02b400f801b1f760e840988007090a0714012879f24a2076404f8f94804b4edc777816e803f007c0038b8c803f007c077889a803f3eec00dc0070016129400d85890232189c2b1855d0f3e0dda00dc01b01de1294028829a8037001c38b84a50b09001e0bd8ad7224a03a40058f9d000e029c080812d006900660718e3a8017449400c800b003600741d98b39176e007c0228051004a0064005801f00a225f2012c1c70766436418e8d35180e049c0518d36803f002c00c83b32045002e00580fd0216002c00f90210221007e00c804f003e0e8c012855d1a121622012c01f0016060200fc1170017007c089800a803f007c00c813d0e2e408c0298fa28017007c00c813d0e2e121432a800b009e228404580e6803f0064812801f26de044c1e788a0803f006401e90250302045a00cc01f0cf21e6400c801b004a00a40754019809e195424280d5003e148402780a722fe02e433585010d0200c40b987bd0dba0064169803326d2009c6419340804f009c5db83bb06d100ce07e8197032a041c04140198172300c06c80df26d2006401381b5063a0de2018c01f0a42013c01890cd26ee408a018c04f01c6007c290804f014e040405c866b0a3a14043408033006216d440481288067029c8bf866b00ee00cc1698339067a0d1411e80fb00f100ce3358055006609b40464077814e05f463289870105007e80f801f1f760c240a0401f80f6007c80f8141102a04740278485010a0024081803100924b4c8b780a700ee03fc06b81210176023a03dc11d0152040480f8fbb028220a4074855b070e013c7ce80a7001201ea08ec04f0202407c08181331f760e1c0a0882901d200d408e806c826700d480f810305a6121408485590266013c0364133820217848ea887d0b390216004803501520212097c10f008104b602c832f00e100ae0158253147a176c22b802081ff035c07f4123821e00d208ac12d0041042e083803481eb03d408a812307520e641f980710f6e042a094c63906e1042e09482f10542042a095c10103e600d2094c31502520814608932d1b1904a62d880250fa5048e08a8101023f03cc038411580e202b407a92db075a3e9c91981250f6e04543488de30ffa180c52985ae81eb4494074807101a203d41d38100823719a407e8e0f1852373469f814f0a9e155465a81410f71038606b805f155201340708025266503768928070801b157c04c810901ba157c0a2858500860e9c1d28587224a0264084805d015a472c3a2809f062a021c928800c8213195400540dd80ba157c2c281450b0e472c0ff88431dfe035c90d92f3013e17d45598f050652037207fc09901c1028e1f180a281eb16fc05140f38b8a028a078c4cb014503b6272853c81bf13940c540d989ca0632026c4ff0099035e207804c819b060c02640c9882a0132062c4f1009902ee29d804c817314640264099891a013204bc1fd0245023e852853c811703d410b401f81fe007a042d23d0201002604780850a02025c0648b390a6200241b2808a812f021480d85090099023e2898056810b143c0314081a43214e203fc38d014501ee0718b20807301cc126803900f601fc017804f00b901fe6c680e9068202ec7ce80810172028c04b80d703d60174080855b0b6e023c546407b80e609341a0807b0a422a1c04b808101ae079402e802300fe070c5598631038101fe1a08023013210c401580f301e201fa040c2c320a501ee039804f00ba01d608085df00d101ce1a2807301020aac08080750cde01ea03ac081055604041a2807501b2042401a4075807209346c680e901020aac1a08283056e43bc0398ae1068a031408090ef15c201c42dc82c100e90206039824d00720d140ac81eb01b20404066807b8bbe0214040831700f5036630a80350e1601aa066cd8d01d204042ad81eb15c2033459040c59c1201ea039c46d00e502be18a80ae80e701cc08088991a8e157c2fd80ab039d01ce05180bb009a093401c83451b1a03a42db855b01b201cc04b81eb0afa1e1c3ac904d018a0b3a04bc341012e035c058407394b601cc1b3872d065a004a06cc38f00ad031600089ee80f301ec9d5807880eb01d455e401780e201a401a801700ad01d69d58a5a8073037c03a86890072093445a407586820c84344803900ea037c1ab81b9062a02b423b80c5076a05ac6dd80fd01b2109408d815081bf0d0407684370e2901d60d780df023e01d46a8411f96c6037e08f80df08d211c4369812a823f06bc7394115815a39ca03ac34100e904260f980708003000455d410180022b92043c001010d020e0008082815f000405740fd8002234201fc001007d03a60008ae681c7000419f40d18002101a066c001069d032e00084208193) (ReplayFast.packedGroup 5 0x4042f080168027002c08085e10026005e0018048802711b400581010ce6003404680411482012c0788035025e0f0c25080110269002e0ea801323b2226400580970abe019c7d78d47031e03a4526839f01220d6c18a803a8027000c01a806d00ae019400980bd03de01c2009c55f01320382006c039001a0d04126835d0e42209c7fa833b0be618c431582db0032005c00981ab0366033408a8a87017e02ba009c8270be60c0c30e80130835005e2f9824d06820a0c05883630586033c00b80c4803300e41ae8ff5003202c458b4019800a0bda00bc09d003a0082009c24d0a6a0b6c1a0833b0e4202cc04a934101921bf2006c005001701cc1ae805c8007002c238800b015a04040018035000a01a402c8009059201b402b800703ea0b8a005c00300b2001400380350012001485c870f0dba01b402b800d00d6018c005915323ee0264034817301ae0132006c06b21721c3c36e80090016017c8a9806880170024335814700c5000e01a800b002e001405680cb00320b9438787590026000c2c580890019004e004806f14b6051c55e4003806a002c00b8005015a021c09e801b0e2e00d4684800b00320b94384872d0e1e1d6400b82d30caa002400281090b0a12041c38003093e0394009806f138e296a00dc13d05a619542368d4701ee34242af800d028a00aa00cc0350016099c00bc63d0012040407182e50e1a39743c28017225a00a4080401781c60b9438687850202001400785b50bc215cc016828101e62b5c074400f8cd6005c06880d726bd002e00280078246015a002d125000a0404003811f224a003c00d800b006d003e89280190022003c00280070016121401781490d1a0e7408984af01b60c540eb841f004619447be809106b600ec074401b83c600660028201001f44940028101000e1214007838700fe47c4034400f804a007c892800502020024007801b1c76160430a8789206e00d2007d125004e00140808025003e1214290868d073a240400c8105001e04342f285f10416024c07486450ab62ba43bf857c803344940028101004600a400c4025a24a009c002802f002205243468025095d00a62f0806c804f4494005831b0052071c6889125000a009a014d12500160c6c08d8814804f04ac038402584960d7c14484310bb5006689280a90012001400c8100803f449400280e280370014892802f014d0016002902307664aec002902b2042001c892800b203e19e405c801b003e160c07c80250ca24b0401380ed03624a42013c007000a408495d901f0172007c24284c300c212fa012c005203e19e4003902b20424aec1d980b90016449400d801f0b06)) (q (ReplayFast.packedGroup 3 0x2c2da8611001e47540364003800602a2000c9ef0012002c000916f00062902006c00d015243bc01a800900161a5433a8e5d002604bc17280110489004e0058009006a001c8b7400b8026002c2f1806c8017002c03440138016003400a80550082177c0808035002602b42af8d47008e3ebc52081eb070e0f0c07880ab0485005600580151a8e01d200ac00b00ea002c006855f01423ebc20680350026005c72c83d9008602441ad8315027e005200bc2cb1f5e0e1c05681eb0486020402b401385ce002c050822101d20c540528070801711c4009846d0016040401a82cb00ae4864025892e8027004c06980110016) (ReplayFast.packedGroup 1 0x224a00140358009001a002c000803500da001c00181468017015c0068035015a038c0808009021e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28772 : (runProg 6 (evenMask 217) (s28772,get4 s28772 0) p28772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h69 h78 h84 h90 h96 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28772 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4283 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5425,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1876,(R Z6775 u108 108),Z1876,Z1876⟩,(R u120 Z2913 120)⟩,⟨⟨(R Z190 u84 84),Z4774,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1119,Z5688,Z1119,Z1119⟩,⟨Z2083,(R Z6978 u108 108),Z2083,Z2083⟩,(R u126 Z3209 126)⟩,⟨⟨Z436,(R Z5092 u84 84),Z436,Z436⟩,⟨Z1381,Z6002,Z1381,Z1381⟩,⟨Z2348,(R Z7349 u108 108),Z2348,Z2348⟩,Z3546⟩,⟨⟨Z638,Z5248,Z638,Z638⟩,⟨(R u65 Z1703 65),Z6350,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2586,(R Z7603 u116 116),Z2586,Z2586⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4391,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R (R Z5498 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1942,Z6830,Z1942,Z1942⟩,(R u121 Z2951 121)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4821,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u7 Z1149 7),(R (R Z5731 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2162,(R Z7075 u16 16),Z2162,Z2162⟩,Z3351⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5121 u84 84) u96 96),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1461,Z6071,Z1461,Z1461⟩,⟨(R u126 Z2391 126),(R (R Z7419 u16 16) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3595⟩,⟨⟨(R u7 Z719 7),(R (R Z5297 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z6422,Z1746,Z1746⟩,⟨Z2655,(R (R Z7693 u28 28) u108 108),Z2655,Z2655⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4559,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1046 u53 53),(R (R Z5571 u63 63) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1992 7),(R (R Z6879 u108 108) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z4882 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1212 120),Z5777,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z7167 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3422⟩,⟨⟨(R u107 Z535 107),(R Z5150 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 Z1535 126),(R Z6131 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7454 u16 16),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3645⟩,⟨⟨Z802,(R Z5352 u90 90),Z802,Z802⟩,⟨Z1765,(R (R Z6563 u28 28) u116 116),Z1765,Z1765⟩,⟨Z2680,(R Z7751 u28 28),Z2680,Z2680⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4691 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1088,Z1088⟩,⟨(R u104 Z2058 104),Z6900,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5855,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2266 u43 43),(R Z7274 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3489⟩,⟨⟨Z584,(R Z5194 u90 90),Z584,Z584⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6226 u116 116),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2541 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3732⟩,⟨⟨(R u65 Z851 65),(R Z5380 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,Z6724,Z1821,Z1821⟩,⟨(R u62 Z2790 62),(R Z7819 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5442 u63 63) u96 96) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1899,(R Z6784 u16 16),Z1899,Z1899⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4783 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u118 118),Z5696,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2117 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u14 Z453 14),(R Z5100 u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1390,Z6029,Z1390,Z1390⟩,⟨(R u62 (R u14 Z2358 14) 62),Z7367,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3564⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R Z5257 u63 63) u127 127),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1718,Z6370,Z1718,Z1718⟩,⟨(R Z2611 u118 118),(R Z7627 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4418 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,(R Z5519 u96 96),Z973,Z973⟩,⟨(R Z1950 u40 40),(R (R Z6846 u28 28) u116 116),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z306 7),Z4842,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z5741,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2185 u108 108),(R Z7097 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3357⟩,⟨⟨Z514,(R Z5131 u84 84),Z514,Z514⟩,⟨Z1476,Z6091,Z1476,Z1476⟩,⟨(R (R Z2424 u43 43) u63 63),(R (R Z7430 u16 16) u108 108),(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,Z3613⟩,⟨⟨(R u7 Z725 7),(R (R Z5306 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1753,Z6458,Z1753,Z1753⟩,⟨Z2659,(R Z7716 u116 116),Z2659,Z2659⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4582,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1053 117),(R (R Z5586 u63 63) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1997 7),Z6887,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z4888 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R (R Z5788 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2241 107),Z7185,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3428⟩,⟨⟨Z548,(R (R (R Z5156 u63 63) u84 84) u127 127),Z548,Z548⟩,⟨Z1555,Z6142,Z1555,Z1555⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R Z7464 u16 16) u108 108),(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,Z3661⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5357 u90 90),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z1790 u43 43),(R Z6614 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2689 u56 56),(R (R Z7757 u28 28) u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4731 u63 63) u127 127),Z141,Z141⟩,⟨(R Z1097 u30 30),(R (R (R Z5652 u63 63) u96 96) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6922 u28 28),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u1 Z398 1),(R (R Z5076 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5923,Z1358,Z1358⟩,⟨Z2318,(R (R Z7288 u108 108) u116 116),Z2318,Z2318⟩,Z3501⟩,⟨⟨(R Z594 u108 108),(R Z5201 u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z6278 u108 108),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R (R Z7562 u108 108) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739⟩,⟨⟨Z859,(R (R (R Z5396 u63 63) u90 90) u127 127),Z859,Z859⟩,⟨Z1828,(R Z6738 u28 28),Z1828,Z1828⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7830 u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4331,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R (R Z5463 u63 63) u127 127),Z938,Z938⟩,⟨(R u117 Z1909 117),(R Z6796 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u14 Z267 14),(R Z4797 u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1135 7),(R (R Z5707 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7031 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3322⟩,⟨⟨Z464,(R Z5105 u84 84),Z464,Z464⟩,⟨Z1430,(R Z6042 u16 16),Z1430,Z1430⟩,⟨(R u62 Z2365 62),(R (R Z7401 u16 16) u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3570⟩,⟨⟨(R u14 Z657 14),Z5270,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1729,Z6390,Z1729,Z1729⟩,⟨Z2620,(R (R Z7648 u28 28) u108 108),Z2620,Z2620⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4475,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z5540,Z980,Z980⟩,⟨Z1957,(R Z6854 u116 116),Z1957,Z1957⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z319 71),Z4853,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5761,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2226 107),(R Z7128 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3375⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1484,Z6106,Z1484,Z1484⟩,⟨(R u107 Z2428 107),(R (R Z7442 u16 16) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3618⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,(R Z6518 u108 108),Z1757,Z1757⟩,⟨(R Z2663 u116 116),(R Z7734 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4627,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1064 117),(R Z5606 u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6891 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z4903 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R (R Z5827 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,(R Z7211 u108 108),Z2256,Z2256⟩,Z3437⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5173 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1574,Z6166,Z1574,Z1574⟩,⟨Z2490,(R (R (R Z7484 u16 16) u108 108) u116 116),Z2490,Z2490⟩,Z3675⟩,⟨⟨(R u1 Z814 1),(R Z5363 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,Z6650,Z1797,Z1797⟩,⟨(R u117 Z2761 117),(R (R Z7766 u28 28) u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4022⟩⟩,⟨⟨⟨Z163,(R Z4758 u84 84),Z163,Z163⟩,⟨Z1104,Z5665,Z1104,Z1104⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6937 u16 16),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u65 Z418 65),(R (R Z5081 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1368,Z5962,Z1368,Z1368⟩,⟨Z2330,(R Z7298 u16 16),Z2330,Z2330⟩,Z3512⟩,⟨⟨(R Z598 u108 108),Z5216,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u1 Z1672 1),(R (R Z6310 u16 16) u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2561,(R Z7588 u28 28),Z2561,Z2561⟩,Z3757⟩,⟨⟨Z877,(R Z5406 u90 90),Z877,Z877⟩,⟨Z1838,(R Z6746 u116 116),Z1838,Z1838⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R Z7849 u108 108) u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4367 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,Z5481,Z958,Z958⟩,⟨Z1924,Z6811,Z1924,Z1924⟩,(R u57 Z2946 57)⟩,⟨⟨Z292,Z4814,Z292,Z292⟩,⟨(R u7 Z1143 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,(R Z7049 u108 108),Z2151,Z2151⟩,Z3333⟩,⟨⟨(R Z488 u78 78),(R Z5113 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6062 u28 28),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 Z2380 126),(R Z7412 u16 16),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3579⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5276 u63 63) u127 127),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1740,(R Z6409 u28 28),Z1740,Z1740⟩,⟨Z2633,(R Z7674 u108 108),Z2633,Z2633⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4515,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z5549,Z989,Z989⟩,⟨Z1968,(R Z6865 u108 108),Z1968,Z1968⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z327 71),Z4862,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1193,Z5769,Z1193,Z1193⟩,⟨(R u107 Z2233 107),(R Z7148 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3386⟩,⟨⟨Z525,(R Z5143 u84 84),Z525,Z525⟩,⟨(R Z1496 u125 125),Z6118,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2438 107),(R (R Z7447 u16 16) u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3633⟩,⟨⟨(R u71 Z748 71),(R (R Z5340 u90 90) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1761,(R Z6538 u28 28),Z1761,Z1761⟩,⟨Z2670,(R Z7740 u28 28),Z2670,Z2670⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4654,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z5615 u96 96),Z1077,Z1077⟩,⟨(R u71 Z2021 71),Z6895,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3079⟩,⟨⟨(R u71 Z366 71),(R Z5063 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),Z5841,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2260,(R (R Z7253 u28 28) u108 108),Z2260,Z2260⟩,Z3452⟩,⟨⟨Z577,(R (R (R Z5182 u63 63) u84 84) u127 127),Z577,Z577⟩,⟨(R Z1600 u96 96),(R Z6194 u28 28),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2507,(R Z7508 u108 108),Z2507,Z2507⟩,Z3713⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1808 107),(R Z6710 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7800,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨Z182,(R (R (R Z4767 u63 63) u84 84) u127 127),Z182,Z182⟩,⟨Z1110,(R (R Z5671 u63 63) u127 127),Z1110,Z1110⟩,⟨(R u104 Z2074 104),(R Z6955 u108 108),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,Z5986,Z1373,Z1373⟩,⟨(R Z2342 u125 125),(R Z7322 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3528⟩,⟨⟨(R u14 Z605 14),Z5233,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u65 Z1695 65),(R Z6319 u16 16),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2581,(R (R Z7593 u28 28) u108 108),Z2581,Z2581⟩,Z3762⟩,⟨⟨Z887,(R (R (R Z5417 u63 63) u90 90) u127 127),Z887,Z887⟩,⟨(R u104 Z1857 104),Z6757,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u120 Z2858 120),(R Z4255 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4287 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),Z5429,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1893,(R Z6780 u16 16),Z1893,Z1893⟩,(R u120 (R u104 Z2914 104) 120)⟩,⟨⟨(R Z191 u84 84),Z4777,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1124 u118 118),Z5691,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2089 57),(R Z6988 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z440,(R Z5095 u84 84),Z440,Z440⟩,⟨Z1385,(R Z6014 u108 108),Z1385,Z1385⟩,⟨(R u62 Z2351 62),(R (R Z7358 u28 28) u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3547⟩,⟨⟨Z641,Z5251,Z641,Z641⟩,⟨(R u65 Z1704 65),Z6358,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,(R Z7614 u108 108),Z2596,Z2596⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4399,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R (R Z5502 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1943,(R Z6839 u28 28),Z1943,Z1943⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z4825 u63 63) u127 127),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u71 Z1158 71),Z5732,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,(R (R Z7078 u16 16) u108 108),Z2171,Z2171⟩,Z3352⟩,⟨⟨Z493,(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),Z493,Z493⟩,⟨(R Z1469 u30 30),Z6075,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2401,(R (R Z7421 u16 16) u116 116),Z2401,Z2401⟩,Z3609⟩,⟨⟨(R u7 Z720 7),Z5298,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1749,(R Z6434 u108 108),Z1749,Z1749⟩,⟨Z2656,(R (R Z7695 u28 28) u116 116),Z2656,Z2656⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4562,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1047 u53 53),Z5572,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1993 7),Z6884,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z332 71),Z4883,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),(R (R Z5778 u63 63) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z7168 u108 108) u116 116),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3424⟩,⟨⟨(R u107 Z538 107),(R Z5151 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6134,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z7457 u16 16) u108 108),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3647⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5353 u90 90),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1787 u43 43),Z6570,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2681,(R (R Z7752 u28 28) u116 116),Z2681,Z2681⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4706 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1089,(R (R (R Z5637 u63 63) u96 96) u127 127),Z1089,Z1089⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z6913 u108 108),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨Z387,(R (R Z5073 u84 84) u90 90),Z387,Z387⟩,⟨(R Z1312 u28 28),(R (R Z5856 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2267 u43 43),(R Z7276 u116 116),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3491⟩,⟨⟨Z586,(R Z5196 u90 90),Z586,Z586⟩,⟨(R Z1605 u127 127),(R Z6254 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2542 121),(R Z7548 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3733⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,(R Z6727 u108 108),Z1822,Z1822⟩,⟨(R u62 Z2792 62),(R Z7821 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4159 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z5448,Z917,Z917⟩,⟨(R u117 Z1900 117),(R Z6786 u16 16),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4785 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u118 118),(R (R Z5697 u63 63) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2119 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3318⟩,⟨⟨Z456,(R (R (R Z5101 u63 63) u84 84) u127 127),Z456,Z456⟩,⟨Z1391,Z6030,Z1391,Z1391⟩,⟨(R u62 Z2360 62),(R Z7384 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3566⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z5258,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨Z1723,Z6374,Z1723,Z1723⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7628 u108 108) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4419 u63 63) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z974,(R (R (R Z5520 u63 63) u96 96) u127 127),Z974,Z974⟩,⟨(R u104 Z1951 104),(R Z6847 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z314 7),Z4844,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R Z5742 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2186 u108 108),Z7112,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3359⟩,⟨⟨(R Z515 u43 43),(R Z5132 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1478,(R Z6094 u116 116),Z1478,Z1478⟩,⟨(R Z2425 u63 63),(R (R Z7434 u16 16) u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3614⟩,⟨⟨(R u71 Z733 71),(R (R Z5312 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1754,(R Z6478 u108 108),Z1754,Z1754⟩,⟨(R Z2660 u116 116),(R Z7719 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4585 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1056 117),(R Z5590 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6888,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z4893 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),Z5818,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2253,(R (R Z7192 u16 16) u28 28),Z2253,Z2253⟩,Z3430⟩,⟨⟨Z550,(R Z5165 u84 84),Z550,Z550⟩,⟨Z1556,(R Z6154 u108 108),Z1556,Z1556⟩,⟨(R u104 Z2482 104),(R (R Z7470 u16 16) u108 108),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3663⟩,⟨⟨(R Z809 u96 96),(R Z5358 u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1791 u43 43),(R Z6622 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2692 u56 56),(R (R Z7763 u28 28) u108 108),(R Z2692 u56 56),(R Z2692 u56 56)⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨Z156,(R Z4751 u84 84),Z156,Z156⟩,⟨(R Z1101 u30 30),Z5656,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u104 Z2067 104),Z6926,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u1 Z401 1),(R (R Z5077 u84 84) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1363 u28 28),(R Z5947 u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2320,(R Z7289 u108 108),Z2320,Z2320⟩,Z3503⟩,⟨⟨(R Z595 u108 108),(R Z5202 u90 90),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6294 u16 16),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7568 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3753⟩,⟨⟨Z864,(R Z5397 u90 90),Z864,Z864⟩,⟨Z1832,Z6741,Z1832,Z1832⟩,⟨(R (R (R Z2849 u53 53) u56 56) u63 63),(R Z7837 u108 108),(R (R (R Z2849 u53 53) u56 56) u63 63),(R (R (R Z2849 u53 53) u56 56) u63 63)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4347,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,Z5466,Z940,Z940⟩,⟨(R u117 Z1911 117),(R Z6802 u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2943 57)⟩,⟨⟨Z270,(R (R (R Z4798 u63 63) u90 90) u127 127),Z270,Z270⟩,⟨(R u7 Z1137 7),Z5710,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z7033 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3323⟩,⟨⟨Z470,(R Z5108 u84 84),Z470,Z470⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z6046,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z7404 u16 16),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3572⟩,⟨⟨(R u14 Z659 14),Z5271,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1734,(R Z6394 u116 116),Z1734,Z1734⟩,⟨Z2623,(R (R Z7650 u28 28) u116 116),Z2623,Z2623⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4509 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R (R Z5541 u63 63) u127 127),Z982,Z982⟩,⟨(R u104 Z1961 104),Z6856,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z320 71),(R (R Z4858 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5763,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2228 107),(R (R Z7133 u28 28) u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3382⟩,⟨⟨Z520,(R Z5138 u84 84),Z520,Z520⟩,⟨Z1487,(R Z6110 u16 16),Z1487,Z1487⟩,⟨Z2429,(R (R Z7444 u16 16) u28 28),Z2429,Z2429⟩,Z3619⟩,⟨⟨(R u71 Z742 71),(R Z5330 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,(R Z6526 u116 116),Z1758,Z1758⟩,⟨(R Z2664 u116 116),(R (R Z7737 u28 28) u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4646 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2016 71),Z6892,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z363 71),(R Z5059 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),(R (R Z5831 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2257,(R Z7217 u28 28),Z2257,Z2257⟩,Z3443⟩,⟨⟨Z573,(R (R (R Z5177 u63 63) u84 84) u127 127),Z573,Z573⟩,⟨(R Z1579 u63 63),(R Z6174 u16 16),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u104 Z2495 104),(R (R Z7485 u16 16) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3677⟩,⟨⟨(R u1 Z817 1),(R Z5366 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1799 107),(R Z6658 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u117 Z2764 117),(R Z7783 u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4042⟩⟩,⟨⟨⟨Z164,(R Z4761 u84 84),Z164,Z164⟩,⟨Z1105,Z5666,Z1105,Z1105⟩,⟨(R u104 Z2071 104),(R Z6939 u16 16),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z421 65),(R (R Z5082 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1369,(R Z5970 u16 16),Z1369,Z1369⟩,⟨Z2332,(R Z7300 u16 16),Z2332,Z2332⟩,Z3517⟩,⟨⟨Z599,(R (R Z5221 u63 63) u127 127),Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z6314 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2572,(R Z7589 u28 28),Z2572,Z2572⟩,Z3759⟩,⟨⟨Z879,(R (R (R Z5407 u63 63) u90 90) u127 127),Z879,Z879⟩,⟨(R u104 Z1845 104),(R Z6749 u16 16),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7850 u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4379,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,(R (R Z5487 u63 63) u127 127),Z961,Z961⟩,⟨Z1930,(R Z6819 u28 28),Z1930,Z1930⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4815,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u7 Z1145 7),Z5725,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2157,(R Z7064 u108 108),Z2157,Z2157⟩,Z3337⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z5114 u63 63) u84 84) u127 127),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z6063 u28 28),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u126 Z2382 126),(R (R Z7413 u16 16) u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3589⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R Z5291 u63 63) u127 127),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1741,(R Z6410 u28 28),Z1741,Z1741⟩,⟨Z2635,(R Z7682 u108 108),Z2635,Z2635⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4523,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z992 u28 28),(R (R Z5550 u63 63) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1975 u118 118),(R Z6867 u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z328 71),Z4863,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1199,Z5772,Z1199,Z1199⟩,⟨(R u107 Z2234 107),(R Z7154 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3388⟩,⟨⟨(R u107 Z526 107),(R Z5146 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1497 u125 125),Z6122,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2440 107),(R (R (R Z7449 u16 16) u28 28) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3641⟩,⟨⟨(R u71 Z749 71),(R (R Z5342 u90 90) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1762,(R Z6542 u28 28),Z1762,Z1762⟩,⟨Z2674,(R (R Z7744 u28 28) u108 108),Z2674,Z2674⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4666,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R Z6897 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5066 u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1280 121),(R (R Z5842 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2261,(R (R Z7255 u28 28) u116 116),Z2261,Z2261⟩,Z3454⟩,⟨⟨Z578,(R Z5185 u84 84),Z578,Z578⟩,⟨(R (R Z1601 u96 96) u127 127),Z6198,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u57 Z2509 57),(R Z7512 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3715⟩,⟨⟨(R u65 Z845 65),(R Z5374 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z6713,Z1814,Z1814⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7801 u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨Z185,(R Z4768 u90 90),Z185,Z185⟩,⟨Z1113,Z5680,Z1113,Z1113⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6961 u28 28),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z5089 u84 84) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,(R Z5990 u28 28),Z1374,Z1374⟩,⟨(R Z2344 u125 125),(R Z7328 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3531⟩,⟨⟨(R u14 Z606 14),(R (R Z5234 u63 63) u127 127),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u65 Z1698 65),(R (R Z6334 u16 16) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,(R Z7594 u28 28),Z2582,Z2582⟩,Z3763⟩,⟨⟨Z897,(R Z5418 u96 96),Z897,Z897⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6760 u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u117 Z2863 117),(R Z4259 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4291 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5430 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1894 u53 53),(R Z6782 u16 16),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u120 (R u104 Z2924 104) 120)⟩,⟨⟨(R Z192 u84 84),Z4778,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1125 u118 118),(R (R Z5692 u63 63) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6992 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u14 Z446 14),(R Z5096 u84 84),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1388,(R Z6022 u116 116),Z1388,Z1388⟩,⟨(R u62 Z2354 62),(R (R Z7360 u28 28) u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3550⟩,⟨⟨Z644,Z5253,Z644,Z644⟩,⟨Z1706,(R Z6362 u28 28),Z1706,Z1706⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7616 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4414,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R (R Z5508 u63 63) u127 127),Z969,Z969⟩,⟨(R Z1945 u40 40),(R Z6841 u28 28),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4837 u63 63) u96 96) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z5736,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2180,(R Z7085 u28 28),Z2180,Z2180⟩,Z3353⟩,⟨⟨Z496,(R Z5127 u84 84),Z496,Z496⟩,⟨(R Z1470 u30 30),(R Z6086 u108 108),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2403,(R (R Z7424 u16 16) u28 28),Z2403,Z2403⟩,Z3610⟩,⟨⟨(R u7 Z722 7),Z5301,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1750,(R Z6442 u116 116),Z1750,Z1750⟩,⟨Z2657,(R Z7703 u116 116),Z2657,Z2657⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4566,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1049 u53 53),(R (R Z5576 u63 63) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1995 7),Z6885,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3018⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4884,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5781,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R u107 Z2239 107) u108 108),Z7179,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3425⟩,⟨⟨Z540,(R Z5152 u84 84),Z540,Z540⟩,⟨Z1553,Z6138,Z1553,Z1553⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),(R Z7460 u16 16),(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,Z3649⟩,⟨⟨(R Z806 u78 78),(R Z5355 u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1788,(R Z6586 u108 108),Z1788,Z1788⟩,⟨Z2682,(R Z7753 u28 28),Z2682,Z2682⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4707 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1092,(R (R (R Z5642 u63 63) u96 96) u127 127),Z1092,Z1092⟩,⟨(R u104 Z2061 104),Z6918,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u1 Z389 1),(R (R Z5074 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5862 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,(R Z7279 u108 108),Z2295,Z2295⟩,Z3498⟩,⟨⟨Z589,(R Z5197 u90 90),Z589,Z589⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6258,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7553 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3735⟩,⟨⟨(R u65 Z854 65),(R Z5390 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1826,(R Z6733 u16 16),Z1826,Z1826⟩,⟨Z2825,(R Z7827 u108 108),Z2825,Z2825⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4315,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z926,(R (R Z5453 u63 63) u127 127),Z926,Z926⟩,⟨(R u117 Z1903 117),(R (R Z6789 u16 16) u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4791 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z5700,Z1129,Z1129⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7018 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3319⟩,⟨⟨(R u14 Z457 14),(R (R Z5102 u84 84) u96 96),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1392,Z6031,Z1392,Z1392⟩,⟨(R u62 Z2362 62),(R Z7392 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3568⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z5266,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1724,Z6378,Z1724,Z1724⟩,⟨Z2613,(R Z7639 u108 108),Z2613,Z2613⟩,Z3789⟩⟩,⟨⟨⟨Z35,(R Z4442 u96 96),Z35,Z35⟩,⟨Z976,(R (R Z5531 u63 63) u127 127),Z976,Z976⟩,⟨(R u104 Z1954 104),Z6849,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z315 7),Z4847,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R Z5746 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,(R Z7114 u108 108),Z2187,Z2187⟩,Z3372⟩,⟨⟨(R Z517 u43 43),(R Z5133 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1479,Z6099,Z1479,Z1479⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7437 u16 16),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3615⟩,⟨⟨(R u71 Z736 71),(R Z5313 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,Z6498,Z1755,Z1755⟩,⟨(R Z2661 u116 116),(R Z7727 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4586 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1058 117),(R Z5591 u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6889,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u7 Z340 7),Z4896,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),Z5821,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2254,(R Z7195 u16 16),Z2254,Z2254⟩,Z3433⟩,⟨⟨Z555,(R (R (R Z5171 u63 63) u84 84) u127 127),Z555,Z555⟩,⟨Z1558,Z6158,Z1558,Z1558⟩,⟨(R u104 Z2488 104),(R (R Z7472 u16 16) u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3670⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5361 u90 90),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1792,(R Z6638 u108 108),Z1792,Z1792⟩,⟨(R u117 Z2757 117),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3994⟩⟩,⟨⟨⟨Z161,(R (R Z4752 u84 84) u90 90),Z161,Z161⟩,⟨(R Z1102 u30 30),Z5661,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z6928 u108 108),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u1 Z402 1),(R (R Z5078 u84 84) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1364 u28 28),Z5954,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2323,(R Z7295 u16 16),Z2323,Z2323⟩,Z3505⟩,⟨⟨(R Z596 u108 108),(R Z5206 u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u1 Z1663 1),(R Z6298 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7578 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3754⟩,⟨⟨Z873,(R Z5401 u90 90),Z873,Z873⟩,⟨Z1833,(R Z6744 u108 108),Z1833,Z1833⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R Z7838 u108 108) u116 116),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4362,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,Z5467,Z942,Z942⟩,⟨(R u117 Z1914 117),(R Z6808 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2944 57)⟩,⟨⟨Z285,Z4807,Z285,Z285⟩,⟨(R u7 Z1139 7),Z5711,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),(R Z7038 u16 16),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3325⟩,⟨⟨Z481,(R Z5109 u84 84),Z481,Z481⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z6047,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R Z7407 u16 16) u108 108),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3574⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z5272,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1735,Z6398,Z1735,Z1735⟩,⟨Z2629,(R Z7656 u108 108),Z2629,Z2629⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4510 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,Z5543,Z983,Z983⟩,⟨(R u104 Z1963 104),(R Z6859 u108 108),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2965⟩,⟨⟨(R u71 Z321 71),Z4860,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R Z5767 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2230 107),(R (R Z7135 u28 28) u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3384⟩,⟨⟨Z522,(R Z5141 u84 84),Z522,Z522⟩,⟨Z1490,(R Z6111 u16 16),Z1490,Z1490⟩,⟨(R u107 Z2432 107),(R (R Z7445 u16 16) u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3620⟩,⟨⟨(R u71 Z745 71),(R Z5334 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1759,(R Z6534 u28 28),Z1759,Z1759⟩,⟨Z2668,(R Z7738 u28 28),Z2668,Z2668⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4650,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1070 u69 69),(R Z5609 u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2018 71),Z6893,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5060 u84 84) u96 96),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1276 121),(R (R Z5837 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,(R Z7234 u108 108),Z2258,Z2258⟩,Z3446⟩,⟨⟨Z574,(R Z5178 u84 84),Z574,Z574⟩,⟨Z1590,Z6178,Z1590,Z1590⟩,⟨(R u104 Z2500 104),(R Z7491 u28 28),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3708⟩,⟨⟨(R u1 Z823 1),(R Z5368 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1802 107),(R (R Z6694 u108 108) u116 116),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7791 u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨Z165,(R Z4762 u84 84),Z165,Z165⟩,⟨Z1107,Z5667,Z1107,Z1107⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z6942 u16 16) u108 108),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z5083 u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1370,Z5974,Z1370,Z1370⟩,⟨Z2334,(R Z7301 u16 16),Z2334,Z2334⟩,Z3519⟩,⟨⟨(R u14 Z602 14),Z5224,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u65 Z1692 65),(R Z6315 u16 16),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z7590 u28 28),Z2576,Z2576⟩,Z3760⟩,⟨⟨Z882,(R Z5410 u90 90),Z882,Z882⟩,⟨Z1848,(R Z6754 u28 28),Z1848,Z1848⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R Z7851 u108 108) u116 116),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z5488,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1931,(R Z6825 u108 108),Z1931,Z1931⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4816,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u7 Z1146 7),Z5726,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2159,(R (R Z7072 u16 16) u28 28),Z2159,Z2159⟩,Z3339⟩,⟨⟨(R Z490 u90 90),(R (R Z5116 u84 84) u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z6067,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2386 126),(R Z7414 u16 16),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3591⟩,⟨⟨Z705,Z5292,Z705,Z705⟩,⟨Z1743,(R Z6411 u28 28),Z1743,Z1743⟩,⟨Z2651,(R Z7688 u28 28),Z2651,Z2651⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4551 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,Z5559,Z1023,Z1023⟩,⟨Z1977,(R Z6870 u108 108),Z1977,Z1977⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z329 71),Z4866,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u56 56),(R (R Z5773 u63 63) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2235 107),(R Z7156 u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3390⟩,⟨⟨(R u107 Z529 107),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1498 u125 125),Z6126,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2451 u127 127),(R (R Z7450 u16 16) u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3642⟩,⟨⟨(R u71 Z751 71),(R (R Z5350 u90 90) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,(R (R Z6554 u28 28) u108 108),Z1763,Z1763⟩,⟨Z2675,(R (R Z7746 u28 28) u116 116),Z2675,Z2675⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4670 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5625 u96 96),Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z6898,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z5067 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1296,(R (R Z5846 u63 63) u127 127),Z1296,Z1296⟩,⟨Z2262,(R Z7261 u108 108),Z2262,Z2262⟩,Z3456⟩,⟨⟨Z580,(R (R (R Z5186 u63 63) u84 84) u127 127),Z580,Z580⟩,⟨(R (R Z1602 u96 96) u127 127),Z6202,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 Z2535 121),(R Z7518 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3725⟩,⟨⟨(R u65 Z847 65),(R Z5375 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,(R Z6716 u16 16),Z1818,Z1818⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7812 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4772,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1114,(R (R Z5686 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6967 u108 108),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z430 65),(R Z5090 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,Z5994,Z1375,Z1375⟩,⟨(R Z2345 u125 125),Z7337,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3534⟩,⟨⟨(R u14 Z609 14),(R Z5245 u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1700 65),(R Z6338 u16 16),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2584,(R (R Z7595 u28 28) u116 116),Z2584,Z2584⟩,Z3764⟩,⟨⟨Z909,Z5421,Z909,Z909⟩,⟨Z1871,(R Z6764 u16 16),Z1871,Z1871⟩,(R u117 Z2864 117),(R Z4274 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4306 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R Z5431 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1897 u53 53),(R (R Z6783 u16 16) u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4782,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u118 118),Z5693,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2115 121),(R Z6994 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u14 Z452 14),(R Z5097 u84 84),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1389,Z6026,Z1389,Z1389⟩,⟨(R u62 Z2356 62),(R Z7366 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3563⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z5256,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1712,Z6366,Z1712,Z1712⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7619 u108 108),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4417 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,(R Z5509 u96 96),Z971,Z971⟩,⟨Z1949,(R (R Z6844 u28 28) u108 108),Z1949,Z1949⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z305 7),Z4839,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R (R Z5737 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2183 u108 108),(R Z7091 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3355⟩,⟨⟨Z499,(R Z5128 u84 84),Z499,Z499⟩,⟨(R Z1472 u30 30),(R Z6087 u108 108),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2423 u43 43),(R Z7427 u16 16),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3611⟩,⟨⟨(R u7 Z723 7),(R (R Z5302 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,Z6446,Z1752,Z1752⟩,⟨Z2658,(R Z7714 u108 108),Z2658,Z2658⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4567,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1051,(R (R Z5580 u63 63) u127 127),Z1051,Z1051⟩,⟨(R u7 Z1996 7),(R Z6886 u16 16),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z334,Z4887,Z334,Z334⟩,⟨Z1235,(R (R Z5782 u63 63) u127 127),Z1235,Z1235⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7184 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3427⟩,⟨⟨Z546,(R Z5155 u84 84),Z546,Z546⟩,⟨Z1554,Z6139,Z1554,Z1554⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),(R Z7461 u16 16),(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,Z3651⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5356 u90 90),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z1789 u43 43),Z6602,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2686,(R (R Z7755 u28 28) u108 108),Z2686,Z2686⟩,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4730 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1095,(R (R (R Z5646 u63 63) u96 96) u127 127),Z1095,Z1095⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6920,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R (R Z5868 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2310,(R Z7287 u108 108),Z2310,Z2310⟩,Z3500⟩,⟨⟨Z593,(R Z5198 u90 90),Z593,Z593⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6262,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z7561 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3737⟩,⟨⟨(R u65 Z856 65),(R Z5391 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,Z6735,Z1827,Z1827⟩,⟨(R (R (R Z2847 u53 53) u56 56) u63 63),(R (R Z7828 u108 108) u116 116),(R (R (R Z2847 u53 53) u56 56) u63 63),(R (R (R Z2847 u53 53) u56 56) u63 63)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4327,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,Z5458,Z932,Z932⟩,⟨(R u117 Z1905 117),(R (R Z6791 u16 16) u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2941 57)⟩,⟨⟨Z247,(R Z4793 u90 90),Z247,Z247⟩,⟨(R u7 Z1132 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7023 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3321⟩,⟨⟨(R u14 Z459 14),(R Z5104 u84 84),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1393,Z6039,Z1393,Z1393⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z7393 u108 108) u116 116),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3569⟩,⟨⟨(R Z651 u69 69),(R (R Z5267 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1726,(R Z6386 u108 108),Z1726,Z1726⟩,⟨Z2619,(R Z7645 u28 28),Z2619,Z2619⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4467 u63 63) u96 96) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z977,Z5532,Z977,Z977⟩,⟨Z1955,(R Z6852 u108 108),Z1955,Z1955⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z4848 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R Z5752 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2188 u108 108),(R Z7124 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3373⟩,⟨⟨(R Z518 u43 43),(R Z5136 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1481,Z6102,Z1481,Z1481⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R Z7440 u16 16) u108 108),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3616⟩,⟨⟨(R u71 Z739 71),(R Z5321 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1756,Z6502,Z1756,Z1756⟩,⟨(R Z2662 u116 116),(R (R Z7728 u108 108) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4587 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z5597 u63 63) u96 96) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6890,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z4897 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),(R (R Z5822 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2255,(R (R Z7198 u16 16) u108 108),Z2255,Z2255⟩,Z3434⟩,⟨⟨Z561,(R Z5172 u84 84),Z561,Z561⟩,⟨Z1559,(R Z6162 u116 116),Z1559,Z1559⟩,⟨(R u104 Z2489 104),(R (R Z7475 u16 16) u108 108),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3672⟩,⟨⟨Z811,(R (R (R Z5362 u63 63) u90 90) u127 127),Z811,Z811⟩,⟨(R u107 Z1793 107),(R Z6646 u116 116),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u117 Z2758 117),(R (R Z7765 u28 28) u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4010⟩⟩,⟨⟨⟨Z162,(R Z4754 u84 84),Z162,Z162⟩,⟨Z1103,(R (R Z5662 u63 63) u127 127),Z1103,Z1103⟩,⟨(R u104 Z2069 104),(R (R Z6936 u16 16) u28 28),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u65 Z415 65),(R (R Z5080 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),Z5958,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2325,(R (R Z7297 u16 16) u28 28),Z2325,Z2325⟩,Z3506⟩,⟨⟨(R Z597 u108 108),(R (R (R Z5207 u63 63) u90 90) u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u1 Z1666 1),(R Z6306 u16 16),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z7579,Z2560,Z2560⟩,Z3756⟩,⟨⟨Z875,(R (R (R Z5402 u63 63) u90 90) u127 127),Z875,Z875⟩,⟨Z1834,Z6745,Z1834,Z1834⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7839 u108 108),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4366 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R (R Z5472 u63 63) u127 127),Z943,Z943⟩,⟨(R Z1919 u69 69),Z6809,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z2945 57)⟩,⟨⟨Z289,(R (R Z4812 u63 63) u127 127),Z289,Z289⟩,⟨(R u7 Z1141 7),Z5715,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R Z7043 u28 28),Z2136,Z2136⟩,Z3326⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5110 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1443 u90 90) u96 96),Z6055,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u126 Z2377 126),(R (R Z7409 u16 16) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3575⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z5275,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1736,Z6406,Z1736,Z1736⟩,⟨Z2632,(R Z7669 u108 108),Z2632,Z2632⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4511 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,Z5545,Z986,Z986⟩,⟨(R u104 Z1965 104),(R Z6861 u116 116),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z322 71),Z4861,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5768,Z1182,Z1182⟩,⟨(R u107 Z2232 107),(R Z7141 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3385⟩,⟨⟨(R u107 Z523 107),(R Z5142 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1495 u125 125),Z6114,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2434 107),(R (R Z7446 u16 16) u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3632⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1760,(R Z6535 u28 28),Z1760,Z1760⟩,⟨Z2669,(R (R Z7739 u28 28) u116 116),Z2669,Z2669⟩,Z3873⟩⟩,⟨⟨⟨Z88,Z4651,Z88,Z88⟩,⟨Z1076,(R Z5610 u96 96),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z6894,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3071⟩,⟨⟨(R u71 Z365 71),(R Z5062 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z5838,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,(R Z7244 u108 108),Z2259,Z2259⟩,Z3451⟩,⟨⟨Z575,(R Z5181 u84 84),Z575,Z575⟩,⟨Z1591,Z6190,Z1591,Z1591⟩,⟨(R Z2503 u108 108),Z7506,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3710⟩,⟨⟨(R u65 Z840 65),(R Z5371 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1805 107),(R (R Z6695 u108 108) u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7799 u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨Z166,(R Z4766 u84 84),Z166,Z166⟩,⟨Z1108,Z5670,Z1108,Z1108⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6947,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5086 u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,Z5978,Z1372,Z1372⟩,⟨Z2336,(R (R Z7303 u16 16) u108 108),Z2336,Z2336⟩,Z3521⟩,⟨⟨(R u14 Z603 14),Z5229,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u65 Z1694 65),(R Z6318 u16 16),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2579,(R Z7591 u28 28),Z2579,Z2579⟩,Z3761⟩,⟨⟨Z884,(R (R (R Z5411 u63 63) u90 90) u127 127),Z884,Z884⟩,⟨(R u104 Z1851 104),Z6756,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u120 Z2857 120),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4383,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R Z5493 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1934,(R Z6829 u28 28),Z1934,Z1934⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z296 u69 69),Z4820,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1148 7),Z5730,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2161,(R Z7073 u16 16),Z2161,Z2161⟩,Z3341⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5117 u84 84) u96 96),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1447,Z6070,Z1447,Z1447⟩,⟨(R u126 Z2388 126),(R Z7416 u16 16),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3593⟩,⟨⟨(R u7 Z716 7),Z5296,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,Z6418,Z1744,Z1744⟩,⟨Z2652,(R Z7690 u28 28),Z2652,Z2652⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4558,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R (R Z5565 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R Z6878 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z4867 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u56 56),Z5774,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7159 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3413⟩,⟨⟨(R u107 Z532 107),(R Z5149 u84 84),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1499 u125 125),(R Z6130 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2454,(R (R (R Z7451 u16 16) u28 28) u116 116),Z2454,Z2454⟩,Z3644⟩,⟨⟨Z791,(R (R (R (R Z5351 u63 63) u90 90) u96 96) u127 127),Z791,Z791⟩,⟨Z1764,(R (R Z6562 u28 28) u116 116),Z1764,Z1764⟩,⟨Z2676,(R (R Z7750 u28 28) u108 108),Z2676,Z2676⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4671 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1083,(R Z5630 u96 96),Z1083,Z1083⟩,⟨(R u104 Z2057 104),(R Z6899 u116 116),(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5071 u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5852 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2264 u43 43),Z7262,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3458⟩,⟨⟨Z583,(R (R (R Z5192 u63 63) u84 84) u127 127),Z583,Z583⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6218 u108 108),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7527 u28 28) u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3729⟩,⟨⟨(R u65 Z849 65),(R Z5376 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R Z6721 u28 28),Z1820,Z1820⟩,⟨(R u62 Z2789 62),(R (R Z7813 u108 108) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z189,Z4773,Z189,Z189⟩,⟨Z1116,Z5687,Z1116,Z1116⟩,⟨(R u104 Z2078 104),(R Z6972 u28 28),(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z431 65),(R Z5091 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,Z5998,Z1376,Z1376⟩,⟨(R Z2346 u125 125),(R Z7339 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3545⟩,⟨⟨Z625,(R (R (R Z5246 u63 63) u96 96) u127 127),Z625,Z625⟩,⟨(R u65 Z1701 65),(R (R Z6342 u16 16) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2585,(R Z7596 u28 28),Z2585,Z2585⟩,Z3775⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5424,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1873,Z6772,Z1873,Z1873⟩,(R u120 (R u104 Z2912 104) 120),(R Z4275 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28772 ok28772)
