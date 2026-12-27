import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s29104 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026930675263766600) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 9150566950839874437184) (lf 125905692565637) (lf 125905692565637)) (node (lf 990904631520952460) (lf 1103489672657010736) (lf 990904631520952460) (lf 990904631520952460)) (lf 8121147495)) (node (node (lf 1269899) (lf 136350985551916) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 1035947768177016922) (lf 7449468971) (lf 7449468971)) (node (lf 14967005383) (lf 7305541231908302716936) (lf 14967005383) (lf 14967005383)) (lf 3244301)) (node (node (lf 1220741) (lf 1026932871938015284) (lf 1220741) (lf 1220741)) (node (lf 12953559213) (lf 1130507969470382092) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701915) (lf 96766955749396) (lf 69825498701915) (lf 69825498701915)) (lf 3244363)) (node (node (lf 990879889287708812) (lf 116561118134336) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 125907840311429) (lf 1130494776672829472) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076801099) (lf 118758665027626) (lf 61030076801099) (lf 61030076801099)) (lf 112159246352395))) (node (node (node (lf 1204363) (lf 116556688949259) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 1008916276150272072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 118759604838488) (lf 16040714439) (lf 16040714439)) (lf 1153058410315284696)) (node (node (lf 1187979) (lf 918828889097732140) (lf 1187979) (lf 1187979)) (node (lf 4362477615) (lf 137999716098084) (lf 4362477615) (lf 4362477615)) (node (lf 16711885013) (lf 7305631303900850290696) (lf 16711885013) (lf 16711885013)) (lf 3326231)) (node (node (lf 12282159251) (lf 1117015860944044084) (lf 12282159251) (lf 12282159251)) (node (lf 864796144030826654) (lf 1130500273425743892) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457315872) (lf 96767089967126) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277151)) (node (node (lf 10805829787) (lf 119860458373196) (lf 10805829787) (lf 10805829787)) (node (lf 127007486189767) (lf 1130494776941264932) (lf 127007486189767) (lf 127007486189767)) (node (lf 69826438324303) (lf 999910180299456586) (lf 69826438324303) (lf 69826438324303)) (lf 1105972))) (node (node (node (lf 4630814725) (lf 136348770959466) (lf 4630814725) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 981896877409255500) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698586323) (lf 1130522266879852612) (lf 14698586323) (lf 14698586323)) (lf 2105565)) (node (node (lf 1140957193) (lf 1008900882987483180) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 1130494775062216712) (lf 3557187603) (lf 3557187603)) (node (lf 51133398212635) (lf 891813890416492552) (lf 51133398212635) (lf 51133398212635)) (lf 3244331)) (node (node (lf 14564139157) (lf 8412580088802280210486) (lf 14564139157) (lf 14564139157)) (node (lf 9445602264933595545760) (lf 134702523662358) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181475939) (lf 999900283084193824) (lf 7181475939) (lf 7181475939)) (lf 3441003)) (node (node (lf 1297089473536073744) (lf 14630600794) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 119310502109321) (lf 1130496976098770982) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007715) (lf 111063962566726) (lf 1007715) (lf 1007715)) (lf 1026920779659116598))) (node (node (node (lf 1122439) (lf 7527091331768779194412) (lf 1122439) (lf 1122439)) (node (lf 103915460059277) (lf 9150566961834990714964) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974726246480931749908) (lf 1130534361910591562) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3187075)) (node (node (lf 1204243) (lf 14227767348) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 16442785800) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869909) (lf 82472767504396) (lf 6241869909) (lf 6241869909)) (lf 3211583)) (node (node (lf 10671579283) (lf 9150539923744552026166) (lf 10671579283) (lf 10671579283)) (node (lf 55530505183301) (lf 1103473178505953306) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099004218327990436) (lf 96768163708966) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506553)) (node (node (lf 11208532131) (lf 16644030584) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 1103478677137915946) (lf 927853687049044106) (lf 927853687049044106)) (lf 2056419) (lf 15435874315)))) (node (node (node (node (lf 286739) (lf 109960223506504) (lf 286739) (lf 286739)) (node (lf 125355399856260) (lf 1008911876761583680) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 1130514568956166192) (lf 7449731147) (lf 7449731147)) (lf 7986798647)) (node (node (lf 9887652990688889487364) (lf 8412580083304722071596) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 1026943867457142880) (lf 11879702699) (lf 11879702699)) (node (lf 999917878626533526) (lf 81372987424776) (lf 999917878626533526) (lf 999917878626533526)) (lf 3244303)) (node (node (lf 1237015) (lf 981901273039798324) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 1103500665357533196) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321423) (lf 111060607123476) (lf 15101321423) (lf 15101321423)) (lf 3490125)) (node (node (lf 990895282853150860) (lf 126456722931776) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8412670170696942895236) (lf 134702523744288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 109412288176133265261609002) (lf 7453367408067613327408) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 11543085063))) (node (node (node (lf 1597587) (lf 119855223881739) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 109959619362888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101173961) (lf 138004682702958) (lf 15101173961) (lf 15101173961)) (lf 2056315)) (node (node (lf 1695889) (lf 8265096202707324796972) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 1103458883646619656) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1843417) (lf 90169080578056) (lf 1843417) (lf 1843417)) (lf 3277083)) (node (node (lf 14563860629) (lf 8456585268) (lf 14563860629) (lf 14563860629)) (node (lf 175926223028272) (lf 1103500665894404116) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025179297) (lf 107762206408726) (lf 123710025179297) (lf 123710025179297)) (lf 3490145)) (node (node (lf 10671579287) (lf 13691076684) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 101166076616740) (lf 1646665) (lf 1646665)) (node (lf 16040911055) (lf 1071975470918910040) (lf 16040911055) (lf 16040911055)) (lf 123154362794036))) (node (node (node (lf 13221568645) (lf 819749693805723692) (lf 13221568645) (lf 13221568645)) (node (lf 95668988559498) (lf 1008918475173527628) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728707) (lf 1130534361507938372) (lf 1728707) (lf 1728707)) (lf 1810621)) (node (node (lf 3288473609) (lf 1035922479409578028) (lf 3288473609) (lf 3288473609)) (node (lf 29140480991253) (lf 134702523547656) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357961290) (lf 7453367386077380771848) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3522861)) (node (node (lf 14564139145) (lf 7822338321638029361206) (lf 14564139145) (lf 14564139145)) (node (lf 4765294659) (lf 1130511268676403222) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 118757993938976) (lf 15369789603) (lf 15369789603)) (lf 3285391)) (node (node (lf 12953329823) (lf 126458870415456) (lf 12953329823) (lf 12953329823)) (node (lf 50033081294923) (lf 138001058676774) (lf 50033081294923) (lf 50033081294923)) (node (lf 811059) (lf 118760812511306) (lf 811059) (lf 811059)) (lf 12886007872))) (node (node (node (lf 1122313) (lf 8486322023603420708908) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 9150593983432754987092) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406036) (lf 1103512765085892696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3252619)) (node (node (lf 1812127763) (lf 868404) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 1103464381473275916) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820749) (lf 7231916387398939181068) (lf 6241820749) (lf 6241820749)) (lf 3440961)) (node (node (lf 10805797013) (lf 981884782781349942) (lf 10805797013) (lf 10805797013)) (node (lf 97926681079912863791333380) (lf 1130500273828397082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65427854647335) (lf 107763280150566) (lf 65427854647335) (lf 65427854647335)) (lf 3375485)) (node (node (lf 11476983971) (lf 7822338327135587500096) (lf 11476983971) (lf 11476983971)) (node (lf 51132458688525) (lf 1130511270018580522) (lf 51132458688525) (lf 51132458688525)) (lf 1859763) (lf 16644104312)))) (node (node (node (node (lf 1106053) (lf 1035940073541779532) (lf 1106053) (lf 1106053)) (node (lf 3154436131) (lf 1116998269160849472) (lf 3154436131) (lf 3154436131)) (node (lf 1695947) (lf 16845766704) (lf 1695947) (lf 1695947)) (lf 2023655)) (node (node (lf 11611021453) (lf 8265042159511796252716) (lf 11611021453) (lf 11611021453)) (node (lf 11745452199) (lf 123153758896224) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568218308758) (lf 6272568599774962565128) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3178773)) (node (node (lf 1252030385236402182) (lf 1117009263874179124) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 11732417495893667069982) (lf 1130534357749841932) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008928926708908190) (lf 7010456384819777716246) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473749)) (node (node (lf 4228128799) (lf 116561655005256) (lf 4228128799) (lf 4228128799)) (node (lf 56630151028807) (lf 1130511269347491872) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315742797) (lf 999903583229689918) (lf 7315742797) (lf 7315742797)) (lf 954857688331354156))) (node (node (node (lf 872488965) (lf 123154363039840) (lf 872488965) (lf 872488965)) (node (lf 3288637449) (lf 8412670172889455689804) (lf 3288637449) (lf 3288637449)) (node (lf 1843401) (lf 1103500668712976446) (lf 1843401) (lf 1843401)) (lf 2056411)) (node (node (lf 1302663) (lf 9150539918246993887276) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 1103464381204840456) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272277) (lf 7453232278088559411208) (lf 15101272277) (lf 15101272277)) (lf 3277089)) (node (node (lf 12416376969) (lf 119858981978166) (lf 12416376969) (lf 12416376969)) (node (lf 106115691389105) (lf 1130488178931875862) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305049) (lf 972878684917268506) (lf 15101305049) (lf 15101305049)) (lf 3391845)) (node (node (lf 14966579351) (lf 123159530176596) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 1103489671851704356) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958065) (lf 111063425695806) (lf 1958065) (lf 1958065)) (lf 8456142859))) (node (node (node (lf 11074183301) (lf 918828887084269612) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 1035940071595622476) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 16443293766) (lf 1744981) (lf 1744981)) (lf 14093884496544902529086)) (node (node (lf 11879456909) (lf 12214255668) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461588500) (lf 1130511267736879112) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066907) (lf 7969885227341442498568) (lf 122610245066907) (lf 122610245066907)) (lf 3391797)) (node (node (lf 972878684649324680) (lf 918834386655871030) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13356277955) (lf 1130522263792844822) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418382426180) (lf 7305703376888051138596) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3359091)) (node (node (lf 1843361) (lf 15301689444) (lf 1843361) (lf 1843361)) (node (lf 58829979639883) (lf 1130512369261789222) (lf 58829979639883) (lf 58829979639883)) (lf 2056437) (lf 13691347020))) (node (node (node (lf 13490004101) (lf 109962706092076) (lf 13490004101) (lf 13490004101)) (node (lf 846773498580074636) (lf 1035944470984310868) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14967054547) (lf 1130534363252768862) (lf 14967054547) (lf 14967054547)) (lf 3318163)) (node (node (lf 14161240211) (lf 1026926274868150324) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 1130491476795719692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810651) (lf 12349177868) (lf 1810651) (lf 1810651)) (lf 3162439)) (node (node (lf 12684845205) (lf 9150593966940080570422) (lf 12684845205) (lf 12684845205)) (node (lf 125907840311491) (lf 1130512368456482842) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846502) (lf 130853024677926) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473789)) (node (node (lf 8338730055520019054755) (lf 9150503900445091135552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124504285601103884) (lf 1130522265135022122) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 958565) (lf 1032203)))) (node (node (node (node (lf 1597573) (lf 1008922873824018516) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 9150539933640156676168) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893198023) (lf 134703329247300) (lf 13893198023) (lf 13893198023)) (lf 1693419988264583256)) (node (node (lf 7527046280383705464964) (lf 8043699245025388494892) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 126452293779558) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865737) (lf 82472499068936) (lf 66526426865737) (lf 66526426865737)) (lf 3211543)) (node (node (lf 12282224791) (lf 119855223881780) (lf 12282224791) (lf 12282224791)) (node (lf 106115691372703) (lf 1103469879568367636) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018337) (lf 90170020102166) (lf 53332690018337) (lf 53332690018337)) (lf 3391835)) (node (node (lf 6375596059) (lf 13422641224) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 1130525562998865952) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315497005) (lf 972886383511928902) (lf 7315497005) (lf 7315497005)) (lf 94567328989228))) (node (node (node (lf 1409392645) (lf 125352782102539) (lf 1409392645) (lf 1409392645)) (node (lf 58827026571307) (lf 954875279644983372) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107603027) (lf 16845881406) (lf 6107603027) (lf 6107603027)) (lf 2105595)) (node (node (lf 1695903) (lf 981879285223211052) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 1130491476527284232) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 7231916385199915925512) (lf 1794139) (lf 1794139)) (lf 3408169)) (node (node (lf 12416458901) (lf 12214681654) (lf 12416458901) (lf 12416458901)) (node (lf 106115557171361) (lf 1103473178237517846) (lf 106115557171361) (lf 106115557171361)) (node (lf 17248821409) (lf 118757591285786) (lf 17248821409) (lf 17248821409)) (lf 3539301)) (node (node (lf 1297071879269629968) (lf 14228111444) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 13490512009) (lf 1130525563267301412) (lf 13490512009) (lf 13490512009)) (node (lf 1007735) (lf 8191327254005001420868) (lf 1007735) (lf 1007735)) (lf 900819990092513334))) (node (node (node (lf 73735) (lf 94565113954348) (lf 73735) (lf 73735)) (node (lf 11068532859376786243596) (lf 1117004866230616140) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48933972254741) (lf 1130522267282505802) (lf 48933972254741) (lf 48933972254741)) (lf 17249018049)) (node (node (lf 1187977) (lf 100064014286900) (lf 1187977) (lf 1187977)) (node (lf 34638307581975) (lf 1130514566271811592) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029609626) (lf 118756383326216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522869)) (node (node (lf 1270031589404983306) (lf 8265096208204882935862) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 13624729795) (lf 1130534358420930582) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382180388) (lf 108862657576996) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3408249)) (node (node (lf 1335331) (lf 136354877866086) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 1130525563401519142) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2056439) (lf 14630871130))) (node (node (node (lf 221195) (lf 123156845821996) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 9150593986731289870426) (lf 4228259887) (lf 4228259887)) (node (lf 14967054487) (lf 6124949611188743929864) (lf 14967054487) (lf 14967054487)) (lf 3178761)) (node (node (lf 1243039678052057092) (lf 1117002666804314164) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953526455) (lf 1103478675124649996) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 118756651761676) (lf 14832804045) (lf 14832804045)) (lf 3293511)) (node (node (lf 12684894349) (lf 1035927978309894198) (lf 12684894349) (lf 12684894349)) (node (lf 125908377215173) (lf 1130534358689366042) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870067985174806694) (lf 1071957877793341482) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3383707)) (node (node (lf 6778363941) (lf 9150539929242110165056) (lf 6778363941) (lf 6778363941)) (node (lf 112713566560397) (lf 1130534359763107882) (lf 112713566560397) (lf 112713566560397)) (lf 2007269) (lf 1116998269764829248))))) (node (node (node (node (node (lf 548869) (lf 1035937874518523976) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 981890280339488832) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695823) (lf 1130511270421233712) (lf 1695823) (lf 1695823)) (lf 8121147447)) (node (node (lf 1400971) (lf 11543756844) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 1035947769519194202) (lf 4228243495) (lf 4228243495)) (node (lf 14161600663) (lf 7453115184498247565320) (lf 14161600663) (lf 14161600663)) (lf 3260685)) (node (node (lf 1745045) (lf 112157300195380) (lf 1745045) (lf 1745045)) (node (lf 1581245) (lf 1130511268005314572) (lf 1581245) (lf 1581245)) (node (lf 69825498701903) (lf 12349243412) (lf 69825498701903) (lf 69825498701903)) (lf 3260747)) (node (node (lf 990895282853200020) (lf 119859653066816) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8412670172896167502018) (lf 1130496975696117792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076801067) (lf 972878686393663536) (lf 61030076801067) (lf 61030076801067)) (lf 116557292929035))) (node (node (node (lf 1335435) (lf 1008926172627337306) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 9150611991234194735176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 138003608961118) (lf 16040845519) (lf 16040845519)) (lf 1153058410315284664)) (node (node (lf 1187975) (lf 9150503889449974857772) (lf 1187975) (lf 1187975)) (node (lf 4362477613) (lf 137999850315814) (lf 4362477613) (lf 4362477613)) (node (lf 1777877) (lf 7453205256490795139080) (lf 1777877) (lf 1777877)) (lf 3162395)) (node (node (lf 10805764245) (lf 123153758814260) (lf 10805764245) (lf 10805764245)) (node (lf 105015575691422) (lf 134702523645972) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401323098144) (lf 999900282413105174) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3318163)) (node (node (lf 10805829783) (lf 123158993305676) (lf 10805829783) (lf 10805829783)) (node (lf 15503794375) (lf 1130496975964553252) (lf 15503794375) (lf 15503794375)) (node (lf 13503516619794991923246) (lf 13557497930) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1138740))) (node (node (node (lf 9463472261) (lf 8456585227) (lf 9463472261) (lf 9463472261)) (node (lf 783720904639398026) (lf 8412724216084984234060) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 1130525565414785092) (lf 14295916739) (lf 14295916739)) (lf 2105533)) (node (node (lf 2214731789) (lf 1026915280154820652) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 1103475376321282056) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905947) (lf 12349145096) (lf 52232909905947) (lf 52232909905947)) (lf 3309867)) (node (node (lf 12416458889) (lf 7822320307239519846454) (lf 12416458889) (lf 12416458889)) (node (lf 9445602264933595480224) (lf 138001058545686) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7181492323) (lf 12349341728) (lf 7181492323) (lf 7181492323)) (lf 3457387)) (node (node (lf 1319071) (lf 136354072559706) (lf 1319071) (lf 1319071)) (node (lf 14564270217) (lf 1103478676869480486) (lf 14564270217) (lf 14564270217)) (node (lf 1007699) (lf 8191327255104513048646) (lf 1007699) (lf 1007699)) (lf 1035927978913873974))) (node (node (node (lf 1237127) (lf 7822239236948668891180) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 981901275455766612) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307415701) (lf 1130525566756962392) (lf 119311307415701) (lf 119311307415701)) (lf 3195139)) (node (node (lf 1543675923) (lf 14630469684) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 16845438984) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869901) (lf 90169349013516) (lf 6241869901) (lf 6241869901)) (lf 3277119)) (node (node (lf 14698143899) (lf 954863185017077814) (lf 14698143899) (lf 14698143899)) (node (lf 55531042054213) (lf 1130494776270176282) (lf 55531042054213) (lf 55531042054213)) (node (lf 134155788124324) (lf 972878685722574886) (lf 134155788124324) (lf 134155788124324)) (lf 3539321)) (node (node (lf 11476967587) (lf 7822320312737077985344) (lf 11476967587) (lf 11476967587)) (node (lf 981897982156300426) (lf 1130500274902138922) (lf 981897982156300426) (lf 981897982156300426)) (lf 2056403) (lf 1106026)))) (node (node (node (node (lf 548883) (lf 109959619084299) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 9150593972437638709312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 1103500667773452336) (lf 6375989319) (lf 6375989319)) (lf 16712130791)) (node (node (lf 9887797105876965343236) (lf 8486367059599694495788) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702695) (lf 9150612004428334268512) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568621060246) (lf 5682272789415183171592) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3260687)) (node (node (lf 10256632915856606773254) (lf 1008922871206674484) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956079) (lf 1130525561656688652) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101321375) (lf 118757188632596) (lf 15101321375) (lf 15101321375)) (lf 3277139)) (node (node (lf 1302559) (lf 12885770304) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 138001058627616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 109412288167125515646877738) (lf 107763951239216) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 11543863340))) (node (node (node (lf 1597603) (lf 119856096591962) (lf 1597603) (lf 1597603)) (node (lf 3288653861) (lf 1117002667207360584) (lf 3288653861) (lf 3288653861)) (node (lf 1679561) (lf 1130511271360757822) (lf 1679561) (lf 1679561)) (lf 1040507)) (node (node (lf 1302667) (lf 8412670155297269645356) (lf 1302667) (lf 1302667)) (node (lf 106114751783085) (lf 1130480481410842632) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711885001) (lf 6494001586253917896712) (lf 16711885001) (lf 16711885001)) (lf 3178785)) (node (node (lf 10805764233) (lf 105565330604086) (lf 10805764233) (lf 10805764233)) (node (lf 175926223028256) (lf 1130525562193559572) (lf 175926223028256) (lf 175926223028256)) (node (lf 17248821471) (lf 108861718052886) (lf 17248821471) (lf 17248821471)) (lf 3514795)) (node (node (lf 12819095707) (lf 136353133035596) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 138001058660388) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911023) (lf 14899675230) (lf 16040911023) (lf 16040911023)) (lf 125353386082356))) (node (node (node (lf 10000375941) (lf 11543150636) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1026932872340865100) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 1130514570432561222) (lf 1728659) (lf 1728659)) (lf 1153058959936684220)) (node (node (lf 3288604689) (lf 1035922480751755308) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703204) (lf 138001058430984) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584825608357357961242) (lf 8191237149027105013768) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211569)) (node (node (lf 828750302433935496) (lf 8043699250522946633782) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 5033730115) (lf 1130512368188047382) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 7305658340891777351716) (lf 15504007363) (lf 15504007363)) (lf 3309935)) (node (node (lf 15100813471) (lf 15033253984) (lf 15100813471) (lf 15100813471)) (node (lf 58829174317131) (lf 1130507971215212582) (lf 58829174317131) (lf 58829174317131)) (node (lf 679987) (lf 130855440597066) (lf 679987) (lf 679987)) (lf 12885426187))) (node (node (node (lf 4899020805) (lf 819749697295401004) (lf 4899020805) (lf 4899020805)) (node (lf 846773498580123812) (lf 1008922873220038740) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9002984002601856041108) (lf 1130534362850115672) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260675)) (node (node (lf 10403094675) (lf 16643981364) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 1130485979237498892) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 96766418878476) (lf 15101305051) (lf 15101305051)) (lf 3522881)) (node (node (lf 10805797005) (lf 8412724203990356328502) (lf 10805797005) (lf 10805797005)) (node (lf 112713432342723) (lf 138001058578458) (lf 112713432342723) (lf 112713432342723)) (node (lf 13208400242012121219110) (lf 108862791794726) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391869)) (node (node (lf 12013854883) (lf 8043699256020504772672) (lf 12013854883) (lf 12013854883)) (node (lf 59928551710733) (lf 1130512369530224682) (lf 59928551710733) (lf 59928551710733)) (lf 1728691) (lf 16643981323)))) (node (node (node (node (lf 1138821) (lf 112159515033676) (lf 1138821) (lf 1138821)) (node (lf 3691307043) (lf 9150503904843137646664) (lf 3691307043) (lf 3691307043)) (node (lf 1695943) (lf 1130534360165761072) (lf 1695943) (lf 1695943)) (lf 16577781943)) (node (node (lf 11610988677) (lf 9150485875051465343020) (lf 11610988677) (lf 11610988677)) (node (lf 12819226795) (lf 1117015861346893920) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 7231799291609604079624) (lf 1777753) (lf 1777753)) (lf 3195157)) (node (node (lf 10256632915856606773254) (lf 116556688949300) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732696719620923834398) (lf 1103464382010146836) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1843297) (lf 8191048005539336503318) (lf 1843297) (lf 1843297)) (lf 3490133)) (node (node (lf 6375612447) (lf 119860189937736) (lf 6375612447) (lf 6375612447)) (node (lf 12027628456416746422278) (lf 1130512368859136032) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315742765) (lf 12752191550) (lf 7315742765) (lf 7315742765)) (lf 981879286095626284))) (node (node (node (lf 1409359877) (lf 123153758814219) (lf 1409359877) (lf 1409359877)) (node (lf 162730942447652) (lf 8486457149184428113996) (lf 162730942447652) (lf 162730942447652)) (node (lf 1646737) (lf 1130522266477199422) (lf 1646737) (lf 1646737)) (lf 1007725)) (node (node (lf 1433735) (lf 954857687458938924) (lf 1433735) (lf 1433735)) (node (lf 12953460909) (lf 1130485978969063432) (lf 12953460909) (lf 12953460909)) (node (lf 136903762026697) (lf 91268592222216) (lf 136903762026697) (lf 136903762026697)) (lf 3227943)) (node (node (lf 14563860617) (lf 123157516910646) (lf 14563860617) (lf 14563860617)) (node (lf 106115691389089) (lf 1103469879702585366) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101304993) (lf 999900282681540634) (lf 15101304993) (lf 15101304993)) (lf 3424613)) (node (node (lf 14966841503) (lf 125358553464916) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 1103490771363348516) (lf 13490512069) (lf 13490512069)) (node (lf 2105521) (lf 118760007204926) (lf 2105521) (lf 2105521)) (lf 12214255623))) (node (node (node (lf 13221666949) (lf 954857684640104492) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 1035940072937799756) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972369429) (lf 16845946950) (lf 48933972369429) (lf 48933972369429)) (lf 14093884496544902398014)) (node (node (lf 1187981) (lf 954863182198259764) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 1103490769484300296) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 8191246156226359771144) (lf 122610245001371) (lf 122610245001371)) (lf 3424565)) (node (node (lf 972878685320429704) (lf 9150503894947532996662) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 13624713411) (lf 1130525562327777302) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382426148) (lf 96768029491236) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391859)) (node (node (lf 12953329809) (lf 136354743648356) (lf 12953329809) (lf 12953329809)) (node (lf 58829979607107) (lf 1130514568285077542) (lf 58829979607107) (lf 58829979607107)) (lf 2007267) (lf 14228217940))) (node (node (node (lf 900799099506311300) (lf 112161729380396) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 116556689129556) (lf 1433647) (lf 1433647)) (node (lf 14564352199) (lf 16443621486) (lf 14564352199) (lf 14564352199)) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 918844280247222324) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1130493675819008012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 1071957875780075532) (lf 15101305045) (lf 15101305045)) (lf 3211591)) (node (node (lf 12684845197) (lf 1008906380545622070) (lf 12684845197) (lf 12684845197)) (node (lf 125908377182403) (lf 1130514567479771162) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071983720075411622) (lf 972878685991010346) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506557)) (node (node (lf 1351717) (lf 8043735284817523802176) (lf 1351717) (lf 1351717)) (node (lf 13758980293) (lf 1130525563669954602) (lf 13758980293) (lf 13758980293)) (lf 958549) (lf 1138814)))) (node (node (node (node (lf 1204359) (lf 1035944471588290644) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 954873080621727816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 138001998348358) (lf 14966972619) (lf 14966972619)) (lf 206716307161204)) (node (node (lf 385041) (lf 8265060173910305767468) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 136347898544234) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769417) (lf 7305604282303086018568) (lf 66526963769417) (lf 66526963769417)) (lf 3227927)) (node (node (lf 1302679) (lf 1026943867054456884) (lf 1302679) (lf 1302679)) (node (lf 105565935550638) (lf 1103473178103300116) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332555800609) (lf 7305658333195195957270) (lf 53332555800609) (lf 53332555800609)) (lf 3440987)) (node (node (lf 4228112407) (lf 136352864600136) (lf 4228112407) (lf 4228112407)) (node (lf 13490512067) (lf 16442982432) (lf 13490512067) (lf 13490512067)) (node (lf 1957999) (lf 999907981276201030) (lf 1957999) (lf 1957999)) (lf 1116987274648551468))) (node (node (node (lf 2483134469) (lf 1117019160485757030) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 8265123241897275113548) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5704933395) (lf 1130534361105285182) (lf 5704933395) (lf 5704933395)) (lf 2056413)) (node (node (lf 1695919) (lf 8412724198492798189612) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 1103472077786349576) (lf 1466419) (lf 1466419)) (node (lf 52233044189259) (lf 7305703361494888349704) (lf 52233044189259) (lf 52233044189259)) (lf 3457321)) (node (node (lf 14563942549) (lf 136351656640566) (lf 14563942549) (lf 14563942549)) (node (lf 106115288670369) (lf 1130494776001740822) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005191840) (lf 90170691190816) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3457383)) (node (node (lf 1297089471455674384) (lf 123159932829786) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 119310502125705) (lf 16443015204) (lf 119310502125705) (lf 119310502125705)) (node (lf 974947) (lf 118760409858116) (lf 974947) (lf 974947)) (lf 918834388602028086))) (node (node (node (lf 188423) (lf 1116987273641361452) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 8265123246295321624660) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632900) (lf 1130525565817438282) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2105569)) (node (node (lf 11879587985) (lf 12885426228) (lf 11879587985) (lf 11879587985)) (node (lf 65425170161703) (lf 1103500665089097736) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224362949183415074970) (lf 122054918258696) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359031)) (node (node (lf 10404368998033136959498) (lf 8412670160794827784246) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235375299) (lf 1103469879971020826) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 118758262374436) (lf 125909316706469) (lf 125909316706469)) (lf 3424633)) (node (node (lf 2617548835) (lf 15436071014) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 16443031590) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023651) (lf 15033491552))) (node (node (node (lf 352267) (lf 125355869110316) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 1008926171754922074) (lf 7449485359) (lf 7449485359)) (node (lf 16577667271) (lf 6272523563778688778248) (lf 16577667271) (lf 16577667271)) (lf 3227913)) (node (node (lf 1220755) (lf 954875276826345524) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 1130500272888872972) (lf 16711622839) (lf 16711622839)) (node (lf 1810645) (lf 82473304375316) (lf 1810645) (lf 1810645)) (lf 3342663)) (node (node (lf 14832377997) (lf 100064014712886) (lf 14832377997) (lf 14832377997)) (node (lf 125907571875973) (lf 1103472079396962336) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030211084363) (lf 104465013653546) (lf 61030211084363) (lf 61030211084363)) (lf 3408255)) (node (node (lf 6778429477) (lf 954868682575216704) (lf 6778429477) (lf 6778429477)) (node (lf 14832738501) (lf 138001058758704) (lf 14832738501) (lf 14832738501)) (lf 2007253) (lf 918844284206678088))))) (node (node (node (node (node (lf 548871) (lf 109960223342664) (lf 548871) (lf 548871)) (node (lf 125355869642914) (lf 8412724209487914467392) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 1103490772168654896) (lf 5302214727) (lf 5302214727)) (lf 8523800679)) (node (node (lf 1663115) (lf 7527136367765052981292) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 119855224012890) (lf 7449468967) (lf 7449468967)) (node (lf 14966907031) (lf 8190984947447971807240) (lf 14966907031) (lf 14966907031)) (lf 3162383)) (node (node (lf 14295408773) (lf 1117004865827602484) (lf 14295408773) (lf 14295408773)) (node (lf 1548461) (lf 1130512367516958732) (lf 1548461) (lf 1548461)) (node (lf 12913288357382577569822) (lf 107762072190996) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3293515)) (node (node (lf 990895282853200012) (lf 123158187999296) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 7822338331541218279556) (lf 1103478676466827296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076604459) (lf 999900284157935664) (lf 61030076604459) (lf 61030076604459)) (lf 123154362793995))) (node (node (node (lf 1597579) (lf 1035947770123173978) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 1026930674659786824) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695949) (lf 2007224) (lf 1695949) (lf 1695949)) (lf 9445854497302812229816)) (node (node (lf 1302673) (lf 918828890439909420) (lf 1302673) (lf 1302673)) (node (lf 3288702993) (lf 138000521404464) (lf 3288702993) (lf 3288702993)) (node (lf 15101272265) (lf 87970057289736) (lf 15101272265) (lf 15101272265)) (lf 3195163)) (node (node (lf 10134659209) (lf 1117018059967332404) (lf 10134659209) (lf 10134659209)) (node (lf 1581121) (lf 1130507970007253012) (lf 1581121) (lf 1581121)) (node (lf 15101321437) (lf 12349259798) (lf 15101321437) (lf 15101321437)) (lf 3408225)) (node (node (lf 12819112095) (lf 125358016593996) (lf 12819112095) (lf 12819112095)) (node (lf 15503843527) (lf 1130500274499485732) (lf 15503843527) (lf 15503843527)) (node (lf 13503584176538449985582) (lf 999917876880851032) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 109960223064116))) (node (node (node (lf 10000343173) (lf 136348502573176) (lf 10000343173) (lf 10000343173)) (node (lf 95669055742090) (lf 1008918473831350348) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916691) (lf 16443277380) (lf 14295916691) (lf 14295916691)) (lf 2007261)) (node (node (lf 3288473613) (lf 9150611975841031946284) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1130496974085505032) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 7305766411889671651336) (lf 52232909840411) (lf 52232909840411)) (lf 3326251)) (node (node (lf 14563942537) (lf 8265042165009354391606) (lf 14563942537) (lf 14563942537)) (node (lf 9445602263833815416992) (lf 1130507970141470742) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504023779) (lf 107762877497376) (lf 15504023779) (lf 15504023779)) (lf 3506539)) (node (node (lf 12953329823) (lf 14630764634) (lf 12953329823) (lf 12953329823)) (node (lf 972888033719779464) (lf 1130500274633703462) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007667) (lf 118760544075846) (lf 1007667) (lf 1007667)) (lf 1116992772206690358))) (node (node (node (lf 1368199) (lf 8264961094718503436332) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 8412724220483030745172) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330671253) (lf 16443441240) (lf 121510330671253) (lf 121510330671253)) (lf 3219847)) (node (node (lf 1812111379) (lf 15033172020) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 1103512759717183496) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 7305658327697637818380) (lf 6510321749) (lf 6510321749)) (lf 3350935)) (node (node (lf 14698111123) (lf 981884781439172662) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 1130496975293464602) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 999900283486847014) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 12013838499) (lf 8265042170506912530496) (lf 12013838499) (lf 12013838499)) (node (lf 981897982089117834) (lf 138001058709546) (lf 981897982089117834) (lf 981897982089117834)) (lf 2056371) (lf 868363)))) (node (node (node (node (lf 548899) (lf 981896878281670732) (lf 548899) (lf 548899)) (node (lf 125355869642884) (lf 1026926275271098432) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 1130525564072607792) (lf 7449731143) (lf 7449731143)) (lf 2040055)) (node (node (lf 81000834017446539126980612) (lf 864785693569187884) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 1026943868799320160) (lf 12819243183) (lf 12819243183)) (node (lf 1108004269683425430) (lf 5903633718300100444168) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3293455)) (node (node (lf 1252017190627065862) (lf 1026937269984591924) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 69823350956063) (lf 16442818572) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967070927) (lf 122055723565076) (lf 14967070927) (lf 14967070927)) (lf 3375445)) (node (node (lf 2214846491) (lf 136352327729216) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172896167501956) (lf 1103486373048336416) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 109412288176132714901618730) (lf 108863462883376) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 900814492534374444))) (node (node (node (lf 7158066364012550996100) (lf 1035951068658057312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 8043735291414593568844) (lf 2617548809) (lf 2617548809)) (node (lf 1843405) (lf 1130512370872401982) (lf 1843405) (lf 1843405)) (lf 1007723)) (node (node (lf 1433739) (lf 8486457131592242069548) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 1103463281693196296) (lf 11879702701) (lf 11879702701)) (node (lf 1777865) (lf 7231871349203642138632) (lf 1777865) (lf 1777865)) (lf 3211553)) (node (node (lf 12416458903) (lf 112162400469046) (lf 12416458903) (lf 12416458903)) (node (lf 175926222913568) (lf 16442884116) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321377) (lf 118757322850326) (lf 15101321377) (lf 15101321377)) (lf 3539297)) (node (node (lf 14966579355) (lf 13691240524) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 1103486373316771876) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407076245678) (lf 1071978769453793374) (lf 131407076245678) (lf 131407076245678)) (lf 126452897726516))) (node (node (node (lf 11074117765) (lf 864785690750517292) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 9150611993433217990732) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 1103500669249847366) (lf 14698569923) (lf 14698569923)) (lf 69826438225983)) (node (node (lf 9731940489) (lf 1116987273641803820) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703188) (lf 1130507969201946632) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825608357357895706) (lf 107761266884616) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3309873)) (node (node (lf 972865490509791368) (lf 8265060179407863906358) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 5570601027) (lf 1130514567211335702) (lf 5570601027) (lf 5570601027)) (node (lf 15504007331) (lf 91270471270436) (lf 15504007331) (lf 15504007331)) (lf 3342703)) (node (node (lf 1319057) (lf 136354475212896) (lf 1319057) (lf 1319057)) (node (lf 50032947060803) (lf 1103489671985922086) (lf 50032947060803) (lf 50032947060803)) (node (lf 111830139851395718072385586) (lf 122060286967896) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 12886040640))) (node (node (node (lf 4899086345) (lf 819749698637578284) (lf 4899086345) (lf 4899086345)) (node (lf 846773498580123788) (lf 9150611997831264501844) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9003002017000365523092) (lf 16443490398) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3285391)) (node (node (lf 12013707411) (lf 1032244) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1130488178260787212) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 972878683977744396) (lf 14832853205) (lf 14832853205)) (lf 3547567)) (node (node (lf 12684894363) (lf 8486511180285328752694) (lf 12684894363) (lf 12684894363)) (node (lf 125907571876035) (lf 1130507970409906202) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 111061815083046) (lf 131407143297191) (lf 131407143297191)) (lf 3416479)) (node (node (lf 15235080355) (lf 8412634137495366893632) (lf 15235080355) (lf 15235080355)) (node (lf 51132458639373) (lf 1130514568553513002) (lf 51132458639373) (lf 51132458639373)) (lf 9224480056518695862450) (lf 16644137080)))) (node (node (node (node (lf 1204357) (lf 1117004866834595916) (lf 1204357) (lf 1204357)) (node (lf 3691372583) (lf 918844283602698312) (lf 3691372583) (lf 3691372583)) (node (lf 1827023) (lf 134702926594110) (lf 1827023) (lf 1827023)) (lf 2023607)) (node (node (lf 13758472325) (lf 900814491930394668) (lf 13758472325) (lf 13758472325)) (node (lf 16040452267) (lf 1117018059967381604) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332425) (lf 7305586267904576503816) (lf 53332287332425) (lf 53332287332425)) (lf 3227925)) (node (node (lf 12282159251) (lf 1008926169741606964) (lf 12282159251) (lf 12282159251)) (node (lf 11732696719070564040734) (lf 1130485979774369812) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690051161) (lf 87970996813846) (lf 53332690051161) (lf 53332690051161)) (lf 3539285)) (node (node (lf 2080595991) (lf 123158724870216) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 1130514567882424352) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 999906881764573252) (lf 7315693645) (lf 7315693645)) (lf 1008900883859898412))) (node (node (node (lf 2483101701) (lf 1035953267681312868) (lf 2483101701) (lf 2483101701)) (node (lf 162730271342600) (lf 954875278302806092) (lf 162730271342600) (lf 162730271342600)) (node (lf 1008919579920498832) (lf 1130525565012131902) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 893021)) (node (node (lf 1695879) (lf 8265123224305089069100) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 1130488177992351752) (lf 11879686289) (lf 11879686289)) (node (lf 15101272265) (lf 7305676339897124077576) (lf 15101272265) (lf 15101272265)) (lf 3260711)) (node (node (lf 14564139159) (lf 125356540198966) (lf 14564139159) (lf 14564139159)) (node (lf 106115691323553) (lf 1130491477466808342) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248821465) (lf 12349292570) (lf 17248821465) (lf 17248821465)) (lf 3457381)) (node (node (lf 8191210140627843104918) (lf 14227947604) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 110514274869385) (lf 1130514568150859812) (lf 110514274869385) (lf 110514274869385)) (node (lf 17181819056) (lf 108864805060676) (lf 17181819056) (lf 17181819056)) (lf 12214919222))) (node (node (node (lf 13221798021) (lf 981879282806980652) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1117004865827848268) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 1130534361642156102) (lf 51132995625029) (lf 51132995625029)) (lf 2105593)) (node (node (lf 10805715081) (lf 1008906378532012084) (lf 10805715081) (lf 10805715081)) (node (lf 34638307680295) (lf 1130512367248523272) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029675210) (lf 108860778528776) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473717)) (node (node (lf 972878685320413320) (lf 918834387998048310) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 14161584323) (lf 16442900502) (lf 14161584323) (lf 14161584323)) (node (lf 13134604253569890156580) (lf 12349374500) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3252619)) (node (node (lf 15100813457) (lf 15301853284) (lf 15100813457) (lf 15100813457)) (node (lf 99739700883462732043010058) (lf 1103500667102363686) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007251) (lf 14630838362))) (node (node (node (lf 1138699) (lf 116559775957036) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 1117009264277127252) (lf 3288719403) (lf 3288719403)) (node (lf 14967054535) (lf 16846274670) (lf 14967054535) (lf 14967054535)) (lf 3514795)) (node (node (lf 1220629) (lf 954873077803057204) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1130494775330652172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305037) (lf 107761535320076) (lf 15101305037) (lf 15101305037)) (lf 3227975)) (node (node (lf 10805747853) (lf 1026920777712959542) (lf 10805747853) (lf 10805747853)) (node (lf 117111747322053) (lf 1130525562596212762) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108012517094375590) (lf 999900283755282474) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539325)) (node (node (lf 55528894275619) (lf 8265096213702441074752) (lf 55528894275619) (lf 55528894275619)) (node (lf 14832738507) (lf 16443064362) (lf 14832738507) (lf 14832738507)) (lf 958517) (lf 900825487650652224)))) (node (node (node (node (lf 1335431) (lf 1117009264881107028) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 981894678385999944) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 138002266783818) (lf 16040714443) (lf 16040714443)) (lf 1693419988264583256)) (node (node (lf 647185) (lf 8412634126500250615852) (lf 647185) (lf 647185)) (node (lf 8781505959783715651750) (lf 137998776573974) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101272277) (lf 7453178234893030866952) (lf 15101272277) (lf 15101272277)) (lf 3277079)) (node (node (lf 1499287) (lf 1035951066443415604) (lf 1499287) (lf 1499287)) (node (lf 105565935550622) (lf 1130494775867523092) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401457348696) (lf 91269531746326) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490139)) (node (node (lf 6375596055) (lf 13422805064) (lf 6375596055) (lf 6375596055)) (node (lf 127007083520195) (lf 16845635616) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438324327) (lf 13289062470) (lf 69826438324327) (lf 69826438324327)) (lf 94566456066059))) (node (node (node (lf 2483200005) (lf 126452897923174) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 981896876067078220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470404363979179180050) (lf 1130514570298343492) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 2056381)) (node (node (lf 7600842271574581133446) (lf 1008900881645305900) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 1130493675550572552) (lf 3691421747) (lf 3691421747)) (node (lf 52233044189211) (lf 7453277314084833198088) (lf 52233044189211) (lf 52233044189211)) (lf 3162411)) (node (node (lf 12416360585) (lf 12214845494) (lf 12416360585) (lf 12416360585)) (node (lf 141300197695665) (lf 1130496975025029142) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 91270202834976) (lf 1859683) (lf 1859683)) (lf 3359083)) (node (node (lf 10625756967207516225552) (lf 125358956118106) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14564270277) (lf 16845668388) (lf 14564270277) (lf 14564270277)) (node (lf 974931) (lf 122058944790596) (lf 974931) (lf 974931)) (lf 954863185621057590))) (node (node (node (lf 319495) (lf 94566456131628) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 8486484175180238897236) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400632852) (lf 16443326538) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2105537)) (node (node (lf 1319057) (lf 13422362676) (lf 1319057) (lf 1319057)) (node (lf 65425170161687) (lf 1130522262853320712) (lf 65425170161687) (lf 65425170161687)) (node (lf 1810525) (lf 130851011411976) (lf 1810525) (lf 1810525)) (lf 3424567)) (node (node (lf 1270064574955216906) (lf 8486457137089800208438) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 1613893) (lf 1130491477735243802) (lf 1613893) (lf 1613893)) (node (lf 134155788370116) (lf 130852890460196) (lf 134155788370116) (lf 134155788370116)) (lf 3449251)) (node (node (lf 2885984291) (lf 16643981418) (lf 2885984291) (lf 2885984291)) (node (lf 120410416455883) (lf 16845684774) (lf 120410416455883) (lf 120410416455883)) (lf 2023635) (lf 15033524320))) (node (node (node (lf 614411) (lf 126455380754476) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 1026940568922259546) (lf 3154468903) (lf 3154468903)) (node (lf 14564253847) (lf 6493884492663606050824) (lf 14564253847) (lf 14564253847)) (lf 3178765)) (node (node (lf 14295408787) (lf 981896874993221684) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 134702523580428) (lf 16711688377) (lf 16711688377)) (node (lf 1810637) (lf 91269397528596) (lf 1810637) (lf 1810637)) (lf 3162443)) (node (node (lf 14832279693) (lf 109964048269376) (lf 14832279693) (lf 14832279693)) (node (lf 125908377247941) (lf 1130493677161185312) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030211084331) (lf 107763548586026) (lf 61030211084331) (lf 61030211084331)) (lf 3441023)) (node (node (lf 55528894341157) (lf 8412697187890150195264) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758931085) (lf 1103486374122078256) (lf 13758931085) (lf 13758931085)) (lf 2023543) (lf 954873081225707592))))) (node (node (node (node (node (lf 155659) (lf 1117002667811340360) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 8486511185782886891584) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 1130512369932877872) (lf 6375989323) (lf 6375989323)) (lf 8523800631)) (node (node (lf 1155085) (lf 8043645201829859950636) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 1117012562812010586) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568621060294) (lf 76974940848136) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3211535)) (node (node (lf 14295408773) (lf 112158642372660) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 1130514566540247052) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 108861583835156) (lf 15101321435) (lf 15101321435)) (lf 3457357)) (node (node (lf 990895282450497676) (lf 125357211287616) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8412634141899923931268) (lf 1130500274231050272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133265261609034) (lf 12349472816) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 819749699509993516))) (node (node (node (lf 1335443) (lf 119856096428122) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 1035937873914544200) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695945) (lf 2056376) (lf 1695945) (lf 1695945)) (lf 1153058410180837560)) (node (node (lf 1433745) (lf 8043735273822407524396) (lf 1433745) (lf 1433745)) (node (lf 4362477585) (lf 138002266234954) (lf 4362477585) (lf 4362477585)) (node (lf 16711950553) (lf 7453223270889304653832) (lf 16711950553) (lf 16711950553)) (lf 3244315)) (node (node (lf 12416376981) (lf 125352782102580) (lf 12416376981) (lf 12416376981)) (node (lf 35738356162593) (lf 1130514567077117972) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321433) (lf 8191210135125922136086) (lf 15101321433) (lf 15101321433)) (lf 3440993)) (node (node (lf 14966595743) (lf 126457528238156) (lf 14966595743) (lf 14966595743)) (node (lf 8486430125394151096454) (lf 134702523777060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503584176538181550126) (lf 14497022040) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 112159246352436))) (node (node (node (lf 11074084997) (lf 136348771008632) (lf 11074084997) (lf 11074084997)) (node (lf 94569476931722) (lf 9150593979034708475980) (lf 94569476931722) (lf 94569476931722)) (node (lf 1794259) (lf 16845930564) (lf 1794259) (lf 1794259)) (lf 2007229)) (node (node (lf 2214731785) (lf 1026915281496997932) (lf 2214731785) (lf 2214731785)) (node (lf 100067571941522) (lf 1130500272620437512) (lf 100067571941522) (lf 100067571941522)) (node (lf 50033349713947) (lf 7305793433487435923464) (lf 50033349713947) (lf 50033349713947)) (lf 3391789)) (node (node (lf 14564139169) (lf 9150485880549023481910) (lf 14564139169) (lf 14564139169)) (node (lf 1597507) (lf 1103489670912180246) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 108862389141536) (lf 15369789635) (lf 15369789635)) (lf 3244399)) (node (node (lf 15100813471) (lf 125359358771296) (lf 15100813471) (lf 15100813471)) (node (lf 1663051) (lf 134702523793446) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 122059079008326) (lf 811091) (lf 811091)) (lf 12885426183))) (node (node (node (lf 1630343) (lf 8412535047308448284716) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 1008922871877861460) (lf 103915728511117) (lf 103915728511117)) (node (lf 9003002018649834406084) (lf 16846094424) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227907)) (node (node (lf 5570207763) (lf 15301640244) (lf 5570207763) (lf 5570207763)) (node (lf 105015777091751) (lf 1130534357481406472) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321741) (lf 91268860657676) (lf 6510321741) (lf 6510321741)) (lf 3408193)) (node (node (lf 981871590588432522) (lf 9150566945342316298294) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926090784102505085681668) (lf 1103478676064174106) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 12349390886) (lf 61029808136231) (lf 61029808136231)) (lf 3219847)) (node (node (lf 15235063971) (lf 9150485886046581620800) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 1130507971483648042) (lf 1679437) (lf 1679437)) (lf 1859795) (lf 1138794)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008918476045942860) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1035933475868033088) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 16443113520) (lf 7449862223) (lf 7449862223)) (lf 16712130743)) (node (node (lf 9887797121270329483274) (lf 7822320301741961707564) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16040468655) (lf 1035951068054077536) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568620961942) (lf 6124994647185017716744) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3326223)) (node (node (lf 1252030384766599174) (lf 1035944469373550644) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 69823216672815) (lf 16845471756) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967070879) (lf 130851816718356) (lf 14967070879) (lf 14967070879)) (lf 3391829)) (node (node (lf 2214846487) (lf 12885934144) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 1130507970812559392) (lf 1630279) (lf 1630279)) (node (lf 7315742821) (lf 118759067680816) (lf 7315742821) (lf 7315742821)) (lf 918828891312324652))) (node (node (node (lf 1089541) (lf 1117015861950873696) (lf 1089541) (lf 1089541)) (node (lf 3288653833) (lf 8265096220299510841420) (lf 3288653833) (lf 3288653833)) (node (lf 1679505) (lf 1130514569895690302) (lf 1679505) (lf 1679505)) (lf 1007707)) (node (node (lf 1695883) (lf 954857686116761644) (lf 1695883) (lf 1695883)) (node (lf 12953460911) (lf 1130484879457419272) (lf 12953460911) (lf 12953460911)) (node (lf 2040025) (lf 7305658325498614562824) (lf 2040025) (lf 2040025)) (lf 3244321)) (node (node (lf 14563942551) (lf 116560447045686) (lf 14563942551) (lf 14563942551)) (node (lf 106115691421881) (lf 16845537300) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345490593) (lf 122055857782806) (lf 141302345490593) (lf 141302345490593)) (lf 3375461)) (node (node (lf 12819095703) (lf 119860995244116) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964745) (lf 1130507971080994852) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105583) (lf 15973417070) (lf 2105583) (lf 2105583)) (lf 136348502523956))) (node (node (node (lf 13221601413) (lf 900814488306352172) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1026932873683042380) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 1130525565549002822) (lf 14698569875) (lf 14698569875)) (lf 14093884496544902529118)) (node (node (lf 10805715085) (lf 94566456573996) (lf 10805715085) (lf 10805715085)) (node (lf 11363716796102272647188) (lf 1103489669972656136) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584816600607743361050) (lf 7453376393276635529224) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3375413)) (node (node (lf 972878685320429716) (lf 8412634131997808754742) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 5033746499) (lf 1103500666028621846) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 7231916400593078714404) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 1581217) (lf 15033417824) (lf 1581217) (lf 1581217)) (node (lf 58829979623499) (lf 1130511269750145062) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 130856380121176) (lf 2023669) (lf 2023669)) (lf 13422878792))) (node (node (node (lf 9740205138888510980100) (lf 105564659515436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846771849111306380) (lf 1026937271729553492) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834291348) (lf 16846143582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293443)) (node (node (lf 10403111059) (lf 918839882200645684) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 1103469879031496716) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853197) (lf 999900281742016524) (lf 14832853197) (lf 14832853197)) (lf 3178821)) (node (node (lf 10403094669) (lf 1008906379203444790) (lf 10403094669) (lf 10403094669)) (node (lf 117111747289283) (lf 1130511268944838682) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846534) (lf 118758396592166) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3441021)) (node (node (lf 15235113123) (lf 918839884214009920) (lf 15235113123) (lf 15235113123)) (node (lf 12249124504285601153092) (lf 1103500667370799146) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 991349) (lf 1106046)))) (node (node (node (node (lf 1335429) (lf 112158642372619) (lf 1335429) (lf 1335429)) (node (lf 6912663591) (lf 954873079279550536) (lf 6912663591) (lf 6912663591)) (node (lf 1958095) (lf 138001461477438) (lf 1958095) (lf 1958095)) (lf 2039929)) (node (node (lf 13758734477) (lf 7822338316140471222316) (lf 13758734477) (lf 13758734477)) (node (lf 12819226791) (lf 125352782151780) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769429) (lf 7453160220494521352200) (lf 66526963769429) (lf 66526963769429)) (lf 3162391)) (node (node (lf 1237139) (lf 119853881704500) (lf 1237139) (lf 1237139)) (node (lf 106115691372719) (lf 1103466581033435156) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690051105) (lf 6125057705276382412822) (lf 53332690051105) (lf 53332690051105)) (lf 3359067)) (node (node (lf 4228112411) (lf 125357748158536) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106405347334) (lf 1103500666699710496) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315693613) (lf 13154844740) (lf 7315693613) (lf 7315693613)) (lf 1035922481624170540))) (node (node (node (lf 4630585349) (lf 1117018060974129252) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 9150539935839179931724) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 16443228222) (lf 1728595) (lf 1728595)) (lf 1711434936395595868)) (node (node (lf 1433759) (lf 981879283881033772) (lf 1433759) (lf 1433759)) (node (lf 12953460881) (lf 1103469878763061256) (lf 12953460881) (lf 12953460881)) (node (lf 16711950553) (lf 7453250292487068925960) (lf 16711950553) (lf 16711950553)) (lf 3309863)) (node (node (lf 10805747849) (lf 126456051843126) (lf 10805747849) (lf 10805747849)) (node (lf 106115557171377) (lf 1130493676490096662) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101272225) (lf 8191210137324945391642) (lf 15101272225) (lf 15101272225)) (lf 3506533)) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 1103500666968145956) (lf 14564270279) (lf 14564270279)) (node (lf 958547) (lf 111063828348996) (lf 958547) (lf 958547)) (lf 12214951990))) (node (node (node (lf 1105927) (lf 1008900880973856812) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786292772) (lf 112158642618444) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51133264076869) (lf 1103500669518282826) (lf 51133264076869) (lf 51133264076869)) (lf 17249018081)) (node (node (lf 11879456905) (lf 1026920777309929524) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680279) (lf 1103492968507588616) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956933029675162) (lf 111059801817096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3506485)) (node (node (lf 1269787) (lf 8043735279319965663286) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 16845553686) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076771388835266596) (lf 107763145932836) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375481)) (node (node (lf 15101075617) (lf 15435907174) (lf 15101075617) (lf 15101075617)) (node (lf 99740291179273090748661770) (lf 1130522264866586662) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007219) (lf 14630469643))) (node (node (node (lf 106507) (lf 119858310889516) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1008926170412744794) (lf 3288719399) (lf 3288719399)) (node (lf 16577716441) (lf 5534653800828964536328) (lf 16577716441) (lf 16577716441)) (lf 3547567)) (node (node (lf 46732801122309) (lf 1008916274136809524) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653868811560468630) (lf 1130496974353940492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843421) (lf 108861046964236) (lf 1843421) (lf 1843421)) (lf 3260743)) (node (node (lf 12684894357) (lf 1026920779055136822) (lf 12684894357) (lf 12684894357)) (node (lf 125907840344261) (lf 16845586458) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720617126) (lf 12349423658) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359103)) (node (node (lf 3557138469) (lf 8412670166292385923136) (lf 3557138469) (lf 3557138469)) (node (lf 13758980237) (lf 16845717546) (lf 13758980237) (lf 13758980237)) (lf 2040053) (lf 954868683179196480)))) (node (node (node (node (lf 1597575) (lf 116557293273172) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 1008916274808094792) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972615) (lf 134704671424600) (lf 14966972615) (lf 14966972615)) (lf 206716307144792)) (node (node (lf 81605370723245044590002182) (lf 8486421102795223040044) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 137999045009434) (lf 1450033) (lf 1450033)) (node (lf 14564368585) (lf 84671522357256) (lf 14564368585) (lf 14564368585)) (lf 3293463)) (node (node (lf 10671546515) (lf 123152416636980) (lf 10671546515) (lf 10671546515)) (node (lf 105565935485086) (lf 1103478675661520916) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401457348640) (lf 7231916392896497319958) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3244383)) (node (node (lf 6375858207) (lf 116561923440716) (lf 6375858207) (lf 6375858207)) (node (lf 13893181639) (lf 1130534359092019232) (lf 13893181639) (lf 13893181639)) (node (lf 61030076833871) (lf 972888582535184458) (lf 61030076833871) (lf 61030076833871)) (lf 94567329153068))) (node (node (node (lf 4630683653) (lf 126452293746699) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783114616842) (lf 9150566957436944203852) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1745107) (lf 1103500669115629636) (lf 1745107) (lf 1745107)) (lf 2105589)) (node (node (lf 1187857) (lf 9150593961442522431532) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 1103473177297993736) (lf 3557187619) (lf 3557187619)) (node (lf 51133398278219) (lf 96766150443016) (lf 51133398278219) (lf 51133398278219)) (lf 3195179)) (node (node (lf 14563844233) (lf 7822284278442500816950) (lf 14563844233) (lf 14563844233)) (node (lf 9445602264933595545776) (lf 1130500273559961622) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040483) (lf 96767761055776) (lf 6913040483) (lf 6913040483)) (lf 3391851)) (node (node (lf 10625756967207516225552) (lf 126458467762266) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13490495625) (lf 1130534359360454692) (lf 13490495625) (lf 13490495625)) (node (lf 974899) (lf 130855037943876) (lf 974899) (lf 974899)) (lf 1008906381149601846))) (node (node (node (lf 581639) (lf 100067101294636) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 981901274113589332) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974708232082422267924) (lf 16845979722) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17248821441)) (node (node (lf 1450129) (lf 13690830900) (lf 1450129) (lf 1450129)) (node (lf 11437512784544503578662) (lf 1130525561388253192) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321755) (lf 81373255860236) (lf 6510321755) (lf 6510321755)) (lf 3522871)) (node (node (lf 10404368998033136959498) (lf 954863183674900534) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 46734412161093) (lf 1130493676758532122) (lf 46734412161093) (lf 46734412161093)) (node (lf 134155788370084) (lf 7305703377987562766374) (lf 134155788370084) (lf 134155788370084)) (lf 3473785)) (node (node (lf 2886000675) (lf 1032298) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 1130534359494672422) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023603) (lf 15301640203))) (node (node (node (lf 1155211) (lf 11543593004) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 1026940570264436826) (lf 4228243499) (lf 4228243499)) (node (lf 16577667223) (lf 7231754255613330292744) (lf 16577667223) (lf 16577667223)) (lf 3195149)) (node (node (lf 14295408787) (lf 1008918473160097844) (lf 14295408787) (lf 14295408787)) (node (lf 136352328261814) (lf 1103486371706159116) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 93468420816916) (lf 1826911) (lf 1826911)) (lf 3195211)) (node (node (lf 846764701211852940) (lf 112163071557696) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 117111747289221) (lf 1103473178908606496) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930565173323) (lf 111062083518506) (lf 59930565173323) (lf 59930565173323)) (lf 3539327)) (node (node (lf 125905692565667) (lf 981890278997311552) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832738445) (lf 1130507971886301232) (lf 14832738445) (lf 14832738445)) (lf 8523817079) (lf 1008916276754251848))))))
set_option maxRecDepth 524288 in
private def p29104 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b32776c0b906452c1631880851c220f8c1fb8b049dd7032c0648ab89dd317d41658e310c353b9e0c7819516b93b9631c85b49dc7093457946d18da20b2a770c5e50bb2069473d82f506453b7e5e9856718953b763b3867e9db7399c57a4e698c622d8c5b985671c222dc26f1c5cd0c6e378c3a8472f8aa61734734872e9db31d9c35f4ed783ae0d1276ac18d013e022c769c6850eca19f2768c63d0c7604ac767c12503053b3631e863b008601140c34e678822399a765c409081a312a334c6691d931a2404f4ec78eaa1bd2762c05d00be2f42761cc071d83159c75f4e6780fe18c47334ebf869e0e6275ec02704913aee14982489d7305ac5c34eb78c6210242068ea1981238446034e618b0a0d3c26283da8ccb0204730420d9c22313a002c0051d1208343328ea117c93ad6318840f1bea2fca756c0e101d239bc5b24ea198ea001433282970c7a18e403d8ead1d6a0d1418d831f05a60bbc0c581b303563a8275ac297034a073c18f4ead800a19945fd4e9f882202f2332c2970c7a18ec1738e7b1d1e0c8a002c29700ca00140f08665052e31d431e86391d5a062c0d981af035606941a2831b05a63a7a759ceaf013d3ac63aa869a9d3f01fc74f8ea517f63a8613d8b4317162dac02d80e90196042c7508eaf8d361d543444ead852e392400281e100fe019405e82231d5717842ec84130add1b3604f86890cd21a6c0894671813e1a3415486710d993aa62c28b4c9d4b01e403d8b649d4707841ecc04d040500160028ea8873b1d9434b4005800a18f414b807f1d3e019463a863b0bc21764052818b036606bc0d581a507b201ec1408ea30442088c1738ea5008601cc0c180fb005a0e742b74ea3974a2cdc5af8b7d1772032c2078e7980b639e2750cb431846016c207809e9d0b0a5c032866585ce08821ecc29700ca08841738be4800b18f414b807f1d3e09ac63a863b0c62005c013802b1cde3aa405280b9031606cc0d2809907ca060c1f38005035e3a82002c0271cde076431e82971d3e09ac03d82811d46016c002866516d2303460480e9081e13142c283d91d0a056a332c231049a199460e813d15b11996140807b0c6210242c288b7047a1afc3328687013e032c5ae84c5173100165d28b5f16fa2ee45da80e901960012754c63d052e18e418f832305ce3a9e0e783449d4b2fec1188aca9d4718f414b8e9f04d63a8c19182e705de2d0a751c0271cde00ac31880b9036606bc1f28b3f166e2cc45a68b53049a161426288b69d433a8459e4e498c7a18e405280cf1c913a865c18be316ca2fcc5f680cb04f601e40748005881e13140024e9f83d2092274ec56507313a6e19281b89d330cc4173831a9d2f0c94169831a9d2b06540854e93852e0bd2748c22f18253a3e0d581849d1b1d9c3524e8b898a056a744c63d04da09c404182930d511c0e13886a983c60922336c6890cd21bd41c9400582b61a9435486650cda1a1c381809f000a0f52743c1a5051a0cd418f4e858d521d243814e838cc21aac0dd4e7581d2016c73a4e81863e02f419284031cbf06e404f8e5f0d5539fe2f285d900c6019417a8e569cfb029415c4e7b834a0ccc18f4e7981d239de04f8e758d1239ce334869b021939c61178bde9cdf06ac71f4e6d8d2e1d9433c4e6b8d5a1a4e3b386929cd31de43a8420d81060832733c3f707c5399670884908e7f1db439f4e618c623982106c2930489081610280170419398e17483330635398607781669cbf1d943424e5d8a2206f628981bc9cb718c420584071cb331547088c609caf02c405983229cab39345df4e53827a060a728c0a5014e0c8a727c065052e39360f082209c97019414b81e1044539261a2831e9c8f17fc3288ddb9bb61862722c02b0405390e0248df89c83033403947698ed218da71fc6311c7b02040b34ddd8bfe377218ec5e30bb2123218dc31d016e0c6a71dc29b0b5a38e605c831e9c6f185417c811d05860bca36fc5fb06ea13e423346778cee1b7a0f5c1eb03da17b233ac6750ec138d608e82f49c67180430c4e098bfe3822718c7591c5f1db43684e2d8bee19543104e2b8bee0bec32a86248ca7181c3294e298ef21b6a713c51d0e1e1db43924e25839a040c0c14e238bf610fc25184fb020611a2704c62b0ca51b4e16686371c121b4a38bc7790e2d1b762fb86208ce719cc36e82e09c431d743694e1f856e0abc05e4de78bc2174c6f34e1d8606192a70dc51d0eb61d743934e198bf2157270bc60706120b7a70ac01500520e12709c29304853846042841906b20f92707c7490d39383605780b50059382e31b87331c131d743b741e783ca079c2f64e078c1a1882702c4230179380e25c8df51bf9189e2fb86269c03018406b8072891f17642454489891e177424445398a7214cc3254dff8a5614943254dfd95b2131456f4def810a0d4c6f74dfb8826019c1d98351074d37e603080d91bef0efc0394df5834e14b46f9c4150a2137c6030841307720e9a6f7c3f308220f7a6f6c63706521dac3b686e69bd713f4182864a9bd3178c2ea8de7860613f43254de589c618bc1e78591099218dc38b8de38ef21da26f0c5ef0c36154c6efc7590e631db43984ddd8c3619446edc7571bb31de43bb4dd78bce17742ba856f053208826eac5ef0936187a6e9c5ef0c0618726e8c443088a00b230cc5ef0c31) (q (ReplayFast.packedGroup 6 0x187417b81ab054118762478f8113be2ddc5d0861d1f1e3e247c180691efa0be435d820f1e1a3aaa35dc22f17ba2e741738c39064e262a150cb770c3a123c7c7806917423e247be86650bca17647a982a105ee3b9478942a1974218742478b771f02277c7c78f890c7a18ec71f80eb0312097c07080691efa0be47c18eab13161d7c3a786bb049619941698059041e0b9c11980c905421ddc59a8b83171e01ec0cd810b1e9208fa3bbceab0eae1de43bb85ef0c520c9c7a18be71bba38240c7810b00f6103c7594f898cca020431e85e50bb2068471f816b00363d0417b8f6d04da036c7aac28b017a2a841114eab8bde3d52550c5a91d5518765d08b77010218740d08e3f02d6009c7c3461d9f022a845bb86651742277c040848f00d218f42f285d91f063df42ff8f8905ee083c7b6826f04d605bc14f814d09261874786cf0d0ebd3e2631e81ab1e260a4c146826a97433e045bb848f00d23e447c48f7d05f23e5c17381ab1e262e84146822f17493e5e33285e50bb20bdc43f8f95174a0a8c4c54f958c7a18ec14582b9014a03447c9ce3f01d606227c4cb770cca3e047c88f31091e17942ec816b1756073c0e68f9305ee21fc7318f8917493e4e74382e7174a08bc5d04f9196ee123c7c582031f1f19942f285d9004e078473782f69f1b0a8c1964f8b810218f431d8631002a01440268167034206227c4c28b05713e067c088e89f0f18f4138826f1f0b0a241244f83891e2ddc0348f7d05f627727c0c1fb03e617442f0855f13a13dfe2f085d10abd3df633285e50bb2052c78a82f29e373c6c2d64f7b80b2031c0c781b902163de675886ae9eef0ee42464f4b8bb2178c7a54f7596be3dce068826505713dc67438b689edf1d6c3744f6d83d20a441244f6b96c608bc5b44f69875a2dba7b3c14909153d96361800f0e4619ba7b1c66516ad3d8614582209ebf186c7adc6370eb21db43b54f5983723d5e73986ae9e1b1d3c35d823296a31d3c35d4b158bb2178c248812f090d2a7602181888e331764368c5e30915123e2478f3713160c1c38c86d116622a7431e8639024e048c1a04a9d8e321b44598848f1e6e262c3188a9d16ea06c46f9863d0c76075c0c14a9d8da218c44e089df091e3cdc4c583070c9a14045bc89cb03ae18f431c85b106851b46332871913be123c79b898b060e18f431c86d101d605a471f8343035a2d4c32686db8b622d62368ce230cca1c6458a893913be181c2478f37131626d436d82d51e7e23a40e782fd13ba1b44249849908b205344cc83bf16911b4654e8b510c3a05243ac8ab30eda08b436846db936a199436d88e89bef0e8c24846db8e322a7449c89df0c0e123c79b898b057a0b8c79f86db05fa1de44ee87571bee187238cc93913be181c31889c1091e3cdc4c583070c52178c0848f0d05fa23a44ee85f51c4626d421c84e11bee18743ac876d0e323d642654f0d8c7a18e40e783409bef125c24c89cb0862266233ac6750e251f8e1458e4c891f3c347a18b6d0c621f9c60b8109091e2c947ab8167002a1f8c31e863b0ba2178c7ad8c3308d226d422c8c2b1ebe272c0e88189029a03346fb4f5f8ba2176431c84970c4227727adcc17095e3d6c17f4f57821218c44e089df0bc606b47ab8c34891f178c0758e3f035a05042474f5b8212305c47485f51eb53c3649c831b1e1a3d7c0d58323051a0a6c14b85e10bb23be410b857113ad3d6e31889c113be178c17e8f5b13b93d7e31e863b16d60ccc0c14f0d9e2a2dac7ae8f0d16d13d3e31e863b016e02940d08f4f05713d76198831a9eb73d543ab87790eee38247acc4ff1eaf140424784a913953d562ff861a9ea7020431881670c7a18ec013801501d63d3c1014f51839e0d0a7a7c26503113d363b687189dcb0a6c7724f4b89fe122a7a4ceb10d813d1e2cd85b48eb71d743ad4f458d1a027a7a1cb6d0cca2d127a0ce871d113cfe5a18f3d8cca2daa387c76d0e1d3cee1248be69e6f3cdc4ef4f3986622daa79bc30912713cd6617840918753cc60408f309e6706ac1914f31848e091401380b71c7d19960d486649e5f00c40198b0102de2c92796c7790eee3822795cb650b0a2dca794cf0d184d37f66fe8ab49e4f1244792c6311be93c8e20b80bc9e4309d413b8bc09e3f108c2884ead80b62fcc756819d02253bc620584071de13c761188bbc9e3715b42484f19835e0ba41914f1784622e8278ac0eb1cdd3c3614f8f0d1df20a6c73d863d0c763c4c0d58183027a0a7c77c8f1504622b8a78acbdd05363c4c05882e7044207845de4f0d8c7a18ec771829b1cf63c3409e8f130356060a789c32305f20c7a788cb95031e2d32773cee71662063459a4f0f83162e0c0c6818f16ca199459e46bd8eca1af2771c29f1dc9398e7318ee315ed39062068409080601845828ecb160e0ee40218e409e1b08bc5714f0b8c622fb47088bea9e1318c41f18b0507ce00c40454f0783be159c10d4f0581d23bba781c10b16793c0606480c515553bfe115822f1579398e12a824f174519860d782e91cc60c6c1918325052619840988eea8cc3199475286609dfb1abc33dc7550cf519860988efd0cc21aac0dc822f15713bf602e827b0d0a027c204840d045e3bee3188ad91c222b5277cc00517b93bde1698eee9deb016c0864ef38c6210242068ef197a638445e84eef80b6) (ReplayFast.packedGroup 6 0x2e8c08480b718723b845ce469f8eda1d4c2e641138d6e1c8c34f81129e373e9c5d181090bca176418382f71e3631bc0d38b9c9e370b6418381090b3e13fc0da8fb1127a14040e589329d3718c47d88309138939d6318898297473c6c5d18bdd0366031c2cf818b017202ac02c86311d3639d47a986af0d621d543a486670d361a2c7d4822f042a084c5b48c0d00f203a404f800f080e0d1c7cc4fa983160164000810c9ea7031c7d44e759d360b4c0d98f5d184639d41168baa9ceb167c5b58079018e062c05c80ab00b23e045f281b91cea09f4358809f0e92101c20586831e12307274dc1b3018e167c0c580b9016e01641178f53054208b45b48b5f1f023a6c5b24f1b9e362e8c7a9859f16ed3d5e15983429e372e8c7d3859f018e062c02c82d916da03a47ac4ba3864a3c6c5d18fa69e7702dc05581d903be3cea5d1c59f05a60c6c16c8b6d01d2031c0c5805917463d5c0dd4ba38c7a18ec0db859f030a0b4c18d82d916da03a408481b5031602e405280590a26043434b87650cf22e8c1d48fb5186611d461683ad1f653ed61d48513017202941d88fb3886a0ff46154ba38c7a18ec0db859f030a0b4c18d82d916da04240da84ff018e01640378035045e2e8c7a74fa78b3e062c02c8b631f3f01e47bac0e902b23dce73986a69e5f00c40444f1b864a06dc2cf863d0c76061478d8f2f00f218f431d81b70b3e061402c818b0d6a3cba7b1c0e902b12e8e05b8f8f1ee62ee45d181b31f422eba797c59f016e08bc1168f7516d13c6e2cf818b00b22d8c03c86b581d23e7a2cfc6b50b3d3a760448af48d6b06b433280b9016e3e0c7de8e9d1f6a1ad274ec6310bb2178c03d807d1ccb39945f646b59f0606840d681ab0cca062c02c86b517ce2e0c0638fbf1f0602e405b85d90bc60a1c78d8bf88d6b3e9c74e8f630356062c02c86b500023cbc085827f1d653e9e0d08069018e3bac0608fa7170d1ad60d080690d6a3ecc0d586b51f82062c02c8fbf9f7e027a7e0c27f04ea2ffa35ac1ad035619940c580b9016e01642ec85e30d6a3e9c7df809f04fe0a0478d8c3a9f7f3a747b1818b00b23efc3444fa782ae0a840d080c715e2399c7d38b948d6b3e0c0ab82a10342062c02c808701823f04125823904a2027c34287650d561ad40f08f8b04053f060608e9d1ec6062c02c80890d023efe3aa869b02213ef67c18e9d1ec606840d681ab0316029405b8059186a2e645f980c700f609fc7de809f0d0a1a243b287550cfa1aac34d8fa902160c94193800101c6303459582b902de092c0448b0a9f7b3e0c0d68bf300f602e405586311f76316c70883e5189e0d4c2068c4318e200dc1d68e67161616c47a4824f18193eee05c80b7080a10246278c711f7315b42d64e9d9d3a06b46374fb78b0a316a74ece9d0b3f167c5ee4b1d806200cc57a816f16393bc63188ef09d3b02e405b8e9d1f6b103c2058e5b1f4b3e942d64e9d835630e47c18e9d17ed3eae1438bf89d3b3a7437a87550d12055c15081a103160164034807b04fe027c0638eeb170e3ed47d3c5851f553a767d38fb4845302e405b80b1015618c46178e1107ca30b401583471d3a08a27dac2d3017202dc05880ab0c62088401583e518bd3e9e7c1815705423e9c2c28bf69c9b02dc0588e4c9f4f0b4c7d34e5585a602dc0588e549f4f02dc0588059044e159475f8c751f4b15b46294bbd817202dc05880ab00b218c470883e5169600ac1a3835304522d242b28b37875a0e5236dc56504451ace04b826e8b3f06840d681ab0cca062c05c80b700b217942ec820f05ee1b6c2cf8b35168a2d4c06382831f4a2ef47d3809f0d121d54359822d166e3e0459e81df043615942d68b590c9a24f25dec6650b3e08bc59f459f834201a45de859f1f67031c7758b868b3f2ef436d8157054206b40c580b9016e0164117822d0b3e2e927d6c40f1cb53eae2d88b9e977b02dc0d0822d1f561b6c0ab82a1035a062c05c8059177a167e2cf87491f593ec631889309f5f2e547088b929f5b1a740c5805902212ef65de8f8117ed3eae0638b9c9f53062c0dc4e9b8b3e1d2435881b88db706ac36d82d918711b6e0d586650db608bc7a746db8cca06b45a98fa503562d1414181a1166a031c0ab82a1031602e405b80ab00b218c47d3809f0d0a1d9433e8e9b15d600c4045808907ce092c1f18f31169a2cf42c286da9d3719940d68b531f4a06ac5a2828303422cd4063818b00b202dc7d3809f0d0a1d94355816f045a3a6a7d3c07b00ee2cf47c78aea9f4b18c4203840b169a38445a54f4f97fe0b6459f4e9b834219940c58b37166a3a6c7a746b58316029405b863d04de2df474d82b88b3f09f40ef807b0d161ad404f821b0aca167c2d68e5b18e13e8e1468f329f4303a40ca807b05b23e7e0ac8f0d1d621a9a7cecf3713153e6e346823b0d871c8c3614ba5974a2f8c354c0830d513e060f18f809f330f946044f97840a08247c8c1e304d91bee37286fa9f1f01fc12e82449da73b4c04f4f89809a097c0f182029f07020c7b64f818106096c1234f55856609b2742c1e11d093d4e0748f7a9e930164060808900de19ec3404f0d81d2042a772c4ad02991aee06d86ba9c1301943f14ba183561dde146831e8d77068471f801b004e199404085e50bb23a1c7aa82f68c3b01ec11d42a18bca17642478b770cca))) (q (q (ReplayFast.packedGroup 6 0x15bc11382b905a60c941884eb5864a0ae2732c0011f06167c72dc2a11e562de21edc58507b539562cf80011f062d940c5805903623e7c59e45838b062fca581c27f1f552a9e5ce8b0f0b3e00047c18ea5031602e405b80b10156016431883c707c60f941f98e6707ce2a9c5fc8be9050e1b6c04f4aa780562e742cf80011f063a940c580b70162016413f809f154e1b6c5b78b030062393476a81a31721393627f8de3871e31262ec85e309211b6e34487550dea0d1c0158059075a1b6c1ca4aa78b3e00047c18ea5173a062c02c827f013e1a243aa86f5016e02c462481a70db62a9a624c59f177b18f431d818497730b4c1104b9d961e103463a4b0f8b6208a21e9ce991845003613f800b001a057c1e98240845308a460847538056088211fc38f0bb2178c0d181a7092108a62cf80011f063a940c580b9016e02ac02c8631045216b42b2856d047e09e43a981a7161e027c34487550dea314c75f8c5f07320d1c1f24b0f98a6102c6374753961e2e7211fcb0f173a069461c4229961e167c0008f831d4a062c02c80051f3208a411f80011f0600147cc8b0f0b3e3a940c580590c7a18e43a98bbd013e2ee43448b8306861d544c7898b0dea16146f14bbd88122ef25dcc1a7161e00040028f831f3208fc3a9859f1d4a062c02c809f0d161d243718c490c9a0c441698e4d04622ee2624c59f00023e0c75280051f32062c02c809f0d161d24371823f06251d4e2cf80011f063a940c58059173e069c6388e5b013e1a2c3a486e3062208c472a423f80023e0c0028f99161e167c752818b017202ac02c8631047e2de45cf81a3034e2d6463880e91cb6027c34386890ece1d5435286f502be13146308e1107ca31541a3835305bb0e4c1d68c48847f01642cf8001161e00147c18f990ea63a940c580b9015618c411f8e650b0a2ef404f86890eaa1bd46f182dd16e638441f28b711d170d1c1a98f690725378e5de80b901560164318864d0b3a2a9c0d38b951c220f945c9834706a60e541d68b90954f02e405580590c62316c70883e5189e0d1c1a98aa6977b18c47a9840f1f510b76587859f00023e0c752818b00b2027c34386890d161d9c3aa87490d4a1bd4371831505a62ef40d18f6305b92ef67c1863d1c9a2df4135824d11050b760008bbd16990b5e16e82d71bc53996752818b0c6217642f18b8316ca3ad40d181a7013e2fcc34587490e42160c732423f9d4a062c5bb8f3705a608fc5c18eb503463c1459e423f831618c44ef864d1d1608fc35f87670d0e027c7a98fa9881a069c1064f1d9c22316a11fc2a3047d3a2e204809f0d0e1d9c35286bf1747090400481588ea73e0c752818b04532e8c5c78b6d186a068c3a98b45013e03a434387670d4a3a2c0c58753013e1a243aa86f51dee08a2765cecb18aa10146304ea3986a06c45a24ba58d0a027a587cba51f52093c12580011e3a3a8c5874fb19cce30ba7d4c0011f062fda5d2c0011f062fdc0db8ba5036609d431c80010c7a3e0c7d4826d1cce06dc2cf8ea503160164318834318720c9c338898313160f4462f4fa9836e18f431c8f29068630e47d3c32710dd3e667e0827917cd2e96000859f1e3a309c72682eb05ce06d2000c00117b92cde06485b1170d0006000822f0b6230423a9c631080e102c6178e11185900063a981af000201ae0358285050e2f2a035cbdf050630ea000cfa90ea6068c7cc806b173e31c42cf8b7900f2062c02c8e5b013e1a1c3b386a5017202ac318815902ba00042628c6107c60f9c76a84bd9cce2c42035cfa91f3218c40358bd9097a1024206820d841a316a25ec4bd17e6077c2cf8b7500f2062c05c80ab00b218c404f86870d121d9c3aa86bf0dea09042c28c5b1c220f94627834706a6159c553cb37188512f605b80ab0492078c1168bb880d73ea43a981a3035e062c02c863d0c6218e42078aa7068601ac7d38079013e1a243aa86f5097a2e945c08bcb17a62f143268fb0974b02dc117822d17493ec619384c514053e9e2cf8f6a80d72a9c2cf806b1ed52a9e2078fa90b3e062c05c80ab00b218c455382a116c63e9c7528b651e56027c2c28e1107ca1a247348b71068e0d4c3aa8b6f0dea2cda7d3c59f16bf3e041168b5e954f103c7d4818b00b201e404f86890eaa1bd403584bd0d161d2439086850eca19f43a981af016e02ac7d3864d154e13145f682451f1e092c7978b069f4f01e405b80ab17ce09147c7824b1e5e2c02553c18b0a09160e32684c50a0915f63188be717da19342628a82897b02e405b80ab00b218c41e383e500560d1c1a9824917d22f042618f0a80d7103c7d4818b00b201e404f868b0e921b8c34487550dea1a1c3b386ff0d4a1a143b2867d0ea6068c0d780b9015618c425e8e1107c60f941f3834706a6399c2be858300d63c222c1c079179e2bd401b808a80d701e402c8567072a01ac1d68ed5160515f602c8b8117262e44261c567166d12f603c840f031612f461784c50b0a3e9a25ec6310c5219344e2831513be131426184bd0b0615f45e98aa705b60b546f14b578c622d5a7d7c58513813ea63a981a31f32167c05b8631018e03240608b5d17322e7c5c38af11f1e399c5c18b57972a161426289c08ea71d4c5ab4fa787b6002c0ad4f998ea606c45ab4f538c6210242068fae9e3716145f34ba3834e06cc5c747539e36) (ReplayFast.packedGroup 6 0x167c0428f731f5309240158fa788220f927cfc03101193dce59b8fad00f20664183806b00b2027c34287650cfa18c42cf8085079a10440188f0501153ad604f868d0e461d2c2d34c3b818e032461d8b949ccb31842f085d90af23b7c4ed4505810a1074318850498a708bc5ec4b37966e31ba623c33118452cde59b80bb015a13143188eb51c220f8c1f9842d0856399462983ad188d2f3e02c840b0cd22f3a601c0c901822bea5e7c0590dea0e541d68bcf045e300a7b2cbe31ec708bc5e04eb585320a3c754cc091ce708bc5e94b918c622e42732c99d0a022652730ce1f066239fa61dce8718112e46042850587ca007c282423f8106092400e823e96af2c1c136824f1f4d141631880850a0a0f8a11fc63d0106091412480bd03c608fa59bc417000218c42cf808507c60f942178b0f803e02f22cfc4c518bd160e20b85e10bb20a6c19185ad05de15d2282c42f017908fe06982708477020c14a8249005618c420e83e4845309e411d415f882e17842ec80831eda0a5404dc5750b5900062cf8229019203040008b6915da399c2d88e64800308a406080c9000202e405b86310136069c11f8b050b061d4c282815f18b63ebc638415f8a0a160c11480c1017208fc582809b034a18c44e089c502be19347d4415f8316167c0008f831d4a160c04d81a3016e02e411480c9047e1d4c0af86a70eaa1a6c5ac871f81d22a9a282c0b70172000411480c9047e1d4c7c18bf9013606945f381a717e619340d18b3d01d2160c04e818b00b21414739871e8ea73ee42d88c068b0708fc05c822901822c1462f809b098a069c637423f847e026a1eccc35160213147d843cd97e62bdc2628e6717d908ee2d88be2813708a406380c115e2399c5ca80011f062e0c11d8b9f0b0a18c404d834b13822e441e683fd1351026e11480c701822bc47338b9500023e0c5c1823b173e16140648b870136167c7528b57173206c459a80e90b062df40f0826507b1160e02c803503ba3d94120423b8452031c59b42298002167c05c80b70c62160c1148b711c223ee4732415f96b203a40af42298476160c2cf80011f063a940c580b9016e01643188229036606c461d87531d5238440ae86a50ece1a1c75a809e8ea702dc05c800104523ee4754422980023e0c3a98b0f016e02e42c18c3b18ea0a041148e9917c91d4e00082290b06398411d859f1f063a940c58059013e1a1c3b386a51d4a062c0ae468f8d1e027a11dc5830452167c0008f831d4a062c05c80b7016202ac02c86310476068c0d281a7173a30ec730809f0d0e1a2c3b387490d4a1b8c58787531c223d8c72ccb53098a2d3272acc71098a39623a9c63118aa313c262864d18960c541f282d30ea508ee2c18001031602e405b8631047606cc0d88c3b1caa3aa47088fb91d6b3ad47b4cb5908122d3275ac0591f3d3aa60d885830b3e00047c18ea5031601645a58eb501d23dca61dcea904fe0a046168fb918753aa67c18be717d63ee45814e55847606c42c1859f00023e0c752818b017202dc02c8631013e1a1c3b386a50d7e3ad47088fb91caa056400480e904823aa45ac4eb59ec62d2a74bcf0b08122fe2189cb031f7908ee2c182290b3e00047c18ea5031601645a48e61047606d41898c750502027c34286890eca1d54355869b1d6a2d4c74b8b989d6b00047c185831692167c11d831318ea0a041148e611d4a062c31884c51d6a384473c8b4c9d6b160c2cf80011f063a940c58e7916950c4e11480010b3e06d474c8583017202dc7dc8c1a8477000411485831cc23e0c5a4859f1d4a062c02c8631035e2e7413f809f0d0e1d9c35286bf161e0564004823b0482092c1898c4f18e238447db43138b3e00047c18ea50316016404f868b0e921b8c2c18229014a02dc2628e590c9a3ad41894e618c6216c47d68c4f1f763c7272cc6311cb12e763188c2d186a38442628c2e96933c2c2628bf28b07167c0008f831d4a062c02c8b0f173a160c5bc8b651ed20a0404f45838b062c3c0008f830c622d244e08e6103662f9c61d8fb31f5316146174e619cc2378a5a4ce610b06062c02c8b4903663e7c5a24b499cc22e74587859f00023e0c752818b00b231d45a4809f05023ed40748b3c96932d247308fa89f7b2f9c1408c3a9f6b00047c1818b017202ac02c863118ea0a0459e8bf3098a2a9c5f6869d07ca1d241a383530dee0e4c1d68be896931a243aa869b0d0a1d943558e61045200042cf818b00b206d474c8b8b16923a5e0dc8e971e192d267308b9d000202e405b80b1015618c45a984c5169a0f9436d8353169139862c18b9d161e167c0008f831d4a062c02c8109035e3a8c5f38c3b0502027c34387670dfe3ecc7308c2e9f67167c0008f831d4a2e740c580590b062c3c61d8be70502027c05c80b7016202ac31883e50db60d4c6154fab8c9a14127d4c1a71bc53da65ce8b0f0002167c05c80b7016202ac3188e6507ca1b6c1a98b6e9e0b0f9c1f14aa780b204322c1c59f00023e0c7528b9d031601645878b03013e1a2c3a48721154e39947828bf917da39542c14f05961e167c0008f831d4a2e740c580591606027c34387670d7e3da411d824b1e093da65878001071e02dc05881d90bc217642b782229e0b2c3c2cf80011f063a945ce818b00b22c0c04f868b0e921b8c1c78229014a02dc05885e10bb2)) (q (ReplayFast.packedGroup 6 0x341148b9d189612147ba8b4c979f0a647dc4b9d811e00343188001080614441e483d1085a26a2587cdf5068519a62f085d9051e16b458785748453101462f400d845209fc0cb808f00f2016404f86870d121d9c3aa86a50d7e1a6c00686690db6312c2428b9d169919a6006822904fe01e40cb8059013e1a243aa869b011e19a46238bcf05323e92623c059173a319a5e7c08f045209fc03c819700b2027c34487550d362f3c1e98c67188e08bc6084c47851e311a633cc55090a2d621e9c19700f20f4a623c307000217942ec85b118aa019c2428b0f05ee2d6416c87b68cd3107c2118c54801b08a413f8079032e016404f86890eaa1bd434387670d7e1a9404780010c62003436d8b370a222e8c334839297470ebc2938c588cd31a943344b37882a023a334c0790cd11b6e13f819700f216145d1466980160562006cb3718be08a413f8079032e016404f86890eaa1bd434387670d7e1a9404780010c62003433480bb05321b6c2884b37966e3aa4114827f00f2065c02c809f0d121d5437a86870ece1afc352808f000218c400684150a220e4c1d7852718cd2cde59b828b18be19a6114827f00f2065c02c809f0d121d5437a86870ece1afc352808f001a19a259bc38f011e17842ec8b3718c2108c5ebc28f01352cde114827f00f2065c02c809f0d121d5437a86870ece1afc352808f000218c400684150cd2144414786db8726149c1d78c6a8cd3000402c8631082a14441c98399075e15942d6852718d508a604782290b4f18c40ab863d0c76167e73382879bea0612114c08f0002057c1148287081a3b2c2048e9700ce020c7b68ef3045e30241448b0e850f08a41438197011e01e402c809f0d121d5437a869b0b3e3e0c5f685a717d612145ce8b3c8b4f3e0c1a7841500020164318851107260ebc2d3459f84520a1c0cb808f0b3e19a459b808f032e0a1c03c8059013e1a243aa869b0db62f3e02c8bd1090a2cec5cec0e902191b6e1438059013e1a243aa869b060e1b6c242822f00b23d3c0888b3e966f0a1c0cb8ea900f2016404f86890eaa1bd40008631069e0b745e28b37017614441c983af1723149c5eb4b37810609240f18f1685bb0d3c02c809f0d121d5437a82dc8cd3020c1448f8107b209141258668961f107c579c0df017919a603c8059013e1a143b2867d0cd200d41168e9c8cd31a143b2867d00f23cbc579459f850e01e40cb8059013e1a243aa86f517da2f042cf8beb090a19a22cfc0591d8108a6047815f060e18c42f285d917f231840418f6d17be08a476583d1090a0bdc5ac8df51e6e03a416c8f7b173d08a65fc80831eda2f7c183806b032e01e402c809f0d121d5437a822918aa12141e98b5884530004318834f04520ebc63584150a4e1442114c0590725057e0cb807900b2108c5878f8305323ee45f5815f0b3e1bd43aa86890452027a587c001084616c411f8f6482bf130c0af8bea89870e3c20284c293af09e41418bc48d1b108c0cb8079090a08fc5e0866987a62cf211fc295047d167e31880010846144402c859f069e0e641c98565075e16b414a85a78a4e2fc22cfc38f0987057c5f643d381d20b647774315862a0f4a047c08f18dd12f62b389d687b30a247c743d397b20f4c0024315862a00041468c47063d0c561178c0c85bb159c1cc408f966e00042cf808f05ba0c5425e80c107b20a5c1038004897b023c59b859f05ba0c5463a8281010a3eb40cc807900b218c404f86850eca19f425e800517fe130c1ec44bd8b3e0b7400083cd8516081a18ac19900f20f341458e91010a18c41e680bb07ca00ac145827f1f5a016404f84bd0d161a3432687490e461b8c3a583150b4e0b4c0328565044912f67d6827f00b2027c34287650cfa304c0428631097a130e12784111e0a3e7a16ec59f166e19a416e84c301820f641468e9089872cdc2cf866905ba31d4042863101760f941a9834704e638447d6819900f2016404f86890eaa1bd4261828d161e2f3c2b38ef889872cdc63a8059173a2f2c2618c2a85bb021431880bb07ca0d4c1a382730bb238442f085791f5a066403c805905ba027c0608b05097a19344ed85671db50b7613985d90bc215e40cc868b0e921b8c16e864d062a276c10b8bdc85bb1a243aa86f51f5a016416e8c54961f2f4436dc22f180d081e0428631040d19a62cf83cd800210445c842078822037c58783e4811f18c42cf8e11000217642f1808f040e3e0c5f3829706460bbc2484207811e081c1e6829305122f2c1178bfe879b081c2cf8631010a3ea2103c08f0b3e2cdc7d6819900f201645fc8bc117ce0a141e68e9f0cd2081a1e6c08f17ce0a347b242078d36000419182d31d5a2cf478c8be4811f167c0428b371f5a066403c80590c7a18c436d80bb04e60f8c1f283e7005600641a38353011e3e0c1458b4917d22f8c01b83ad01920f3404f80870d0a09b43b2867d0dde02341b48e630a9e081a047c59f010a18c436d80bb07ca00ac1398f730512091c0478e919cce300a047c24b166e167c7d681991d221934733807900b2027c34287650cfa021431883e307ce023c7848af50ace3ad2748ce9117bd3dce7b980c107991b6e2cf8085166e3eb40cc807900b218c474f8fb100ca3e0c5a48b03013e37bc2088be90db60f9274fc085000202fc06083cd0492007474f4fb18c62) (ReplayFast.packedGroup 6 0x5761898ef902ba3a0c0ae8c1b80020a6c1918c1b05ce309a60dce4d17b90576786807900b23be41898c1b1f063e640ae4c1b9e1a01e402c8c1b00d60572726c22f1df1306e78683131c9a3f0460d4f19845e2f2a726c4171df20c4c7268f629e1b065c0c68f1918813be61898c109d430b644984e9f8c623a82741c22f1df13936000823e934f19342b38a82904f2ffc04d8c128d2f269c63a43159e4209f45e2431380060004318829f0d2e0194145831308060c543a98c7501be02f441585a1104d0c56145838f040e16c476543138d2e0a2c0008313032e3dcc7438f2518810c4e34b828b1f0601940ab80010c7a18ec18a83131d0e0c8c16982ef1c9a037c7414e4d80f2016437f8af30502027c34487550d36104c786471f98ea037c103871f017931563188bf917ce193406f882b0179311e2098c2c813718c404d4af3882e104c62a46ff88262faa18ac697051601e4000838f06260c1c19182d305de2bcc2d88c750dfe03a472683151d3e0a047774af386261a5c000828b06460bbc5798e4d082a0c5237fc3130d2e0004145832305de3e0c001807900b22cf41038281169a027c1ed86ff0d0d2bce1c785d90bc6311a189c69705160c4c0328003000218c43ec8af286271a5c7c184170626306a38fc71f185d3c6e3188c4f17e631c47088faf18b53c367868b4a87b70d3c1ed4c4788461242620c197033230d24c9c001051a0c7c1988e8717151a5e0008697051a0c7c1988c268e3f18c40418f1b104d1a5e61c8003000218c42f285d9032e1c7c2018f1d0a2216c428989930b3e384424282f71ed23a6c34b8ef305b225a42d089648d2f18c46238df50d2e2e7c3b281be8b3f18c40ab863d0c76167c76549938c62100c000851100060e3c765808507c637bc29384291882264a78ec6310b623eb4638840d08123c74143471f832e01e402c85b100d61c7c04f4e7f8c9a30ce5808bf2983701e402c815d813e1a1c3b386a5000605725e8c6f30dff1d9c37f4b3781060a2405e4b05810a0f8a580c28901060914578c2b501791c7e34387670d4a065c001807902b9198600182878c62313c62a809b8c9a2712047cbc107b22bd2006cb0107b22f9a001c001011e003400180bf018e03240608f191d222bc4146831f00fe0cc420a8b908007023c000863d0c72000c04d8287052e0c7c19182e71e4a0d1204dc003011e000459b81570c7a18ec79280df18663a72001c0030c62023c0008b370a22055c582859b013639fc4d38df50a4e19842428ee71df21c7c1178eb6837f1aac0df471f80f2016404f86890eaa1a6c117871f167d19862ec85e317a22e4c603848d031a198460d4e7f8136023c0008b3702ae18f431d8f25051a037c18f83311cfe3a0e05e8c3380fe061204dcb050b36000c0068631185a026c7088f34960b023c63a85b1050e160e63a829b00020c7c318863d0c7237d47898344850f023c0068b370c62000428880030a2630b478c8485031a2d140748aa704f73a0c34b409b80d6000c047800d00f201646168485168a03a40ca8e768007023c3188001166e1444006807900b20a1c04d858318ea00142068bff18663c6413d83af031a027c34286890eca1d5433c86f500de000c1c94583871e18c404780010a2200342ec85e30a4e12342c18c3881370a1c59b808f00f20164318809b18ea103458289a70dea1d54344809f031a3a446fa822f17013c663188e9681372cdc1c7809b1e3210140478631001a055c31e863b079a0a6c2cf8c2e879b0e3c1e6409b8bc21764139809a9e330e3c047863100022cdc288800d0bc2176478c83af18660a6c04d4c338a4e30ca78cc287071e2cdc03c80591e32027c34487550dea0e4c1a3834f1e123aa278cc00d011e18c40c683cd05363a5e6fa8b8e879b17842ec809a850f0e3c318808f00022cdc288800d00f201642ec85e3050e0f341458f250b6231d47658e9f05023dcc04f8f191d2e30ba7b9c157031a3b9c5c78f2f85de0c8a78cc34f0516019400080590d121d5437a83990aca088c01180df1d393a7e7c186310a2217642f18be71d2f149c19182ef09190a1e1c78b37001a023c03c800100b21b6c63a840d1d3e2c1437a87550d12027c0c682871e4a2e545c78ba3851a081a143c38f166e1b6c63a840d00f2000474f8059011e2c1437a87550d12027c0c681570c7a18ec31883c71d2e0a1c5eb4b05881a0e3c31880010a2201645828347069e3c2476f8ba3072d3c263188f05810a0f9274fc27305020a14035831f17820cc404180df172339fc05e4b05881a18c4000851100b20e4c1cc83af0ace2e424d3c27b050a2f12334c59d134d003604780010c6217942ec8307001a02fc06380c901823a445eb8af100fe3a7c20a8e9d160a37d45ca8b931702019c242866905ee3b6e59a8b9f1d6b0b64756c58512713a7e047800d018e0304578807f01923a445eb80bf00022cdc74e8e671d2d3a76032828b01792bc63188df515e13a5e1c786310bc2176436d85791bea2e545cf8b810b0a12f2748c6311bea2e1a5ebc6311bea2e0c1ec8af0973b2fe41ec8b108db717842ec8bd68d7f1a9435f86da850f021c143400d973a0032731c2990a0931ae042863108360004288842d07c531061d783ad18812e760428631011e106c1f181570c7a18ec1fb8286801b065c047807900b2)))) (q (q (q (ReplayFast.packedGroup 6 0x2f4c03d810d0d3a1d2434586f9013d1bc611786f08df317942ec82f7017e000c150863d0c6218e41e88b0f184d1bc605f8c10841b2f7405f83690102199400086610c62059c07089d7045e02fc6048f4f167e083403e8eee8ddf000435bc0bd087718f431d843a879b105c000863d0c7618c41f1808102ce006c07583cd053202f421dc0dd01a606221e6c417071e0f8c3328529017e19841e6829508763aa2294c003000218c42ec85e3033606440478b350a2214a42464661818e032475c8c0288770d3c202807d13ae18c4040800102ce03843328059013e1a1c34487670eaa198c34d8f650876043459d443b8c620204000816701d6038402c81df001e00cc1178b2087c7000c5bb43db8322023c6fa8b5c86d3000c7b542db9f823e645f142078842124205fc0030542000431885b1040e2db463a808102ce00a405f858505ab3e9c61740bf840e02fc1448be6840f16c4000866105aa3e0c1458287040d0b563308003000218c416a82db010a38441f28b710052059a16dc2d50b6201ac33080030542000416d8287051231d41b4858518bd0da63328bed167a066c1b3c631010200040b380e10cca000c150805900fa10242c28bc1167a0b64085869d0e921a2c04f80c701822e0c0b58af685b7000c0008b710dfe019c58042d58b6201ac33080030002016431883db078e02141f183e507ce00ac014834706a638fc5b78b7916c639a401b83ad081a0e6437886f30df21d943b387230dde198c35b836906ce3e1400182a10b1e150454f80590c523a945b281df1e0e003c11682db05aa10ec39743db8cc218c400083db0a220e3c2d885d90bc6264c332883f8a4e12321edc5d90b6217841c7857900d61984001800100b218c404783db078e02141f28029068e0d4c71f8b6f16f22dd473483ad081a19341ca883f0dea1d54344809f0182399c57643db8bb216c41c786610bc60f6c2ec85e1071e15e4001800116f22d8c5ba86ff01be19342b38083051220f405e42878c7a18ec31882868dff000c72d466180060a8400080bb0cc23e0c54186ff15e52a0e05d80b50b623e0c1038631015e00040b38027044617842ec838f0add2a0659e8f7b1705081e00182a100022de41038f2a8cc3000c20a80bb015e0a8400086310cc22bcc5408167004e092437fc6ff0b0a081c2098c4a9503104c5b84661817600041038003011e16c403580bb015e0a8400086310bca17644c9866502ce0bdc01380e1049220ac06380c10b3e19842c28b9502d62c1a2cfc5d90bc20e3c2bc8bf30b42167a4c9c00305422de45b18b5f1e5520ae201800305420164415807b013e1a243aa869b132616145e9871f1699264e02c8b590e3e2f7a415c403017602bc02c815d17822cf403e82d9013e3abc781482783362d645a688258b0a2cf238fc2d902151c063328de28cc32e7c0b58b108b432fe42b38bc08b3f2fe45e08b3d0c9a0b644bc43db8cca1242189c28317810a1e0408167003603ac05e80d101b6062205fc003000218c45b68be7010202fa0aec003000218c45b98bed017f3af40b3408f8336067c5a9866516e9000e0ae80c900063042036c29b082e39ec5c840038006057406389928007057406480c700060c4c0368e91104e3032036c0790006057404e808f062602fc63a8001050e0a2c032871f188e081c61783db0e021d5437a834f00b201b41c940bf8002000c0ae82870516081c04780bf0c6227043ec8e9d082a167c04d8fb68b3f0004001815d062602fc14386310fb23a740638b9f0826105458a4287850e30e21e5cbcb18ea18c42f085d90af230b42b38a80850f023c11b800302ba0c4c063863113820a1c1c78e110796026c2c28f1b1bea2e521e5c31318e90a1e3188003062617842ec8579137e0c4c3188003138227142ce8bdf02ba031c5cf85e50bb2085c614893102bf04b417b408f82be0004001815d01820c4c0638bd7001a023c0328f8305162e0c5f98c5508262c52047c15d0182023c0638bd706262e740008003017e18c41e5859f050e019c619864d105602f41448bf68b3f18c42f085d9071e159c2bc88251cfe2a0a1e5c003062618c42f085d9082615e433085671506193463743138b62057e0ae80c918210576189815d02be0f2c63a8005047e14161178ef28797306c0af420d9812101c606415f82ba0c4c001863d0c6218e40af8fad047e08344e089c50b4231c46fa8343173e08a61938982841b05740af8fad0c623cd461a8e110b3d057e0ae815f00ca0a6420180010a0a000c3188c5f13821f641e580bd085e26820afc20d1e32057c1068313000618f431885e50bb218e41148df50686309c4c182f7064e12145c942298452314c106422982ba08341178ef082bf08340af815d081610141898003180e31ac1144c07846e18f43188c5b1cce09b45858753849e21da106c15d08060c4c000820d05321d4c2828405181108361898bff02ba000c31e86310bca176431c820d180e3a7c2038c0d1bea12141a182f7184f3a6c73a420d82ba0c4c202840b181231ac606415f82ba0c4c001863d0c6218e40af8fad047e130c2068409041a37d42cf83431ea6384461785a7864e39d2106c6310419130e5fc80831eda39c211fceb71825057e0ae8313000208fc5f384c31e160f1c203815f17e5130e20584c30b4e2fca11fc403047d) (ReplayFast.packedGroup 6 0xbdc05f80010c622b145f38bed17822cf45fc806101ae0b6420482dd071e0c541e98df507722e0c0618af706cf010c03943158c622fcc5a483138c9a25a216ec5e10bb22fac2bc85a1126d0b562f285d905ee00043188ac115662b346fe8ea0847308e42d882a102560574150c0010c6217842ec8ac115b22b9c2c289c11bfa12142bc84bd15a908e611c800102562b12143cbf90bc217645f585790b4215f211cc001158a057631e863b1d9d02fe05f827f04fa2f2a05fc31317cd01ae60e8003898a308a000c00100d605740018297063e0c8c19282d305de02fc1508e871dce08e420d8286854302fc001806b00020c5205fc06b1e52000c03580bf000a00041f18081052e019418f86390c7a0c8c173834503a602f421182ef02ba2cfc0ce8c0c817f0f8c035800300020a5c19182ef05a60c7c1928f831d0e0a1c1b38239084631d2001c06b000218c4001808505aa19940b3802907ca02ec20d831f06463b8419282d30471000e03580010c620b540408167004e3aec16a80bf00d6000c15082dd1e520f321b3c15d00060a8478785851e210b7603580010cca02fc2cd829b063e0c8c770832505a6160c11cc631010200040b380e10cca057411c8f7b033a2e6211ccb3503262d4a106c4230db50576035800102ba0b7411c820d062b398c002420d80d6057416e823900020a5c19182ef05a60c7c1928f83010a18c4743831502ce083414380e1083a2a041408c74862b00040ae806b05ba0f6c11c42dd80d600041b38ba30cc108e60ae8085000218c405f82d502ce00a41f280bb0806107434b82dc82bb01ac00182a1000218c418a8f83052e0c7c191832505a60bbc0ae8c3b06ce02040b3866101c23a1c2d88a810b0a31d20aec06b062a000414b832305de0b9c18f8f830c7a18e40ae82390102130c002834503a601b2261c239000201ac19180691d0e3df211cc06b00020c7c00182a10dfe2d9413a823916d2130c73082b30f15130e2ec85e30846081a0aec06b062a000414b832305ce0c7c03280590c7a18c431c84c30102059c070820d068a074c05e84030a0a027c03d807d02b914160358001052e0c8c16980590d121d5434d810b00d6000414b832305ce000c79f420d8c620204000816701c2009c035829706460bbc169831f064a3e0c03280591d0e0a1c54080a9080601ec740809f041a2cd2261c06b062a00041edc29706460b9c0018b6a862b01ac2f285d9062a0d9c332866106d32e847d1833105e90d9e06480c700d6000c7b88b5c862b01ac00086310bca17641b38273063e0c8c19282d306d2020433281671dc20bd401380e10662092418a8a8086d301ac0008273063e000c5b182771e722da21b3c06b000218c416a808102ce009c75d8367017e000c150836918ea14141e6436986ce100c31882d5010200040b3801b00d63c5414d86b686cf000c15080bf00d60b5416e829305360f3463a8f650b0a39ca16ec631010200040b380e1004e19940358059063e0c8c7708249064a0b4c540807b013e1a1434487650eaa1aac34d81b902162cd216ac369017f01ac00180010bca1764146831f06460cc479e82f480d7000c000863100d62db4040816700520b54001806b1e862db431880810002059c070801b004e02fc33082a100fa1bc45e58f8317ce0b6c2c28c7505320b741b3819d031e3a5c61a436780b2083404f42dd880610145e78c2c841b016434487550d362ee4085406b817e000c000863100d638441b38f8305b6398c1068191011e106c28885290cca14b45ae420d8c6238440428003000217642f1820d05ba2dc2106c6311c22021400085d90bc6130c106800300b20f6a261c00300b219941edcb691d4a2de4064840d013e1a243aa86f508223a2c7844367817e01ac3188e11010a00042ec85e306d20b76332820d82ce00a41f2841b092101ae00182a1041a01ac7c186ff0cca209c106806b1f061bfc31880810002059c07580e1017e19843328b0305ba016403483db18962d345f6807b06ce027c7d684c318b50f6e106806b1f061bfc31880810002059c07580e1017e19843328b0300b201a403e83db013e3b2c203840918e2130e6fa847502990f6e00182a11f061be21b3c6890eaa1a6c553406b817e000c31883690cca1a7405f82dd00d639cc74f406b841a01ac05f836906ce08dc1ed823f0812130a1edcf31049601f431880810002059c07086610cca016404f86850d121d943aa867d0d360f6c1178b1d01122bd412f8f1687b7016459f871f17890d9e1b38c7485bb083405f800305420b747c186ff0cca19844138b030dfe18c4040800102ce0384332838f1d96000c150805907b601f404f86f98d121d5434d8aa70ddf20945ac43db80b22fb45a6807b1ced0f366048be30b0a304a16ec38f041a02fc001806b05ba19941e6808f082a14a21e6c0bf041a01ac16e8631010200040b380e1004e17643328661071e178c1e683db087720fc28843db841a02fc035870105b90f3605d824910550b761c78ecb000618c45bc8b7316c60f6c03e800316d2032416e420d800600043188417079a08340328299179e2dc40408167017a03ac21d420d817e000c31883690cca083434ec19b0322023c6fa8b34841b02fc20b83690102199400086610c62059c00d80eb0dde0a5407089d700b208343788bc11676)) (q (ReplayFast.packedGroup 6 0x6d4067801d1e4506d600181bf01060a5412481e3003a005c2f085d905aa029405c85ad036a06c408983e50791044e2b281d913ae065c5e28b3f1e9e01740748112836b046c0da42d58c7a020c14a82450492078c138801d05ba0b541e4c0011dfe2b0216ec001158e0b560668f22837f317c0df85d90bc60f240d181a7017e0b52143c00308520b7414343c9837e02e405b85ad014a02c4001863d0bca17842ec8639068608a40d882f7177a0f2402183e58aea0f2e1dc8072879300045608ac715722acc193823985b224aa114c6390c7a000c1a1822907ca2f6426283ca837f000c00081bf15b208e41b3c143183908e60008ad900c2302431e86310c720d0c5ca832704720334021836708461444218807286cf18c44c1898f0c7618e462d8501130a12a429d423997da302431e8b56837f000c31881bf1bea10ec14382dd0a5208e4153c2870c6237d44eb819700f213145ec805d06ce1d9c34386e10792027c15386311bea065c188812b0a0915f631e863902860cfa1e4c1450c6237d4631863b0ba2178c1e883c913520ff409b8c4308da2cac22c89b486cf01e41b345298c6237d4001800105aa37f4096810c85bb000c4eb819700f218f4318826d097a0b7412780c510ee1e2443f84c507a22f6404f81df1f3512f600086311bfa1d4c55542878c6237d40008ac7050e303221dc6311bea10a65f984c5021a00040a18ac4837f105c00189d7032e01e431e86310c720d0c2148bc517020c9c06587c71316260c1e884c5013e2f6434285110eca144c0df44298c7218f40018343082e275c31883e50a222ef406984bd0b06010c21d84290a521684153857c8a5317942ec840507a214a45c945a187a63b4459a442980c20c9c4c583cf12fe10a403945838a4e00043188ab915ba3bac193898b13060f3c1e8897f07a60ff42148ab315a225f424283ab15a912f6001805d07ca2ef425e8001158e2fec7d08131167d15f64c583cf085a25fa294c98b090a0bdc79b44bd8c62105c28885270c7218f41a189d717c62e0c5f88327019610ec4c583cf07a225fc34683fd08522fac5f483ab12f910ee2f285d9184e047417b43e580ba18e431e80030686275c0cb807904520f941e584c517320c9c065898b07a2027c34587490dc60c44282813118450f2e31c863d068617942ec83ca87cb17942ec8c0d07c713141e5c10d184e04c417b4229800218c45638ab91bfa08a21b3c6a502ea039459542dd96160a1e26282398286043631e85e50bb218e4178833f184d039607281588007000c5bb40bf828a122a001c239017e000c052810c8473317c05f863d0c760b740d3843b017e0b740d385e50bb208e417b85b100060294058828707720d9c5de438f8b0a3e7218ac05d1f410b762f285d904720bdc2d88003071e02fc05b80ab0bc206d416e824900560c4c2b88df0862700043188ac115662b9c6fe8adf05b20c4a16ec3150a520b7218acbf917822cf416c8314847316c405f81b11da208e216ec631127224c42c28e5484730004573809b9bfa026c56f400d8c6224e449883cf1259000e03c80bf01723b1436d8ecb000630bc5e58c75185a3cec1a7856704722d1407482dd0b0a2f9c0068f81175e00ec2be42dd81721b6c0008acd0c7a18ec1e584c5186a305c0d38e52847302e436d8c750c7a18ec08481a31d4613141e5858508762f9a001c5d9017e02e436d85e10af217940018bd318c23b7c1f180b90db631840d88c5b0c9a3992001c0bf01721b6c2ec863d0c76179400182f70472069c63a843b0bb217842bc82dd07ca2f7221dc3d9030908e662480038bb202fc05c86db0c7a179431c81a3036208e409882f10682000c61343e385ee10ec5a642dd9d5a0b72143c00107c62b1210dc28717e502fe05f80830512092400e84c3017e020c1448249003a000410d8ab501ae02f42d88b7916c62db42f285e10bb215e45b88567097a0bdc59882d912f2193420a8b74897b086c0008ab502622daa10dc0bf01060a24124801d098602fc11b821b001a3e045d7803b179601742d88f3518ea30bc03c8083051209240ec8c2d069e159c25e8b4501d215f600786630ece1bcc75f44bd80022b3405f83d90c7a18ec25e421b817e020c1448249003a086c261c0df082602f210dc0bf01060a24124801d083a17642f18491017e020c1448249003a107410d44bd824a061a20ec0df07b7105405e421b8b62086c11cc5d90bc215e4000863115822b9c56a8dfd134e2b7a10dc5d90bc604cc243420d9da6023205fc5e10bb202fc1068b77032e06546208c2f17962f9c63a8b45090a16142bc84bd1859083610d8b6d0336023c1068b308437065c0ca8c41168a0836242820c817f3a9400082390b622ddc1ed841d017e2b3406b810d80022b3403383b91d9a01ca05fc5e50bb20bdc05f810d17a62d34630805d03be03a416c893d12721674089c113043504362f285d905ee02fc1f184c30afa2f7c59d86bf00b603a43b38699021915f606b806700ba0b645ac86ef1ed22d0c35f8f370ece262c343833b013e2cd41dc80c300e6010c57545298a0a3c6c613809b067630a2282c4c51cb20b645ec44c38f6624e435a86ee88770b6449b441d8472312420a86310bb2178c21d43e585b22d2c5ac86ef09790f8e0008ac115663ad457343db8b622ddc2f285d90472) (ReplayFast.packedGroup 6 0x3d9c035c00d1f0608a2004c00d051600240018065029219942ec85e30076122a004c2d3001a0a2c7c18065000619940008ad915722acc562807d0322016c13f85b115ce10242c2803b15be193417c8f95049616943a3874d0eaa1b9434d86c5047a0024085403b810206b420e400d80060204318803b0342059c0138f85000600ec33285e50bb20bdc000800d00d62b32006c631010206840b380150036009c06d816b02ae123c332863b0ba217842ec82a105aa01cc10685b11bea37e41dc855d080215c411c8209001a3e1c5da8c61160e3b7c1288868841b08345a142d580022b2a150c1430453000456c8ac50b0a16c4573403b800600ec6178001159a18f431d822907b2062409e8c168453055c33285e50bb20bdc2478be70b0a16c463a403b800619942f285d905ee00ec15380d700c218f431d807305420f640c4813d085608a2150c0030cca17942ec82f70b620a8401d80d700c20a9c0398157091e199421582d4854f011415342d5801a3072150c03b01ae04f40a482a1054f18f431d8a9c85430184143c6650bb2178c126cf7700e508e62cf8bea801b1bbc00682d9178216145ef4229983a086e5a1800d041b0b645e4415f8c420bfa095c1fb1bc1033e02d805d167500ee0ab848f0cca0204000863115822b6455c8ab300ba0a0c03e819105b216c457384090b0a2b147988f8107b20a24124824b157a2aac01380c30076083471f83cf035a25a43268ade80072ddc0018c170006086c0008143159901ae0a18c168007086c00180cf028604ac2f285d905e6309c792806a819f086c00182390af9026e1dd856e800708a411c821b00063e0c000863d0c622b1c04d80cf049a260c1518877159609ac0f0815e849b000470140cf800618f431c833f1f060a1c067807f00022b1c032863d0c620a640af81e1157a09ac1268877038a38146fe415f82be0a6403285d90bc608841758f26850f0004563863d0c6209b46fa84bc8473086c2f285d90b6208a404d812b02860bcc6148239071e307211cc00300ca086c2d88f83013617942ec863d04720a8413780430256036c0a182f30516089c039807f03923a741d082868543036c14582a10571026e000863115ce37d404d4239828608e2150c33b01b60a2c03285e50bb204ac17981c91ec2089c0118aa11d390a1e2ec85e304360514246423980ca17942ec87e302560bca114c003043600047c18ac502862f9210dc00300ca06d406c8ecd0796000c0da8ecd01b2019431e863b0bb2178c03983c30306049424641bf822a03ca0dec3a3091906d60008ae282bf10845e7400396ee000c61c4113852a16b2086c061008e01ca001c631036a37d40da800300020d9c56c4003822606d40018001021a2b7c0a18c22821b17942ec84c5021a057c613409b8002026a089c1b50006000431e8639067e044c0a18ad8822718e4001863d067e06d40898001037e06f40a18ac0837b06f410d805d0452050c7c48efe8453102410d89d7032e01e40a180011bfa2b7c780809f0d161d243908faa843700040a18ac6837f18e4001863d067e06fc0e281b4837f044c0da81bd0bca17640df82f702860c4a0dfc1b5037e033c03f811300060a743188063017a086c1508585054e270210dc413043506fe14381b4837b00040a18ae6836b044c00189d70c7a17942ec8639068606d40de8bd318122e5402e832701960b5462d81b105ee08e45a641bd836a02dc05586390c7a000c1a18113045213fc0d881bd048a06fc12f82d717022e1c1158b7c85af092c2f285d905ee309c26084c713ae065c03c862905ba0c9c065898b07a20c442c0857b07922a8c59d82d712550f2602e867086232f7c1158bbe85bb17942ec82f7184e131c5e28aa51e9e24ac79b8de5012e24b20dec5e50bb20bdc31c863d0686275c0de82dd17023b6c5c142dd984e065c03c83270196262c1e886ef00b6027c34587490dc60b742c283d317810b760cb8bdf05b20c420dec3cd1f3906d6001811313ae065c03c80010c6206d456c8bd3181231845ca805d064e032c16a8c5b177a021c20a8511037a1ac43a4868b1c82027a16acb95032e01e47d68e5e847f1aac0dc41b58006044c0008631047e06d45de82d51572018402180cd1716105428883cb00022ae425485d90bc604c424642d593ae065c03c8631064e032c16a8bdf1de6105428881bd0d621d24345809f00b63b142428b3a85ab032c193819700f218c402e82d50812027c34287650d56105472e42d580ba032c193819700f218c420a8511037a1abc35887550e921a6c345809f080a319c074871e836b18e431e80030686044c5de82d507920b740da8bd8879318e431e83430bca17641f18b9885bb033402186390c7a0d0c16e819700f2032c02e89d70812027c34487550dea18e431e8343036a01841e5840900ba3b0462742dd98e213142d342d5800218c45738ab91bfa2b7c193864d140508fe31c863d0686275c0008631158e2f145c3823f182601840da8c0d05aa010c06684150a2212a41e585d90bc612340008ac702622fea16ac05d032e01e457d80c3013e1a243aa86f507a62cfc2428ec2837f020c31e8703048906d62f285d907c5044e16a8003037e020c14a824903c606d42ec85e30172068c0d385ad022602fc1e442d58c7a000c0df8083052a091412481e304e2))) (q (q (ReplayFast.packedGroup 6 0xa340d9841c8dc306cc37046df893e10fc36f46ed86920e4a375c30504dd053e0d78063029d1b960dd808b0dc73b7435646e185363812312c6250d011b6e01582088db3104c21a426984d2192a368c51903763de477a469d853616d2348c69d0d211b2600e82028d8f00e404446bf9c16155a35dc3771bce386235bceb10cdd1ad606983fd01311ac61a883888d4b1a04351ceb11de90d5e1ab83550bd91a761ce8ef48d370c14333469781ba10d234ac43906be116a346c61505ed1a2e0cc8e788d13030c76a406d834a01b2343c0771e911a163158ddc8cff17dc703400d831e0032261c067098519be0c78aa68cdb01dc7cf466b800237f2333c0510405198e3158e468ca718ac3294661814e3922037c05900dd1636316858c8b1718b42c545898c5a16222c3c62d0b0d133631784cc899318bc26445558be215522abc5f10aad056603c8158811b01dc046423d80f608f20adc07902b50e5602f8394811301dc04443d780fa0f5a1c9c05f07250e6602f8398872f017c1cb410f80b6043a088c05b0221042e02d810a87ab01f41ea408b80ee022a167c5f5059d0b362fa82cc85a317d4168445f8be6117a230c5f308c111762f9845c859717d4165424180f6090230dc5ef0c35193e315864e899f18bc26744cb8c5e132a30fc5ef0c3d116e2f9845a8ca318ac32845598be215622a8c5f10aa1154e2f88552813717dc04d46378eba1cca263c76d098d18a63b686c688db1d5423646258eaa1a52311c765174918863b286fc8b9b1bb437545a78dda1b622d2c6ed0d91168639587288b3f1cac38e45838e561c4a2bec72b0e11158e3a787428ac31d3c39d455f8e9e1c1a2aec74f0e6912ae3bc84aa8a531de439e45058dca1d3226dc7230e9510f63a4843c89b31d24358446b8ece11aa26bc7750c6d13563b98636898f1dac31b44c18ee218da25ec76f0c6d12ae3a885cc887b1c2c21e400f8cde003a237c66b001d11b6333800e88d7198c007446985260922233c0e900b63a5221dc4fb1c4910a60c680ce884301947b043e58106384a1efc08507bd026603f809887c717e42af422180ca08821f0c08507c10896032822484470194111422780ca089a124c0830491090e0418242848b020c12242478106091a1ecc5fb08d10f4e31884d687a318c426c43cd8c62136a1e5c63109a90e9e03383a6879317e42b143bb8bf215821d0c5fb08dd0e3e2fd846a86d317ec23343678bf611b2039c06100e50c9e2fb8622862717dc312403b878e00ea047c197011d0c460008efa85bb011c70042db80022b9a16bc00115bd0a9e0008adc8543000456c428780022b52126c00115a108e60008ac684530004562421b80022b02106c001157906060008ab882ff0004559416780022aba0afc001156905760008acc829f0a6c79140e58496080a067c07901c902fe180826a813f0604324817e813712ac703406b8a22111c26d403b800617942ec803b0cca0da201dc06b0076000c7ae828d064606bc16a80430366395c728807307861c62035c09b00d6000c2ec85e505ea3a1c0ae409b85aa01ae0018e870c7a18ec72981b48077000c7438bbc80131d94351400380763074001803b182d000e00185d90cca002404d806b0c62178c6fa80be813700ec60b8003001200ec16a809f054e01842f285d90cca0bcc31e80810c76086c7c1809b1c7e02dc05281ad044207841358099031204fc11c409b854e018433285e10bb2009c0758221044a053c0538299013601ca04fc003054e018401d8665013e029403980cf02de0832067c63b1bf2100204fc003054e018401d8665010218f431d863102ce03ac0c4814f019a0f0c039403b8012000c000803b02862b64566806b80fa05a40b58665000218c45638ab31e022aac557827900b6066c01c806b011219fc3b38687013e101c6fa8ade80d70004125824f1e622b1201dc0090006055c000803b1f060b6c0358f43159a30bc5c78bff00b6063c09e807d01962c9407180cf035a08a473b40cf8006055c7a18b8f00122ffc0658c2f00fa000456682a7031e016c7c182db00ca020431e863b031203340398df907720ea40af8c2b185a027c1a5866c80d7002401d8f830c7218f41a1800300d604f40a480ce8473176433286d08453101c7dd415f80ca100c05e829907723b2a067c003001218e431e83431f0601ac0328003054e18f431d8189019a0a1a035c66500022b1c7758ab31572066c193806b155e038c00086651566016c7ac406b80022b14563863d02de2aac136824f10dd00ee0018665000200ec56682a7027a052431d85e300022b34030863d0bb20624066824c8077000c33285e50bb20bdc31c863d00120d0c000863b0ba2178c01d8ad917a630245ca8b4d054e04f416c8327164e05242348c59127e11646fc8c3c8077000c00486650bca176417b86390c7a0d0c01d81490ba2057a01dcc2702ae123c1e8807d13ae19940678001158e3bac5598ab903360c9c72f400d81c6042a004c00d00ca000c0408631001206840b380270d763d82004c00d0006002460b8001159a01941458665029200ec7a58c34801300347c18065000619940ab863d0bca176431c800906820bcc7ca848f0fc63d84137806b002e05bc0688073041b0f0c0a74009801a0194001866502ae17642f18009091e3d840138e3f035a) (ReplayFast.packedGroup 6 0x99c15c428385b20a0c560470d97a20f52265c0b1003638f2214c43908b61c3438b842909952ebe05980b1065f0cbc1904ba5816a02c403086310a220b5a5d1c759173f38bc1654b9d8cba3872312c08b0c4a03e23c3c5970f0d2e66272845a971f2e3c5664b9580ce01940308caf1a9608c46af4b9380ce018c2464b91967a0b2a5c7c60d170302d4058806700c62e042884b8b895e2e1e3068e2c9707019c031843f09192e06223848c8eff17343bf4b7d845632fa55cc30515712dde278864a963b019c03287d18a8a15d2389c6470fa11c1673681108d8b0a5c79745058152029c2d643df87f20d4c1ef44d189a238f226dc1eb04410f5e1eb85a309b61c12277c4ef07ba1c4a066c0cd00e50a9602f856700fa16140ef82a5047a1b1428285a2854b0a9458e85a296eb1d64398855096df18542f64b5f8b2a2d7a5b6c5c9059d2dae1b18b698a82154238ac5bd0b7e1c525afc3610aa12d762a28e188afb15f439b499387c6386402a899296b3185424344c989be14042644b57860a025c1364b5386da0dec0164b21896224fa3e9c5450f6f0e8c2ba478b897a3884165431386261fb42f787b70f162c8458887dd164e1f4c3ac84c70fcf18b43f347d389ca137c3e987f30fb12d366bb8cf1049e361a3c3c1f90ab10c4e3c38312969718341934b49810a020427883d0966313f421a4b078b06116a409c59910251e56256848a8f0f0bf43f68b310ce61e1a3c9c2cd0f23169c3b186188f0f1e1c301830316222cd43ca879109ca125c30c87590e1e073c03f8081030a027c27880f5160e1e4a5a2c5910f312d0e03f80130106008c104826e967f01fc041826c967b157436a4673860219ca59dc2bd05992cc617e87ed0f6e0c0c58887dd164e2cd43ac8b310fa52cd603f808109f6040c0c34b11860601fc0408b1096631c3c1818b210bde139424b84c700fe020431785c30fb211742788b2b81ea061a593c6030c352c9630881bc9643164c3f3492d89e624b258ec4db1e892c562a08552962313dc0eb81849027164c4094b0f879e161a585c3cf09912c1e21c845c8fe7021404084ed0fe52c0627384bc8e2b117416685a70e291fce22083cc8fa31c7413747cd898215742a847a38a8a17b23bac26f0d9f004c0118208825f04bc30d467380fe020c7aa46278ce61df21f5c5a7160104be33b87628253021404084470799048e03f8081025204bc093812307d61fb431386410c8606121f5c12f024603d471187d30f6e01fc040860307d6061426e84f109ee1f643ee8439092e1dd21f5c12f0f461edc30182bd01ea042418182cd0f9a1b3c71482e106121fca097c1291c461f4c2f987b700fe020c040809f025a07443ee84e5025e190c182878b0c4e1fb424b8dd319da35cc610875904a6131a097c07f0102061c32084fd09e21f443ec862f025e189c3f6412f89ca17cc042807f092e374c6768d9f0eb20fac263412980fe0204094812f013d2c0e18082b30689196626a845a86271834257865906252c063b1861a95f70a440f4822295ef0a2c5794af5809e0262579c1e104452bc618289d695db036c19d82b895d710241a7856707310e5e2b3839695cf0f8478284ef0e9d101e03e84070c452b8e141819f1d912b7e06d8add834a02f256ccf2d0ead2b566e78d6f0ace3712568cddf0c350e6e1cd802c959b018c56645578a82155a566c06709112b2e14682b8958f020c14980bc958b0a5c11046a780b639da0acc1950d461a9c0ac4a9f88322a7a560c18f1d660442392c4e50e4a1472252c49d094a0e1255ec0d101311ba671086e8957313f404b8188956b0a341914ab3883a0d12557cdd90c9d2aae29f8552954f13cc1b44aa59c320d7422d4aa388820da2540c5f715012a7e1ac83a6953b18dc3a04a83812e09c21c6c5c90aad0e0e1c1801907192a0632a864a93af034c04c49a7809e0fe44c9c353070925a615e85a7059513562c184d4927f13b422083d88e7b163c39e45c78e1e1cc42a885c708b524b621f849d07b124ae220836690d3047441fc615092120ae30a82f2904f0de41c7c43f071d209626085630b151f8e2f383e31c3201541aa83848f8f10fc1ec47b386fa0eea3c4c65b0c951de630a811d05e51dd63b3845c8ee7075c1a047718c2a0474251848a8edf0de470c476d8a9200b23b5c43f09f60da2266c50109991d9e2c187610c311d962ff86188ebb0a4c18f47558eb21862393c65d0c951c9639287270e1e1d6c22e85bd0c311d4e2a4854700591d4624b845d01ea06240db85228e9f111c1e9474d855a2bc2399c4e10e6507567b7832a838f07540e380bc8e97040c1ec47498282060a3a1c4d70b721862259c4b31c591cf603e807b0e691cee7ad86188e371c6c3ad86188e6b15042c547338872133a397c2931e651cae00a82028e5313bc1e6472380a20822390c723032a1c82391c7231a22067469b47238336065c0cf8d128e4306640cb8d2687b7069c06e83da8e3f00e402d80c3011200341ce867c8e3b17e4104471989ee0622389c50d088e0f2a371c0890dc606ea105c5ed03ce00b42a3820a8e17066c16c810a8e13111c275850707951c1e20983a68e0710fc1b44701860a0ae237fc28d01b60cd415c46fd866e192a37cc4df09790a3e14782b88deb0ae4378c0bb086914e606d853908691bbe2d9864a883b)) (q (ReplayFast.packedGroup 6 0x2f725efcaed19752076249806700c624fc24485071716206640c849b10392f7601c80f8863b007c00884f306390cbe030806700c632540c780e300ca32bc05980b100ae06ec3578eb1001a1c2c169832f19892f66008801d04d2080a5d7c03901861892575c4f90a4b10fc1b34007800e01842928cc28aef18442ba4525800e15dc29246fd8a6a192a32bc42d15e115de03081411911001e32b80070a4a019c2bb8bc88dbb1d7c30f4657800e019c5e48525000e0eb40a08d04800f149400383a9066f007c00880b50146002e2528434800f001c292814100160cdc36e433d867a1bf219bc33707ce102c032806319fa33ec1f983fd033a342466f8baf15d6195a5d7c0c100fa019467e80b300ae00743798ec71dba3b24336827d0496090c67f46758cea187a56cc06700c6179c2ed84908dbb001c2928577828215da003c00717811a6e2d382d0800f2f74005840b0752007c008869b070a0ff403280631a4a359c678819d0182001c1178d86800f01946b380631a4a007c008838507e6368c02b85b11b5e0a140038aea8d3714942318d028a4b002c27ac4ff15990e6671882cc872336d41d88dc4846b0eb41d78dba80171b7411a8391001613d456c83a9075a0ebc1cc87bf0cb600043258065003a1a6c6ad822d1add0e661cc85251b712b661c8800b09ea0ebc0328d6f045e363a56acb3d0ab11efe3d48c3e8d37098c33344f5801608d436e84f50a4a196c000806718a2192c03380651ad608b434d8d588a570a7c1178b9489eb019c6e3446595b23aaa1ccc01f0022119418ec4f50709002e11a86dd07222b343df8bd7075214ac292831d00ce01840058399175e2ee464083ab18fd0e6603087a91772321a005c06500c232cc5eb806700c20e6466a831d07521ea46ff80770a5a018c0308057193232940c780c315aa16c466e8285081a159c0054ad580c232fc030852d194a030c0b88ad50a0e37ba1ccc06700c233541d58ccc80171a9c003800b07312ee60088af10c952ebe033806115b62b4c1d58ace974b10fc553469b803a1a6a56ac06500c6018464c8cb3194a335c64f8277031e01f42028e78863b019c031831c955f01843c282388f7f10b411a47a9803e00442fd85f907110e4611a80610722149c66d4785816a0194030801f1e1200ee01d82a0872308d436e8391075a019c2938784872308d436e85270722050409d8d408723019c1c887858282366a1c8c3a90a6214d424e8391028236521c8c0c7000201940318057003e00441c483850bf20f9c1f983fd0c9605040b88d331aca348c6d08cef01d206542534235846a2e2c4178baf0722124c3c2882d0c0218643ac8e2f0e1e1efc1d684930946206422f85cb059a1ea23dfc3910f7e1b723c2c3910dba1e143dfc0610282330a3c2c3a900ce007c00881411792118c5dc838887231efc1c84569971620bc2b485670c321d5c5578830872308d45c5882f103212645eb8235171620bc40c8499175e1e145d286dd0752019c0328057003e00445ec8389070a17e41f38bcb1ade206c41683fd07f62b541c88cf90b5e16c4018864b1b1e04e40b882771a921a2469c4bd9875a36ea5d7c235171620bc36e8067175e206424c8bd91b892ebe2518baf075202d4051843517a713e43814baf846a2e2c41786dd175e206424c8bd317b305045e04bd380ce37125d7c6dd08c61efa5c1c5bf05991efe11a8b8b105e2e0c3d488310c2a3aac3df87591c5e2cea5a8c3a90e1b02d405184348dbb15dc11a83a9016a028c0328337075a0ebc6858d0519fa3434293843507ce0fcc684870d105a159c32bcbd31a1d129e2028bbe8507183425386570db908d62898283046a0cda003c6f71d8e383c76480071de90cde0308c88846b144c1418b8b066e2f64249849b092a2ebc40e883b17061ebc30a87c505a2085c36a8b5104692f760308cc297b30a0c0308cc302820a0c5ebc06119b12df62a0858f0aa50cde14183368e0315141f14337875202d4051843500c22df42d98cc3174a018419b84fd15c2192a19bc3370e012f162f385db09191c0605980a30e012df603280610b032df4659457b86021c9a141c57b178a2e2c1418141103616045d7c49b092a20743088b8290370ea405a80a3075a0ebc6dd8dcd086a0f9c1f9870d1b911c961178d8c8b03019c6e1861117010a0e2bd8bc505062e2c2c0849b092a040c40e458180ce05046e242838af62f141d683af050605046dd4283875e15ec5e28141050604e46a44283875e2e2c1d48bc50af6050405a80a3086a0ff467c80c107e63724202807d07f631940328d6f1b9a018c2c08ba500ae1c942b382831b9e36cc2d7864b170218545d7472590761c94081881a8b030504696457b87522e2c05a80a300ca15dc1d683af19fa3434682843507e60f9c6848405069e1c345eb8d0f050a159c1eb883b0af61604392861f10361d641be87310aa220d25ebc06519fa2f4e2d8822f1a012f4671782d08e1b0d3c20280b50162159428884b90e1a0e622bbc0671a0d15ce2bb85db0ae52f3e27c87c69797369c1d78d9c9793365c1d68d9c978b2f041d683a9174a02d4051843500ca004400e8d671b2e3094116822f07f635546c386ef04c6080a5e0c0671b392efe03b803101161a0433e8eb10c4608540854bbd8bf2192a5dcc61116392ed62ff864e9583) (ReplayFast.packedGroup 6 0x1840b983f719ad05ce0b983a9016a028c03084350f0212c4356878306be2b3a133c07700c2321a0b9c07700f602cc030801d02e631ec182824282e701e403e8061002205cc57883f71939098e34c8ef481cb000411a800b075202d405180e50a622cc2072c06115c21e14377878500c22b84182852e801301846524001801208d4005814700ca34f400480c5075a08d4005814701ca3514000814707521ea419b83fb045a34ec37782630a5d039600482350016051c1178d3e801303141d68007046a038c1d480b50146015c063818f001214c421a83e707f60ffc1fa8391045e0ce467484a71b11002606283ad000e000411a800b075202d405980a3003a0024117827b086a0f9c072821107ee0cbc2d885b3188a36dc6df864b080a0d3c2b3828507ae099c2c282431af90cbe1d482111b1503961d480b5014610d41f38057045e0eb4197833919d203941168d4e8673063c06380e30b6233d46df840d177d0cbe1d480b5014610d41f3822f006600043d484c50d323b74045822d19d61bbc297826319c509ee063801f0022144c29384b104f610b41c2427b831e038c13d832f1b7908463d48210801303141d68007046a0ea4254818f018e00cc24980e3016a028c032843507ce0ce41c883f319ce35b40458625080a0d3c340867d0d063ac4004862109b20cbc1ea81bb09be10a21c8c0651ad10ce605a80a3086a01941fe8d6881cb031c0198011003a131434c8edd01ca022218ec70f08b508d600380f500c601840a6839109ea031411a83df063a0ebc003800b01ea018c0308b8b029a06dc290872d0b9a0ce45c583a9075e0eb43df8001016a028c032843509fa192c6b7881b0b5e20ec2b38dce867306dc19c87f9060a3e343cd4235818a08d427a831d075e01946b7881b0ad220b211ac3a9016a028c21a83e7018a0c741d783ad0f7e001c00080e301ea019402b861f0ec2168411a8d6f0a5608446e48cf9080a0d3c06082190a4206745df433580c6019c24480b5016224fc288431d800e2f5c07a831d07220ea405a80a3086a2f3c5c58819092a1264417431d81ea018c030814c84b709dc06586a6801701840058cc2843300e403b80e3031e022c06186810cfa3ac423686230432042a109c18f0d4a022a108c0b5014600441fe843515e2196c18e864a80170ea405a80a300ce002c06080c717922f2c6788d4307fa14dc21a400b80ce2f241d487a9016a028c033801f00222f2c1088da307e6002a108c0c5000e01946b3822f1b0e08b46aa80631a4a038c0338bcb0066018416a83a900ae01f4202834f04221a643858d930426350c006818f0d5e08547644213816a02cc0518537066a10d427e82b9060a1bba108c0631a4a01946b380b30146015c23581df042608446bb86cd04b6063c0cd82b91a860cd46c9452d831e0cf60718ef4865f067477a40c580ce367419780c5000e019c19e8d8d018a019c032822f1ad514ae00f801107e637bc49f83848a4b13ec29243918a5a2b3219ec33d00ce018414380f5075202d4051801f002214ac0a38391086a14e41c283870a660f642f383e30cdf098c32b452b89fa019c03082870dde0c140598aec867b019c628432f865e019c6a3432f865e063c03180671a550cbe0628007075202d4051832f086a0cf429586910d4613f433746af9d62038c006821308d91a8e07a86938c8a0622348c0b501460ea421a806707fe3144337c06700c20a1c37780670e4914ae03380651ad50cf619e83a9016a028c197843507ce0314003803300ce0194031852b1a363394071808b0d6e1a02295c0c500ce2f04117822d0a5636341318d588a571924323806700c20a1c32b852f1aa11316071866e867b031432486470c86019c03082870166028c5e08bd9098a0cf456044c58a56019c348432f818a001c19786af098a019c03280630d26346c07186a28d27019c0308287045a1a4c21684f70cb62ee2356c5310df91a4e0338011003a1c745d944c5800e03d438c80c5000e031c01986ad1dba019c03082870c8e1924262808904962f0429786570a561a465ca822d1aa1195e00886c88a5f02cc051833d057113160338cf6865f144c062815b818e06ea062c06700c20a1c003806300222b4c6608c9501c60314668815b1942063c77a8eb10d5e0cbc29884c50186320432b86fc898b144c030806700c632540c781ba865f01840338063192a001c660815b1942063c0718ef50d320ea405a80a3086a0f9c76e806100ce018c64a8ca101c6019465780f50166015c00e8ab902f232041fe83f7198e333c01f834b03be090c65a41df80f6077c23541798072022e061808a82b7019c03080c5028e3342062c3a902b6114400f801100ce018422c8cc7070a0f9c24c849500c6325407180f5016613f40bc8c8100720cbc2628c9b030e06541828ef50d323b7404580c517bd0cbe0308067190203d4650818901860cba262c49300c2019c569828702da192c27a806700c2334c29783df971e20ba0bcc3a9003e00441fe838482b701840338063092603d440e86911902056c64d816b0299056e07a881d00c2019c0318c9501c6065477a86990d263a343488c81092603d405a80f902b600fc66383df199e1314669814d00c2019c5698287016a02c40bd81790c9614bc288469180c2019c0318c9501c6132c64d81950d22))))) (q (q (q (ReplayFast.packedGroup 6 0xcb25a2c9230b3a2472598c32f0dad2c0e300861a95c707f456fc2bd05951a6e34d84d6958307f4168435b8b1e0d6a197c02b00320cba557c5430b3a161a525c5930b2221424b4c0df0571230e4b484d69143230c2cb85951141230e461859914950d6e2c9859111390cbe1ad8353065d27b624b845c8e2b16442c789ec88bb1c5422e46258b8e189236bc41107c1118636b85a70b06135c2e18460943f165402b4a1d8bea1cea494c35908320f8241fc58f098d1ffe00087fe9077382c2a9482f8a8a18442f6482d8d9a1862412c4251e0905a60b4853a9013000440448078002201a3fac0010fe9075618481d4900b0004402481d8bde17d43d7481b804e00a412480bb1e091c6e05b80b90e3520660d5831e8ff303640394751892e1d4430f42cf857a0b3a39ac58f0e691efe08e83f48f4b172c165479b86b63c123a8c4fd0eb21d8438785a10ea11e1630884868f07126450e47819e0a1df61ad83531c3107be0f781e307c51c6e124802b1e0913262ff84970e361322337c66f0ef91cb6225802c8e4b125c24c8a1e8e3b0ddc5ae445d8c321d64717870f08b91c2e1ae83ba8dfb2e8c30f46578c56195a1ffc5ff07fe1d02371c7590c3d1b4626384bd0eb238845c1861a89ab135423046cd97a21d62264c43909911b2622585ec8d8b045c24846b789261222357c44b024220fa356c5c70eb11a96090844b01e51a8e28084648d23173c32540b3803a02cc1244689856209c2343c74d04e116362a1859d0b191a16059802c8d071d9c22d467d8b4e0b320eac1d51ba519be3ad8eaa8cdb17bc2f989108cc3068405e4657898e1d6475546258eb21d92311c0010f49188624a8497144516ce00087fc8af317c42bc45af939216744e745798c5a163c2bc445d88ba172c16645798a8220922b4c62b0bfe1cea2abcf5b0c3d14e62ff860311b114de17f8c1e8a6b125424b88f88a6718ac31689288a63006c5ce43d788120f5a152c275054914be0c986d08a57030c044452780ba2b8a0efc05d03bd14862c78b6a872f10341cb44f5851a2b7a0acc0e902b1133626f84cc89b309fc30e406d81ba01b2018c0310d0d134e2f78684842306b41084335925a0cd2268c65d1605132e2c78556835f06bc36244c58612194a006c05b0019129e060866c88530344330427780f218c403e8b731c222dc403d8b651f062d8c11d8b790bc21764214401b803a02cc124801b016238fc752806300c205fc0af80e900ce0a1c00f8631016a3c141508405155e019410d8277032a000c7708eeb1dee0c8a130c1ad04c112962cc8b44819b010c066446d893e1c0a214c5670af21f821ffc75b0c350fee0f0822087eb12b424443df8516089a1eac027002a08221c8c1e104490ce62f582f4866f108c18ec1b30a2109ee6d18daf0b0a35da133c4f307b1098e30985450add098607884d084b713ac22083d2846b17b41ab82198a9a00b204ec5ff0139084e174872e8423106c269851083b713dc1828788818b18442b740a38516088a03bc5950aa1015e300853f16ea186a005c5951bc1001e29f861b0eb21cc434f86330aa1000603180c50002001c03b83af1a59001e000800b000e018c0a38d14800f015c1098001018a001c07a81b703b62d4404583a9075a018c030817f042234a2045c4fd031101de03080631931015e00080c500c6018402b83ad1931015e0058213028e018c030800102fe031400383a9016a02cc051806500ae007410c8c8f191a01dc649843504220f9c1f98c77192e00e4202834f011619f431083d50972132c645868904fa0924648421980c6019468e822d045e34643378d208427000400580c5000e0ea40ed83ad04260864298853500c601840bf864a8433018c3d48b468427149c29b8063042608640c98d2e8433018c68a42138a6e018c68a83ad0752018c1098d2900c601840bf821119c1084e0638647006614c4289806300c205fc03286e50dc60f9c125852f0cae084c11782311a2d084e1d68063003e00442528d1e83b7018c0308001193101de059806300c2007403d80771922098463b417989c210e422d41738eb203962708439063902766ed864e811300e4372400981ea24b2000c007001608d40008009011202741d48147066e0f9c0308ca50072038c109409d84ce0ea40308211190d02261d4823500120fcc19b4009800208d40058147000e038c06283a9016a028c03080e5011200240c7809d086a0f9c1fb817318fe1a940bc4173875202d4051843507ee0f9c0c780e300c200fc1318edd0116321a065c5d50b9e124204ec14702e6002407185130a4e09ec1a4803f03b6063c03083e707ee032c04e840b0dca3212065c06500c2015c0658cab043231f2065c18f01c6019403080cb0dca31e412d8c8484f7063c0328061195a32e466582770196102c35341db816a007c1f04089818a08d4000817301ca002c0a3800701c602cc032806100ae007413d8ca31962332465e818f069200fc06582631dba11ac0ef81db196e329c121824b04be0224641426184c2090a197c203077509ee062800b046a00040b980e5028e09ec003428589fa100213dc0e304f5096e0ce825a84f70184004818f050a09ec0658cbe850b01940308cbf04ee32ca13dc4050d4d099e05980b11e26000a0b9c0b500c2007c03e81731e120a820b9c26700fa) (q (ReplayFast.packedGroup 6 0x1d842d086690b5e139c28e4c89809e025c643c3850a8e0f8a642c09d1313262c2ce898897673aac23287570612376449c8bb3126d16be2d789ca8cd319a44d44c8393ba16744ec4c8189ca139c51c43ef8b220fba63fc1630386060a0f7c1ef049131f617f8da69063058407d81c3013d207e40f8845092e20c25f2c61508960b142f64a219986361c1178d66942312544cd4a0b8932125c4ca49f18abe27c45054a0f8312061c0e18e3c93c7284450789e293f304640a649e593ca26da4f3c501126127964d5835f1335246647088df06be237235ec6151c6905ce30f86bd02e6246233ac67512c123e647c89e713f2125450548f991f2126424b89e4942328ac53a84951525283e24c8497144128065f2876493e328044f84a0393021d943ac870f02f2260a4fdca11141e27ec50181731c6531ee184893a986b26dc4e189ab139a30d44cd4a019402140450549679306138c4bf495392ce254c4b08947186a25c25f2cbe50eb21c3c4978179126131e60a38188839b07340394c77830a04ec0c342f185ee0bc408c812d024e31d671e809e98e313c41e54c6f857a24ca4bec97d130625fc61a8980927b2b7c49e49f193e228044fc8c3513cd1e2627b8788976b113c1e9466f8cde2ed23c1c78314c5246637e89128d7b1bf448c46ab8d7a1aaa635c09104d92f961848662948329045f24c5f86c62f22613c6110ae1245e2a08b5e9207309c48b8c5f12052fe60fe8bf898cf241c271891898c708dc1e3858a98c315042c3494b89c213a44a54c5f89c61cea190c28d0641316e315862d14e52986184832894270d945094a3f947e13842718a36947f29842748a3e94270d8c5094c5986c21e1a62ac65d06852e4615e8b911805314e32e8e1f06892e4624983d901ea1b4a2a5cb910aa5086630885ed0a9608625c1c5410b1e2e0a36ec6dd0aa52c562c78b14919b165c2c788cc8dbb157436e4a7b94f6187a5cac603172922be2cb858f115d2c5630c8a7b9bbe2c52250c0f50941025653d8a6a811702540454c4f89ca137c53144a189421f1a34fc1fb10b9182e29f869e895f12bc71542fb8caa182c17d83269897139445345898a821622623c1fb188d2f263168bc89893139426f8908988f2b7c59e8b148ad7085c2b54bf1824e04b40c148f386ba2fc2450c36311e50d6e1ad88a09887122c246841f0a21136e14c84da9883386402a8202987b02e421a4c3b8bde15a204dc655013530e622485ec897712ec1ff4c3586be125471381789867172c6084c2f96a63862616c0551c8a0e123a4c1470e9130ae0f085749853139c27288fa983718ac3168a9a8837106c1f04c098c5a131a53cc4ff0a3929de2a287108f6f18443db4a3b85320882516c8990ad11c461d180c48abf28ec51643ef88720f3c24a835f08b60fbc2af87108ecf180c3b3817894b70d7c0bc4a4b9c36186244bc8970b3216444574897946a164c44b48599496306c42c468d823a1a32517c62f0c5a29da516ca2f09ce137c5164a2f945e138c52d40e581ca2262522c5bd0cb11e8e2fc87a289930f3c2644a3d8c5a30223a1c7430b4e0b2c2e285bf0e75226651e85910b26226244dca450b22164c44d4a45948a166445e46838b9616fc34149f589fa006404a83811049278e535849b143519d64b88495128d117e33a845e85bf0af430182de924313942708a7891f3278c4fa48f785460ca229ac53511f2248424a89108a6b23dc29a849b11e923de47b84991215278e24d89e2968b256424c8944923f247c4918921168a02724bcc5ff0c0618044bc443b89f6040c21d8af5030d309e317862d122d2b66058851115b1308e0d28182983b17bc2ab4c1b8b32240a60bc08100fe061a369c5f50da51d0e3b18742904b209420042438512090a07cc0f91cd606ea609c37d06a60f8252aca550b22164c4524a55919e166452b48a394aa16442c988a294ab23342cc8a549783040c5e04a3d916e166451e4c1183ee0b2a5f8c43f17e112ee75586570eae376425d8bb2981b07cc7744c098c5618bc5424c0783ee2b7a601c60314392e8e3178ba297ff15141dd4bfb8bfe180c4bd4bf99d562fde6f087590b922e7a5c8c5bf17211b36366861e97e7124c07a87c697e312841b44bed851616d25f5cbeb09c6137c5234beb94f2139c51f4b7592ce28041848a8694a717bc39d477f9bbe186228dc053070d0ffe1ff8aae8a2f07dc46045158bfe180452942358c2208d2195c58f16e9075618481d50a361454195877f0ca507561848dd303aa1d5c28b8dd90ca52fa654684e7149d230e2fa88c297cf0a8c6f64a3394ba138c5194be594c6138c51c4be38b22163c5184bdf88222c12453c8a709be22a25eec5f5098d2f662d581c697af386c3b24bcf8b1e2b445b44b47853e2d1a5e5c597098d2c1e58387369793382c5b448fd89c213a447e4bc1839e0622520c4e109d229025dfc05507112ee63008a1c97671674302864e974710e432c4b95857a1a7c3aa4b8f86ca171a5c1c1f91bc1245627084e5122928ee27084e909ca28ea53dc4e109ca29ea5bcc49712d52dd62c9888896e7177c2f4856e8f1717d43c54b718a7e18046f0491d892e24723b6c3c907c60e043b64b6b8c5617fc50e467f895e19fa5b2c44716b11e8e30a87a28cb317cc32c4b638c2a04742454b518c2a04743ca4b47836e) (ReplayFast.packedGroup 6 0x27428088990cad081e4e0859d137d01b6336806d113615a44e6406d8cda081c03689c28453125c44b8656813329d404c8a92840f11942808a2c833300fc10387010a0a13f4278865d07c60f240e385471c2a0abc1c281990b59081e01f865d09fa13c41f183c90b6a151c70a80df086a0e140ccc0b900a631d20bec2b304e1026654d8a2b14b20fbc543403f833219742fc8303007e13ec32586310bc205f43d98bdf0006033404c833305a902660cc865d0bf20c0c27d864b000617841dd804f0f66081c26884290131081e0cc865d0bf20c0c27d864b019a000c1988f29047105f601f817d03bf040c496417d833219742fc8303007e13ec3258631019a0b540be8331066608e40c08eeb040e057c0c181df024e0a9c771817f066e03a429782d6840f01342f184fb02de275c1b3820306fa02440e341df8c6217642f184fb0306118c0938ee316ba282419b820682fb19742fc830309f6192c733800280db140461a403f833200fc03684fd0792013c643416788d20d0a036c65d060603342fc864b0bc20b541dd89a700060cc411c89a71e52000a01fc199060603342fc803f09ee1e2403685b2807f01340cc865d019a00fc03684fd070a00ac0b3820280db197403686b4807f3e240cc865d060603342fc8b5d007e05f40b7864b05aa08a431885d90bc6057c18182f902822fc41c8817f04360c54621848b0366057201fc1990cba033401f84fd07a6059e04882b3038d038638789b9138a267434a89ac807f3e24026865d06060c942fc864b0c62093416a822902ce00fc4f882030496025c1598bdf0472000c15082751d0a0ccc1a5821b03063bac73782a901c2077c36549f18606275c0e7818293af00ac01386311c7a39bc05c87ff9e12000a1e9c04d13ad06661e98103033224b41e9419983320f243ff81ff0122025c02683d309f6066470c85e70a8e0d9c07f8bb28fff01343ff495396d60bfa134cb45093609a23c1c9f10abe2dd418489710a02254a28aca41147a1e0c26387590c3616f428a86011bca2a62336c5f50cd931be2f786690b3215a427484e3135d2dae09a82f695b3047435e882b150b0a5c1114a09853616b2503c41f074d279e17b82fe931303ec079480582c2060c0d180f287a7281c02683d30fff066410185491c311fee4c484d28d17278c34546c58bb6179c3628a088d17025451e8a55183a27821e9c1990bf20c141e987890b67178470c43d393ce15242ed85e70d16024c04b819900fe16cc24987fb128a0f4c5c0802c8ff715240498091012e2a122d9c9e70a921a2c049809700fe2b644a2802d101220142d986230002201c3fd87ff0b2213945b54bb39c1a10d256cc09713ce1a2c2a4809301220664542cb5d00fe297638385db0bce282416386c49413383456c802c940f06641e4494589e225124f3c1991c31251e63789e717652516227816507a6250e20d83cc87a713c463883d307c20594706468b833215ce2a38e18850f058c1e942699286251424b8946838f32242da4199809e033403f85f903321c042b984f70cb61ad4182809103fe0994134806d0b6a006c55083730b5600b405e81c701fe2822036c9a7009e01fc2fc80970122097c1328269070a38542da801b0542000c1148e6f04720d4403e814f0dc201b40af8eeb04ea0a1c0bf82d7080a1a2a500c5ff0eca1d5c6ec8651060e0bdc50045738d6a29741be81990e0202440ff8a07086a02ec209857304c60882503c091140d297635a81990c221514027809701220e141a8856f140f16a421a49ff9402281c501864d0a0236c46bd858513fd280604e84ff14011cee0f281e70d1a14742dbc2ff14ba364a0f3c1e7182514764f180950a3a16dc2de873b14ea10e4543473b947a187c39d87590b261c3c53981791509297652e8c7b98f6263252ec991140613fc3268a0198262802501cbb3190928065008a0294231104638445f88ca117c5cc8a5d0a0226c2119c1f70465282e4db8a111399264650589b109362642627c65914bf164c4ee4a5d94be167452e4b998c3e1d64387809d173226c40bc89ba973314045cc89ae8a3b28f404a8c4f1536147453a4c4f8bde187c64b8758812b313c04a4c978e1e116c263859314e5324605380a5063d247e00087ce8a3b164c32c4517849629542f7861f0eb21d842d088bf0a2e320428e48bf8a66247c64084c68333066435a41e788e211dc0f3427b84f636746b38daf0ace2322364c6150d91223e4488497111d22c6648809c88070b0c20146b5809e1ad2449c893117e12544584c938c2a0474621848d01720e9a648c87d0b3a21fa609c44718e106660cc89a70822304a647cdcf1b6619346e64c89882e10d223fc38506a221a2201c2c500590b1e20a84348333388c0cc42a58532088a0ccc5f9060a322413282a504be07fc04880970fc60662152c65b0f1216d471d80028333013c1c283511c2a10d405d80b90806105c20a8223063e31c443480031c7a0bfc163835708fe066447c89e3054a1c866d7864d1b250a966b28da11aea36b46c28d9b1b220c3415241999a6235cc6cf8d831b32358c6d28da903320a9223fc2ff08fe1c846d78da31b3a35dc6c382a51acd193e211806b016e16b2302c64f0c0a2762646c5bd08b5322e2a483e2941305840c14a07941216745034c899c4632222d7ceab013a))) (q (q (ReplayFast.packedGroup 6 0x190c0cc8274836b16642c989ee82c707dc46f406d80da27840b1806d1836201c2fc81b516ba1c041ae838107de079410180231102082c0f341b582c601b460d8277007e22040da8401078e091a0dac23b06ba306c0da42478cda26dc4e684e5042327742c987690a522abc4ec41b58cda26dc4e684e5042206d4627423b83ee23aa108c5a714be135a0f3c9b71242313c21c89c282c701b44f0806d1836228c3368173098e1dec18881630fc6079c63884ff190618120f3c17305b506d63d288ea82e705cc53484e7146d05ce27284e9148d059e6408a6b09d229220aec085062901b62fc806d02ba2d743808311070207cc1f781e50406008c721835d101205cc0da869482bb01b4404815d04ee00fc2fc861f04221d643b0870f0b42091c200823b070218c414e824f02ce079c10142478fc62954345888318e213fc13d421182ba199c0b183dd153e0214036880904ee00fc30f87591c5e220c1278247042231dc32185b507e610bc37085ad05320f241ff81e50d19091e3ac8e2f04a5058e333832f0836058a036c08f0bf201b45ae87010a8a0c441c083ef03ca080c00e802303c2091c613859b0cc60c1c001835d0c2208d42ba84831401091e380831116ba0e041018023003a07941f785f90cce082e318869482cf10041b883e30bce0f3409481650ed9058e3f18b3118e101b60368631011e247c0ae8277007e17e40b184ff013a22c4501859b049e16d423a847708e2190c20a81290a1e31dc10881650b5e10041b883810806082c326416380da304c13b806d08c62d24047891f02ba00fc1978a9f02ce1db41238163088e21a417f8b4c82c709dc0368463011e247c5a4832f02ce1db412383dd153e057443783f31c32179c217816310d2166c14f866282cf10440b342558bce176c2a488690922048c362406d80da05743338277007e10942008e4306ba06d4144824f05e214440d6864f18ee190c2da424f9b1e33e412a824f1ab6091c6c042f1811e09dc01f815d0cce01b4200835d1bf627d41e888690d5e185421b85e70bd62e641f1859b040616d40f0864305e20c1c2978b2b08bd0f4618d85b680db157c036429d916623042728a791825094e223886907fd08ee13b803f047610041ae851d04a508ee13b803f065e20941ae823a82c72d24223874f10d2058c18d8391053a02f214fc30910bd0a2630f87590e1e22c443b81790a0222a213dc61f0eb217bc2824273830a04e40c34253916605e445c423b938a05e44dc416787c2151c4c9415d8a2e1b2c13d808f0a2e09dc01f825301be0ae41458273015a08ec00185f9080237ec1c0837106ba247c0b383e705120574147864d03e6080c1eb81738a3a02540b98683116509ee047851704a6037c15c828b04e602b411d816707a20a240ae828f053e1d943b185cd065a06dc13b803f080237ec1c0837106ba000c047891f07ce17e4326820304f60f5e0f38dc91b8a36046e78d6f069e16142b383d684f70fbc00185111c7a323c04f873b028209ea326c3e30eda179c2a4864d02ca1ca2326c5110d89094e30f808f04a6145c11d87591c5e19340f98af703ca23b4346893c84a700fc28b808f02ce0a7c1e887650ec6173432681e515ee0f1c144823b14c20ca434682528c9b0fcc1e443ff91da220c0fb893c84a7280c17f885f126e24e43268cf31af2094c1ff43d18a2e0f44365cb5d0e0215141c0820303c216c46134695888e08d21e8c08f131e0f4404786950d96304a34ac08f02ce08ec34a86b50d9713fc64246b5991e051c3908daa8d2b021404783d10c62059c3fa851702ba08ec147803f0bf20fcc06f83c91c323a741f781e50bce176c1058051013e08446478c850ff6254c3268dae8ce317e437743d187a2145e04781988a0b22fc28b89ad0e8613a44dc446382ca2ed2144c289048910362238b6e87a3023c3fa815d04760a3c13b803f13ea118c200837101be16c415c8b37015a0a2c1e88545184d0f461ae89fb0fea27fc201868c8553192c7c9818480d701ac1e8415d81760572114c5ef13c608a415442778c8213ec27b84fd04ee09d4188cb5d185a1c020e6c049039909d60e385050b6901b6345866d00da0b6c2d7864d04e90b6e45189b713ca2e8c4e1428f816e39f213bc08f09ee13f40cc423b99222b2a0ccc0df0de9059e282828e82bb02a415c408f807e17e4181865d011e13dc0eb8789030a06240cc8f151ead023e32e8303064a00fc2fc816709f6192c318869504960acc0be8e8904da08040ff800306863e0c124823b103607341e38e110e361044762827305b638f411c815d0622144420682771e02023c33846958cba13ec0e781988ccf1044231c32f1e0906662fc83030c9617841b384630775059e32e8303007e17e40cc81670c96199c1598e891ea1199e0e78462848f078c1234463860606140c489d70ccd09d613a82a882cf073c0b341e58bd20794620416783321974181803f08c60acc0ff816704d9194604f814d035238f22d9c0a70de114be0d58e3c88c713f40cc84630202080c0158549070a3862231c4f109fa066401f809f08530fbc71e80a518790fbe013872a87a717fc3b287571bb23d1c32841998cba0c0c01f85f90332192c2f083bb039e0d9e00d8185031202044eb80eb1e2a014c001831586a600b20ccc1cf03310aa644d865684eb) (ReplayFast.packedGroup 6 0xc1404c81e5007609c413681e30369026601d84f70c8209d201dc089003a0c14047803f0bf20ab401d810d079208040ff8af703ca38642f48547100e05dc35e809902522514016409982e603cc04c410d8076022400e808f007e137427884f7021a026470c80f30a8e17a40ff819915b104361e4803b8112201c00e83050bf238540df820103fe0b7457b815d00761bbc044801d060a17e40df8af705ba201c0ff8e150402057401d878902e6023c3f182b509e20264163847f01e70bfc18d87831b2502ce182816c8113022400e8305007e06fc10081ff040e09b404180b3049202ec08682851c32179c2f485470f3600b40b280f2821b02240df801d03fe00fc182820704da0924053810d01662bec041820109fa023c1b88707005a112c04e8a20840f022427e801d060a17e4103820b9c3217843774207807e023c00e808903cf06fc2fc820106e22bdc16e82ad09fa0c140f382d50ddd079e17f827302ee079c04080670805079e0bb85eb0139079632d81d10f121c640c282a90c6203ec29781718172038658280028113022400e8305007e17e4070865b03a212a429d850b0551038601f808f003a0224182816d03fe08040f981e71c3217a42ed8547040e09b41568af702ee38d418d8d9301c204a44a2891f005903862af80e102e20c244c881e511a105de17f817704e5081e04180b3049200b4053894514b9079e01f801d01120c140b681ff0bf2156c4c981b504da0b7457b803b0ddd027617f8615023a12340a08c788113022404784f709e2137400e8305007e06fc10081ff01c205c40dd82b5013a007415a8e190a8e1b641638254813b07cc3f1809d0636364c18488d104d207964a386fc837f0074182803f02db322c03640f381f6045c0794089811215cc0b640e193c6038437141bb84da06d62d9824882db023c01f801d060a02240b682ff1c32066627b84f10c82179c2f48c9304ea05040a382ad15ee027c0bbc8190d1905c64c289830a0225f20b6c26f04e20eec15685490491058e30a8c3881f303ec0df4089811e0bfc27b8641003a022400c835504ea0ad404ec2c708fd022600e8305007e0e1400b820100db09bc13882ad049100e608181d1096214ec04f826107b100760368b5d01121c0402a803904ee00fc2fc83ef0406079400e8023046a124c07c81e6811301b45ae8701007230b4216819880db01b4216809d13c217e4036865b0072124c13b816d01120276036842d00da00e42498277007e17e404e81bb1662058c220893f02e20f320b1c039013a17e4036803f04ee124c0dd816302ee1f1a0b1c039013a00fc249806d174a124c721810304ce1114328409d813a01b432d803904ee2cc43848a550926058c27f81d10a75058e2f78514813b01b4216806d0072124c13b803f0bf202740dd8163088224fc551817106e6250c12d4163811e09dc01c849300da196c0da81630bde3aac3b185cd1f1a06dc29d84ff0cde19a411d865709c6081a0ddc78901f2178c55341b5837606d42f789670cad02762fc806d0cb600e42498277013a05b631887890a0e05b4114409d813a01b401c8493007e38643f183c90bb6151c2a483ef0406014438384871bea142c63a409d80da0274105416d82da14ea114c5070e9d082e616806d0072124c01f8e1503a2390c3288053190d073627084e313d101b60368039092609dc0e68277007201b45058493132207361be870280db00e40368e2313c506664c88a0a80db01b401c8493039a066450541cd80da00e424989910333040c49f406d8072124c13b81990e0601b20ccc1cd011e06620e6c03904ee01b4249843b039a179c3a541cd88520f8a07cc5e306ce0f640e6813905a901b62af82290416220201cc06d085a00e43808b5d00aa15142fc806d04ee00fc61683ef0406079400e802303c203e411ac63d03cf10fc11a40f98f121764550836717b215c201cc06d085a01b401c824714aa2cc44f087090bde03e4633855681f326b44ed89c509c62ee2044c089110100e60368b31007222043848089938626ac27181e68073023c0368b3101121144289824f0e12094c3b287630b9a1d6471786290bfe17bc11d82a311ee3e342b4830d0072237c27188e2807307dc41682cb04b20b04061803901f1094e2f781b512ce15a2127c8b109fe28440b1c5ef10fe21dc439816310f906ee2f7888b110e223444281638b2212ea044c06d01120276598870881130224047806d0a26058c33681bb049e17fc30c87630b9a1d643148c6f123208ec04e866303ee0a8c7c68569033e20b412c83ed0a55093e0da82530ad106ee43a887306be21c2044c08902c728fc16d408980da023c59887090a2617fc2f7808910b215a448188fd146612ec48440898bfe18643b185cd0eb21cfc31485ef04ae093c0b1863518de0a8c0fb8f8d11ee09640dd882d0dfa064406185c901120fa42c342578bfe18643ac870f10ea05e443b424182062c820ddc6351d561d8c2e687591c5e18a416582bf05463e3447b825904ae064418580c304821aac0dd41638ad2166446f85990eca1d64717899f02c61a0c165424f849e094e4c084e912fd093e3b287591c5e15a42cc89e911de1a0c608406d9c4601b2123c62d13bd08ee2cc85931351084626f84e71341082e5f581e78c56277447589ab138617d41e782108333)) (q (ReplayFast.packedGroup 6 0x10be5e6822d159d0e9607786450c7e14ec1d285070a5d106e07a849305ba0fc608e814c875f16541f8857d0ab1001e1e682dd000d0e9631f86470bee0bfc1a1811b0246018c322853b0a12387a00dcabb16f6006c5d640078bee001c24b893a83831724165400781ea124c0aa85f705fe053419280f70c8a18fc003853b090a2e6c5708c51018e0ebc0378efd0381001e2298459092617e42fb85fb011225ac4b88007074a25b21e6c49301ea0b740a683cd083604742fd85f912b607ec2fb896112c63aac3ac873116fa257a20dc5fb023a234a1e6c5fb11c20f3415e849301ea0b740a682d30bee055417f81090c06186c3ac87571c5e38a4170830715be06e4208c1f70bf217ec20842dd85ba04c461242dd8926173c2ea848d0772106a0f1c5f9008e08240f182050c8e033416e826c8853173c2ea848c883703d43228647019a0622208c1fb11550e162cb83848593075c29d40078a7e180430d80070eb20b24398855487f30fe41c543ff8766311219ec19b0679072e322863f0396142c29d43f38b1e2f221f6c6450c7e072c0d9853a8327068c1e385cf0baa064c05e43e98bee17ec29a85f9112607f4536862115150f5e32285f90bf6004c012807f014202bc0948389104a10d21e8c5f90bf61ac21e6c5f70bf626da0d1c5cf0baa069c0d1848a878f173c2ea8b9287770ee406643a58b9e174c1d1856f0baa121c211848d036216ac21983a4834b16ac0d243a580c603d43228647182e02f21ccc61305ed0e56304856a84b7096c1ef85b4870f07e45be438583fa095a1c0c5c70ea90dce0fd825686ab13e41be836882bb0574016433586be13a42ca8624865f0cbc2c08ca8865f0cbc117822d1aa50cbe6a682311ac10c6e02c805b00be325218ac22b19650c462ff859717f10c3621f830b8c2a047424642f18bf618c4276864a85db192413642e3887e1dc216dc4970ecd0b1e041829503490afe323864503050ac614a8248855713e41d0429f9ada37042b38dca853b0064039429183ee07e449242898512235c0fb8866851307ec0fc8848850b00d403741eb844e088c17681ea84f70c0c0c24277869e10141ca4275808e38641044273836237ca134c1e90522088206fc0df04cf0ee4039426380b60174171425b8532089a0a9c11d02a5095e12b85bb0a95095e5fb861a846f17d45ca4229889612320e6c5410aba158c114855283730c041598c54833b181c313865283270f6c209848682b70d2c020846e816b067419e40578a32064c0ad401b8322006a008c60d0fb6015c3f48497002202d471187f6816b1f6c02b87e9092e124c30a8acd09fe02d40dc8e230f7906e61848464816b388c40f405780ae18343f440578002015c27f806700c60fd43e740b189ce131a02bc0110f9218542fe86190eae37643da84c50fdd007e27d874a8037031c0dc8efd00dd0046306823700221ebc30686150f8a0af43ed88450c5602d40588807093e1b7c5668335102a144407a84e7039a0de441b85950da5004611b86110c2a17743ed80b50162095c0008011107a1f0c401862b093e1b7c56688110a22139c0e684ed06f220d42ca8b908023177430a8611046e095c00085fd04b61ee415e801100362bac27c80f506d2124c3c9401b846e184412b825b0e19004612d860d0b9e006c00f8011003a0e1a00dc35d0002006c1be84f91002015c2cb857b0f19096e30a80b50162127c36f8acd066a144407a81cd06ba0de412d82bd07322c0a12dc7bb143e1f0212bc0b501621eb42518acd0a2207341ae86230dbe0de43d38a1f0f5508de05a80b1046e2b3412b8510846f18343f487a10c2a000411b84ad0f7108de2fe84930c321d64000860d103a184415e823704ae1f5431784ad0ffa007421c860b1001095e18185cf003613c43934237800212b44014229845207cc11b826a84ab197415985b484a70de45ae424f8ada0a92123c097050908d62c78c608453163c2c4420b8b1e2da2103c0c30d8d07fe275822883cf13c423141e58c56091a0e6c4ed1545001e2f88006837f17c45e541bb85620aac05e41b589c612f20d2c0dd1e4506663928a170936299a0bbc0910d1105ce0408085079905b609082f482bb100c364410d8bd620aa062c3a50b520312079c1cd13d613a44f940f1990e0f22072c0ad0d0902ce7438002813b1d640728896813306cc18f408f8c2615d2044c2690ce900fe3ae81a51d1d0076711801c807715240ff83e2803b0074182803f00761c042a281ff011209b40478f83184d023e2d58248811300ec5ae808906e213f400e808f007e17e404c84fd060a1bbc1b38f410005026638082dd060a021404c870103fe080418282ff04e6184c58e802d080620c4078874d15421e8a044c03b16ba00743808201070a0d443f181ff060a023c01f85f9011207940da826d05ba027404cc2d50ce1022601d854516ba00743808201070a0d440ff8305007e13dc0dd85771c1216c4131403b807610b401f801d0112201c01d80b303fe080427e8305013209b40418249017603cc1428e190a8e1e6c016816501f6061a079c01d007e0c1404c826d0112201c01d80b303fe092414a8293017602dc041820109fa0dc4383802d01f62ae40c380ef02ca278428886b70d69026600e803b09fa0c142fc820b007600fc04781e7003900ee2fc803f003a) (ReplayFast.packedGroup 6 0x524591406982922bf200cc0190851004e00c803115622b4c0c781110d421bec2d88013072e2b9200cc035006219142e785d70c8e17dc159824b00d20bfc17b801915622aa438f8aad034a050403385d5083a2d8a00cc5cf0ba60ad42d88413077215c40398019074d024e5848b4f0e3e2ca2034c0310b9e175c15a82b304960bd408c8afd16821c7c591804504cd00d601a803107762b8201ac03115c203341e18428806301a40638c25056617dc17f803505d20b9c1698031079a004c1428679073a08b459c800d08ce2c6c0b78b6080d3309415985f705fe00d41738093079a08b45bf403581262e6c6128035026a2d5406383cd056617dc61282ff05a6063c0098705050900d6018825d17ea00c403485f70566309404983cd05fe0564093814d02de0b4c12581dd0216031c01a410b971a2ccc0858b5a806b00d461b410b8216119a01ac3cd03ba00d412584d90d8219ec009806e824f049c175819282b3024c15985f7184a0bfc03480f507e1024e612812d027200c40498b1302d6056458b4193845a2c6a085c6991db21362049cc250bee0acc096814705fe0b4c018825d079a00d402c800117de2d3c03d81dd01c6066c085869908d60d1c2fc85fb0126025c1c58c3f06920d2c626892918ad00c60098647079a07cc13782b5055a0acc12583d1032600d432286470bee06140188aef018e01bc33c839d10322bfc0c88afd05fe049c169811115d1064e041813b03250f460098647079a07cc137864504960f440c48083056a0ab40a3819287a300c457e43cd80260f34586824b00610d4e02785f90bf60d4a1e6c26517750d4e1a983f8875717e432382b50e9a2cdc03f87748337066c1168c3105ce2f521d2c5f70a6d0dae0008b2286b3000458d41a1895a01ca046c08d1551056e0a3813915b6000455641198bee0bfc5644013802631142e9815b0b9e16c42b782b306b20ea42fc86470bf60ad43d48383084a0ff40f181a101062cdc08c85cf0bae175417b841d10d106862fc86470bf609bc0d08bbe83c72bec57b826e82b7004c1d48647055a31141e8836b002e0154124826e80270acc125801300b20ec41d68c6518a20d641698c25026a05040a38b55165a2e6c071800d0e3e383c586825d04ca2fd45dd83a500f607740ad8c5c80270ea42e985cf0bae191c1598ae106b216c40f180cd002615bc1378c5115f60eac632814902660bd21d2c3f712510d662fb82ff1849068601580190e25023634c8edd017202ac0338645055a092c1f38401011a129c1ac80c3156e0f6c0d08ae680270ea432382b5055a092c0f180cd00e60114137801300320e921e3c073008a03343228647028a06221d2c0cd0ba6173c5868b2d0b62130c383811b0ae22d54134800105a6319438f814517350dae02783d0867b35546b3822d19850cce46a886503fa25aa16ec51100d602f216cc22305ed0afe1d98e18849f093c40784df1019093e27184e71045084e03f80830dd506ee30b81af886200720d4c37908d901ae31880af01560214040806a834b01fc04081390309068e05680af0b59043e2c78c468213082c5e787390b7e19f206ec77f0415036e31a837280930124488408983c2093a024c3651209001e0118083002601fc38983128003001c0008c24800f124c1e3400180920554003849301ea173c2ea8001034612341cf808881ab1cc45cf85c90aa900ce1cf848c8003001c0a1800102aa17dc5708b55181e00cc07180c901b90226322864701b6305c06a4049800e055424983c70bee04242fd85350346173c2ea848b091a107c044804881bb01bc33c839d067a043c61b82d306660bfa044cb550b9e124c2ea85fb0bee122c246841f0346175c31f80dd07ae064c06a85b50dc20a6461b82f717b60b6404440d58b9e175c2fb84f506763a744f3400182aa042400384930ba6173c31f85f70bf617541d480010a6a068c246848b083e01240a18ae10762311406e83d71bf606942da8e9d0ae1012624980f50c8e054406a80cd03c601cc5d380130092306422c868708210556003812d184904260e880068037180c1f58ade800f17e42fd83cd08b2001c2188c45085a0e0a003c49301ea0b740a6811d079a001c00d81090bee17ec29a81f308b2124c07a82dd029a018c0aa85cf0c8e18fc2ea82ff02460ffc08d8487082a06ec1a1826b04e2034c56341098bf217dc0848497124a07e442d41098bf203be48d81f910ad006e07a849305ba05342fc811d0212124c07a82dd029a05541e684590bee0bfc07a86450bf2191c2fd8189057e2ae4049801b00662b3c55d86db0715001e1e68459092603d416e814d02aa191432385f701ee106c17f800703120afc1d280ef03522ae4049801b8bf2006c5d88acf04ca082460081e1045e2f3200dc3250bf2191c2fd838b070600ac1d4820900360cc4109826a835317e4084c205177503be249814d057e06a407786470c8a062409185f702aa0bfc03185cf0c7e1754084834306d606bc2438e1f0a1a38f21b5c6450b9e17540dd8e3d0a1a0f2c20c8486821307cc15e85f705fe124c2e786470baa0cc40848487035e1cbc13541af8bf2067424b83ff07d106760fd81f711750426198830703e606a4077812300c604242e985d70c8e17dc2fd84ff042609ac19181af014e07c4217804f15ea00b41b5819d13c5)))) (q (q (q (ReplayFast.packedGroup 6 0x9b21c7c35d071d114e0f9844c889f2b7c59d81f301ea113655c8b470635111653d88e884c30c1404b8a0e836b0c1435940398356308a00fc4fb0072007c08184b103a20e3c29d804f07fa09840da416381b60922008c01102c50fe600883f882bb00440ae44018022100207ec01101f90ce60088338806300440184137802204da0f1c01103c508660088218805f004401741e9802207a2088c01102211106008875285bb004416e42c780220b1a21fc0110ed910ee0088b52886f00443a6443580221b8220ec011083910be0088e1e817b004405e402d802200b2214c0111ba1108e0088dd6883719642de8a5280ef13a41b280630b7616f458380768833064c3aa4413892e30721f9c36509d20fca1fbca191426288a15ac62d13310ab6008809706360ab415a84fd1572061c21283f68823165403341ff8bd607fa206c65f06063b5a204c4ff05550fd62c88b0e86ab13b449541b583062bc404f4011923e10c400840678c5e06d2031c59506a900460338063095a00441fa43af86c20eba1cbc5e90bbe17942f5857509b62dca166c397059a17142e584d4880715240f083e2833b125c42940ef833a03ba1fbc0810cc1001600287fe84eb191c3494061808e01843fc41638c2a12345e285e30bd605760b1815c80c3390c0f0840307ee078402380610722088c08a8209015a1d4c13a44038786390c0f083b9178a09d21fcc6310bda113c1fc440180ae112439643f9889a00b21fbc0470412151413a43f1809a08221f4c499092e22421f2c1f90d3d0f6e223848a87af027c0c484f10a5d0ce619c803b16a50f4604b8824879b2334462859315290eee21f84a306d20c341dd82e2878f17bc36843bb86a2281a1d5c5ef07e50e9e29e870a86730ce470c43a58b1e0dca19cc75304020f2214bc10d052e0ce2018c0ad080618547498030873b10247774105893a041449642e7933e125c4d141ff8bbe12320b4c3bd1bf62f12008c011170104160ff850702d103f607e81050059064e2ca82e680af18440c94037806e015a18ac23106290e06013838082ef0c0c0bb42ab8cbe0aaa0cdc65d0335072e25481ca817f0acc05f430d89460c321cdc49f104d0e5e2f98460870300544a243678c7a0d9a01cc4f700710dd6318840c82fb0c040be436b89e231fa1acc51318950ce62ee833886ab139c1b2849707010d4e39885ef09ce2d7c2ca85c1098d0d3e21b85e715490d2e356861e868f185c00e433785663e5c0be42f1860619741784335860a2a0218dc305150504de32f8303156604da00fc4b1003d0b9e2748b8e859317bc32b42ab89ee0b2214ec49914b50a1e24c8334826b0c0432e8134850b163c2cb888c84ff18c45bb426f8c1e12ba133c60304bb17bc7af424983f6081e2fa84c109ae15742d38206847b165c0fe87311c5e081e0e0855283d3387c32e80de813319fc17f406588460a6c0f481b3040e026418180650102314c17c832280cb0a6c0d981e901320c8c29880650bae0be435e409985360262110c4231411081e13d831e83d313c427b833683c717a416282c3185d07762c78c5e83b3126c2818bd6837b0ddc1e4402f805e2d64090839a80df0d9447a40578762015c77e806e834b12f42e08550834316542c88a9683370c041784193895a06f20a2c1fb028a0b420b7c49714a5056e3988e2f16da154a0accd711aba08b466e415586ca01da0a6c5c11bc1052e1828182828b2cf42aa413f8bfe271209bc65f06061dca09ac2b3067d049e21f835482330dd4155411185362b7206fc303068501a61f28e3d09e201a206cc0d901bd01be063806e821707a412440df87720a746f8409380c2035c05e408d80f609fc7644069860a02440c4405b91ee1ba4608404b8b2e1654452404588f611cc2f6404398f6278201ec50f003100c6201882a805f1854245401989e20a1a009c02b03da0f8c1c5400d806200340098ab702b600c456480138026003400c814302922c640008b96803300345c48019028a307a00cc36b0027003409e81371711003601882b5056600341698119002601140928073027e173c2ea8f7680270acc2fb800d05a60bfc591824b00262bf4018811900322d0409981550749006610386811d6214b2009c2b30bee003416982ff164600c408c82b5008600040d083a4801b006400980310ba6173c15685b1001a11f42b7822702660bac564400d8032004c0db8031055a0034017803d01be2b8201ec5cf0bae005c11082f302922b82017c06508260eac1db8031056a0ab4159803d002e088417383c7076e00bc0c58031056a2ac40a584a90222012c029808d0db100f606f811905ce2b22006c5b10032004c03280310ba6173c2eb86470baa0ab42b78af703c62bec111822700fe076400682f3083a1242006c14902822ac4569831b15762b0c556803d00f6038c006869908d60d241a78acf06a62b5a00cc019184900d61b58c1e803300640188ae0803304f4596813d0bee0acc00982ff05ce0bac1258001169e024c618805b01c6003412e8265019a1a645f78bb71db201ec0ee827f047a00f423583470b6210ac36b8c690b0a315a009c03100262afc00c8bd5178e04f41ac401982922f1a009c01300320acc018811d02310066009812502622c8c00981330262000460f4013849600d4009801900d205245a0871f027e) (ReplayFast.packedGroup 6 0x6964a48497129906665bc895a82e7003c020862d1c463074053c2c9014d01062c78591129d003e007804111d2180c30d87591c5e0d32094c61b0eb21d6c39881a48083003c30181d50c361d643b18e2f0b9a010422788e88083003c4d48041001e185c09481af086d04a60078e23136a13a40f282668083003c4d4800f139604a431983a7001e185c474801b03e60b6c02089c109e205ca094c00f1c46106c53384e9074e0ad41338199025228ba20dce23001e139c4da8497056b180c30d87590e1e003c30b88e91806106c1af82b5095a0bfc23a43a7801e26a4711800f0c06186c3ac87310eb60e9c5448a670b2a0d9427481a4874f003c1d384378b2a27421d3ce23001e0e9c24b89b4874f139c007860305b6018c2398a1d11d10b6e71189b483ab003c4c54041892e0b6a007c041050a0e9c007858f01bb164c43d400f808210b471186030c5a099c06e816f138e180c22b800f08ed0376020842d1c4603744d881d513710e9e02080dd0c06186c3b185cd0eb238bc22788e70b1e186c3ac873f0e620e562a08bcf048e2df206ec04101ba0a1630b810681bb037414280410c5a180c711842d0c360e9c12e87570a2e11544c040dd8c2e0374083804081bb01043018e23085a0e5430d875901ba28144fe89f7087210f206ec73f0c2e037421588f8872b0c145a18603007a13bc21b831b03e6186c3ac87311c5e2df456f88f081e7150c2ce83948083151c07980411c46196c301861b0eae37643ac87310eb612a40e884f7086214ec27f8507098a156c2a98a4f0a4228522adc5ef14c62f8c0338a3881e703cc2a3c617003a10c402040f38082388c38a862d09ee0744254865b0a76141c079826685cf24a43c240418082388c2a389b10aa60b9a2a3c2e70c5a16442a34173991605cc00e4041808213b630b85690039010671180410ab6154c316860304ce05bc276800f1485154e3168552808318b45f1826709da003c020456b8c2e15a62568c7c825313c409480290671159e273825c8ac70ce400e44578c5a163c22b8bce8ab7163c2abc591134915562c88872849f1fcc12745538b2213a4133454b90a6139442b4173805205ca25fc4e7133d05ce1f183c90bce05cc21d445788ae097223bc8e109ca2392237c62d0bde20fa21ec305012e152a084cbcf021217fc46c43a7857a236a16dc43905b60e9c11b434d980e21fa199c1fb15bd0a0626c81078856007207fc10701fe1102131c61706f20072020c47714c9003e30186190eb21cc45be820b0e7e163c3ab8e291c5e18b450e8ae30082003a11ac1fb03f221320fac4e50665039e4e88419135101062c78dd30eae18b430182bd08aa2872007c0410e7a15043168603057a2cec0fa823704c60d34073800f08de1b0c21e84bf046a1cd4140861c81bb163c06e455191a6256c1c2886281bb2c542a080dd048f07cc1ae82468a8f139c1334481847621fa1c0c611090101de24b8076855b0c14156414d8b720532009c1e1002500a6014838086cf18ec1b343718a8e0dc22a5c4e50ea106962f881a482df13940b74069835601a20a6c6330299004e00b801287d30fa4449453d92ea0e144354247836a318c12343e9911e0fa424d88a887170d8451a4357947a157c60e405386ae014c1c544ab86c60d844cf44558bde15045e78455095508663188129043114de4ad84e512d5120e24189af09be26c20a5c10309f6052a298c4bb147629da296c2651579147646a849711a50de61bc83c8872f175c1cb4519936613a44d24517940a13944fb45158b262942286c4391615142e3168c5b092e2a42284ca71092e2a3a282c91d121d140e4b6849712b913d645284e7118113ce2fc8b9c89db30a448584e911fd13ae4aa84e912c5136626c894d09d2256226dc96f09ca257a26cc4e709ca2522054c11b00ad029e4b9849712c5029605380a50152074c19181e886570cac433858f10d50cae2c9859712e90a16142832b1419108e615842289ab18ac316897a897718443e944b58b32164446444b198d6071a257c9c709ce269220dc33f0835116e4ab84e312910cfe2e1845a8433111c10c41c98cba0cfc1a081c9085d04ee09d814106810d661ac88a709c222d224ecafb0939018603087d080a301340288188835313ec0d444a788762d72251c4f70cbe387223ec709125211f224ec223051609aa152c223054a2fb2221c37b087f11040908168806712b4019421f8c2616ac10f85708853226c24b889687a71974183833107a50bce2f485db05e50dc61b88e1887b30f241b8843e85e70bd41ec82f283d70a2c0f543d988062a12030c061078902c62ca80b0874313ac325437f86062f0201ec44700790dbe0e28340866f0c0419b4369884e10cc05e40fd89f20dfc1ec836906de03f21bfc4f9088610a407e837f074112162ca89c687e309ac1f8826c8903179c240856e8907138427289ba800b00143ff8e9905a911fe006828e88c317fc26f846080230484008447d8a0e2d9223dc2f9096a04da047c21d011d11de27384e5146111d66108a1c88e718ac3168a9688db0c6405e446b8256266a082c4f30209118e24e8ba487b7141c1ed412b933a265c4cc85410b1e17fc09544618a02292a0e6c58f0399117e32f81d701bd0aae32f8ed6826f075c5888137055510262048464825704ac46e42b18562)) (q (ReplayFast.packedGroup 6 0x99c035897708f628920adc9ad029b16541b9404b89d2012a08acadb181608c45db41138012197415981cf022606e2037c58f0b2a0ccc4a8404b8b2a2f7200fc04b0082249c483801f124601dc7118912803f012c020890711d2197c4938595003e244c1b284e906962f3c24981150a71012e004804b1d561d7c180865d056601bc4744113860e3d1c269406f9e8e0732031c3cf0541012e02088e680130104004806300de012c1b9406f80820024031804b120e0f94037892309ce05340ee825c80df018c037800903be044c1c288828227244c42e890706ca01dc3c389230e6e160c0898493022b0be409b411389d20d94646841880c70024031811300820d6c75587590e6207ec0ad855901ea0d7429241138012044c755875b0c5617bc4288595022a2c0442b411590a23aac3ac87310862213c48b88e880c70024037804100c60c4408a83c680c7018c089ceab0eb21cc41c388e880c73aac3ac87310bfe21444298595050e11ec031400980822754020862b0bfe21ec1ad88e704ba12bc02081131d561d6471781f700120b42089c3d10a320b22037c04100de0cfc089804b07ca058c1c288ec82c7053427a820710b9044e020806f067e17fc089831106ad044e020806f067e3aac3ac8e2f022618ac1af816310a10d7e020806f067e3aac3ac8e2f022617fc315856701de095c42b433f86fa3aac3ac8e2f06be0cfc44e435f9d561d6471785ff0c560d7c2cc856701de246c56f896a86bf22ec273835e80c7018c1b280ef0ab101be0ef806e86fb249c4bb83f7118d01be037804107d20fe41be878707b60d941c2890687f321b445288b30c06106424c843111290fa64938977118e29bc1fc8499086228921edc38512250df62ae875f0c360e1429c42db86ca0d8450d406f83be010475587590e620df416d83110f0e10c403788a111f501be62c806e85b73aac3ac8e2f067e1664164833f09d20b6c603890c86fb3aac3ac8e2f06fa044c1e3428786ca0a1c2ac81fb109d0f1e1b982c910a613a4428437d91562274274835f86b60b221abcb8311d10cfe4808c07129d06760ce8559155614142848eab0eb20c440ad84591159067607781f903f60672109c6170a6a0c441f441bb839e037a08ac04106b5044e2cb83db0b2a0ccc428410997762f6c1168ae081f30c0c13f409d860a0422035c4e909320d7c19f40418e020d1c02082130672322c1f183c70226176c2f485e7060a127408a80f905ee2e842144041868e06a41e481bb068e0dec1ae83e3191617a42ed806b0abe010404e406b8bf200a4278806b06f9027630f809d06ad114e2998c1c885311a4135433f8bde0cfc3ac86190b72291219fc70f067d063e4da8591133d01060208429031e0972227c0bb1c710f1e38083c688370c0c17c8ea6878f044c17c811d05e50dfe27d837e85e70bcc1f142ab85f20aaa131c3c717e63072089c00f04c61c0408980be84c7098c380844f0836157c51e83a705cd113e278800f086f18c4279441b88360c0c007411384aa105c089442391d218b4173441b8bf23dfc3c443f98c061e4460341ad835a02f21fbc1f700350cfe19f84c683eb196c0fa4179893205e21edc5950b2e21821e8c9a50b3221ea1d3c481047615521d0c8bd0b1e22ea0f8c44103e20fe20f6c1ed088202b4111437d88820fe2026c04d0a590b9e60e82e704b90d564ba895f12de01dc4a840e781ce26d21a6c40304490cae27e83d0848309041fb42818be21afa025c04b050107762dd81dc85cf1804301850285b7256c274894e856b13944e342ad930a13944c0428589d226c2140ca4f0b32231a123cc8313c106661338198848309041238a6c8493204c252878e848f0d7c1b18a4c84830d841b18a3683eb18c41d041dd8be220ea0c7c62b0a1506362ef85eb1bed05fe4bc861a82bf06340c7815f0cca05fa022c0450ae9069e0d38f1e83ab179c2ee8422835f02ec77641738be207720aac615095204741ed41098c6213c45de40418c0217fc284400f801e10b4084400f82120104007895102aa138c27489650482257a0aac041001e042430b8155035e25d20aac041001e25442ca8041001e2fec26a825c8213003c020896f0c2e388c26d815512a2042400e800f0082388c4af88e90a7a27b421e80f517f6172c60682ac82ab003c020896f1c46257c30b807712ea0074084ce23001e01044b7895f092e15aa053c5070e12111c1734041814e06ec0078935014e10b400780a70082042425481d102aa252c22d415589ba141c32d853a821324b423180f506ba0422020c00f014e05cc21680410c5a17bc164825d098216ec2ae896312aa05544bb4173801e029c21680410c5a17bc60487591d562364081c009078d029e0b9800f014e075408186170501040e007837d02060d5449884df126507560b98635001e07541238e230a6e14742a881f504ad091e0ea81730c6a003c71185370aa215040fa86dc83ab05cc31a80a7001e0754711853706e614720eace230c3e1d6439f87310c6a14dc2a086dd034b091c105417382e60a1405341739c46003c3168173033214742c7824882e7388c053800f0c5a17bc30f87590ec638bc26385cd0b1e0cac4a0896b11ae256c21e845d0b9603d422982ca814f003c0ea800f1c4605cc0d28591001e029a0b9c4ed001e05cc0eace2309b1) (ReplayFast.packedGroup 6 0x11c1e483e30e020dec08f8101067a0bcc09081ec8203047c1f187010792011c080832f05d605a2080c101013606f4020870113b20f8c2f085e7008e17e40f5815b015a02bc42085ad0b3a05620adc70107c6047c22183c8823f109c0c3804707c615243808225065e17a4159831304860abc21981bd07920dec21885db0082026c2fc815b017a05a4139811f03e1061e02383e30a921c04112833d01360bfa0adc7ed07c60f241bd81f90881040602381bd07921c041bd836d0082026c1f18549108e29642208101044a0cf4197842707c2061c0ad81f98bb6179c08b8794830f0abc17f415b844a2a6c4ec85ad0766211c14f83cf150e143c1b4410187921c041f1837b037a010404d8847087d011e02383c907c60ed41bd83c1178a056c08b8440808f0404023815b08820efc70c4043801e0bfc021415b877212b47218e190bce2f1418581228087010c6c940118042009c0084101877e12b408b8e1907722f1202dc4031475015e5978b2d0c9500e602b8101007211dc15e82ad030e080c02d405782b609bc02b4187939e13944dc4057840e041c02b822d00720e1423b415f854607dc31a87590ec618a4717815f04b1040624183030072092c0c3865d04fe08145dd80390496040407784e500a9061e241863109ba13ca0adc92f09ca24ca02bc2b5136500e610381f9045a061c109830509ba01bc02b815b03e60c6c00680390c621bba01cc6350071015e31a8039060a1374318805703e60c6c00686ee80af18d412b8b7100ad00e61b9803882b718d40ad4057888e047402b4213805a271c2728212845b26dc27289cc842b1c7400e4213805a26ca103c207050a268a103c4e5097d080e18482ac83f317dc26e865503f2080c19a86310905080e13f835883f30c140c3c87509ca21e20afcc1105a20b042e688f71f1a06445d784e50a5503ee0af8180805b17e404b802d01f637ac2f083671c3103ee31c80b389fa0c145408106805b0dc405980fb005902ce27e83050bf2021459f80b30ddd03ee1b88107038607e404b84fd060a03ec0c38165013e0cac6f78003150107e60f782b316ad07be0f7829504a907a62f982cc80c7033403140e181c2192a0eec0ff0039074e0eb84f7060605f4028833680cb10d403f8064834307a40e980bc833b08140cc8bba83370144101419983320a440fd885a83330a44462417983e600220b6c77d0dad058e11a88f103ee222202ac8ab03ee2432027c055009e01b20aec12902c630720adc2570889052e1bb801c825717d434d405f80b2017c66040c387d60b4204fc75d0eee09b2018c37b06da00c421d406980d2027a016c03b005a08041ec40318242030c018822281230a5c04840c38c2a030a08ac2c50d49044632e86ba81ff1dbc07f839a821b38641f1805502b902c62f880b0820307e40fd854a81cf07ec0fc885481870b140b640b586060c641b740a586c623ea045c303039e022a02bc6170a6a015c2824095889200b2048c31f0219021e2f5815c80df0014007403d81861b9201cc9151892242a002ce23039e01bc002809709fa09ec15981b90e5e2d5a002c06f039e001400cc65d1bcd001605a806f0cba37a4080803d060e06cc00c80050b36134c04380950c060662002c10100de197401e830309fa00e405c80b501ce022c2a7820506260294215809100e60444562802b000a192c08a8331184904561a281410229044618184fd0cba04442b8403d860601bc32e8101016e091405c80e7037600f42d884fd0222153c1028571084200ac3ff8f050c9631cc5fa8c5d177616140fd88e882231764348410180de19741898101156a1a741914101884a07a2073c06f0cba02d42a78101022203e4612865d01f20c0c102814b03760f7c095836b027a04ec07341018a9e04042cb83a1092e22ba0a5c65d035e0cc450485b482570c4c0a581e8822325e430c87590e620444095414b8cba37a427e83dd082a0f2a095cb7d11d20e1443f41118a9e03bc0fd81a11892108a080c54f12f22b440ce408b8202022a073cbb717aa08b456d40b5885a01ba048c6170426278a037c65d0a9e01bc00481bf07aa1b3c159819b037602440d7852f04aa04440a5408782f22362037c65d03ba0acc00481bb03e60c1c043806f02b601da037c54f0bfe3aac26984650eb21d5c20787311c5e38a45be88e906aa01bc15e82df059e2dc417082150b461d1c75880b4810f0774159865d03760c1c00481f30a9e0c0c27b81d700a20cdc21880870256039c1038759164e255427583ae840f1cc47178b7d12f62b7c47440e78812124c07341dd8a9e06fa0e6c38510e9039e2ff854f01ce12ac5e741bf840a00220d0c5971095066630d8759147a06fc4414179870a21b20b3c36302f104a62f781290b7616e43e64113883e0c7203bc923122601dc483410389fa0982075c18901d614ba048c09106fd01ae0cc8c1c803f07ec00d4009803e0104089800900d6040c0b383a514ad059e0d0837282c7124c1c7410389f6293c2398be90342098a035c113003e056c089800902ce01045278473151a29bc0d08412801301ac00f800903f6075c27b865f06020acc05f817d086213440dc80cd08361cbc149820d06461d241f681da80d7197c089801f0082293c23981a100d6040c271810514fd01ae0898041149e06842398a6f09d2))) (q (q (ReplayFast.packedGroup 6 0x10a050c6550c1a2e1c19382a508f2026417b8777044216d204ec081013a028405580ad015e144427882dc813b007c5c5809d05fe078c00e409d971600742568339008e045c0768150804f00440bf401f8166027432e83010ce617e401d8255082e007c219842b0242009a059c01f0ce60ce4219803b04aa10ac20b81ef017e02cc0a7829b064628240b08545057e0e5c0ea89888167105c04e865d060217e4013c02701c100a631880b30051029e18482bd0b9a169c33b832915be08ac70b408f8c5e1be2026c04d01a22bd41e4407180221d642f784c7059218bc4e240618dbe06fa029c49b13610046008842d00e2018475580530022187c24980a71c4629040478a15145203f450d408f893228e453982db0755018600880810c3e3aac4cb849914de24b4231830d085a0182038c4310021014e00884310c36180430f8eab144e12647118a708023388c30f84930c3618042fe8eab0c2e278c284811d00220e8c592808f0f7e07fc2ea85e3088e0e0478f81a70156100403889f9078a10ac0294155839a238201ec635065a0ca412c8191007901e603c8526829b01e4353414580f21a3a09fc0791d9103960728222825f111c03a40a586c20292095c4150359027632e809c824f0204102407d863204ba03dc0f5025501e63f28127028a1cf43a0875b0c6e187c105849306ba01e43b5807a80f30514093873d0e8218dc105835d029a0c94007875b0c3e124c75587450b3e04fc03c807d08c611f40b4413f824e05140a68325001e01e403e87e50e7a1d043a2875b0c6e167c755861b0c3e082c249835d17a601ec410873302aa04fa03dc07d00f600e42bc41278fca05140ac87410eb63aac30d861f107218043f0815d0926051438e812710161264410415982b21f840ad87df02bb05140a68325001e1514380821f00fa01ec354816d1afd056e0ac87e10fbe051430b821482b301f403d85430b1a162c41c85930b221e740168816829b056c0a2815d02b20534755884282bb05640a28eab02b607ec3d8415b828a0564755883902b205140ad870102b9056e0ac814501022c0c3f0854502b620cc6ea880b0e2212b43db85ab00220fea0adc1450bfe056a0b4c8290e6620820aec61b0c021f820adc61b028905663e581590eb21cfc3ef873d0fc905662fc87591e9a01e403e87f10cba020400584cd01f21f5a0a6cb7d153a1cf20a2cb8b0fd500a60148562826f077401c41359c4600e42cb838500160b24489849708a504be32e80df0341048618b846c80c30d4428d40319f2209c2008c6150bf20e8c03084bb0a8a29dc008808f006210ec17282eb01560dd478f8488812b0e7c11480950919037e0e280de8233135c14085a70381044e5be88e8803f00ec040801e802b138c2864011802a0042047c54d011d043e127803881ff174431e863b0c72275c0cd8265055206ac3188f8b041200b40b840fd8be20fca030c06117fd030e17e84b7026d026e2c783948083025c0e9401f805a007a013c2b3060206e40bd82b0803f095420b865d0d2e047c23481b88027150c1fa400b804e010404d89cd003e271c00582531361002e020809b139a007c4e38b5d0a8a009c38e800b08a214c400987b6803f002c499801f11c9026e04d80268083002c47280271392026c090400b804e002c04d89cc8017239406189c702261d6471789cf0bfe01040f982cb0b92002a061c0fd018600e4013871d1346273c07f82c881fb030c01c89c90c02043c43c80fd04ba18b44e5410f9392180430d87591c5e030c01c88e5139e0b2402081f30596172400589c7005a268c07fc5911395010606180390592009c21589a300821212061c8e5004e043c4e680ff0186271c0a681139d56273a061c027021e2734472825306f227240f98601018503fe01387dd022603fc4e34113804e043c4e688e501b6009c08789cd01ea127c0138119127e268c4dd85950c5e0572087c60f096503f62c989ca8017009c005842b1345009e5c5801d0fba271c097810f139a01bc09a8493132203f42fd84f9002e009c16183bb023a0c341718219043a044c1cc4135938e2394097810f139a051407a8159130a0e1430f88790eb21d8c39885cd089a07cc09a4159839e2ae44e7831110f105363ac81fb17a105160fd86cc826b2df44e5410f938e043c17d8995138e239409789c9026a13e4479853f0942051209ac9b1007205cc4e5412f91ca04bc4998995138e04d44d1412f825e09bc4e6413586c216540fd8ad5066504be4d188e5029a271a090c121139a24cc10b856505fe006c6b381fb069a271a090c9cd126604841fb88788243273449982170c0604bc16f83070cba159415981350372050c00d825b062a3582087c8e51266043c4e5411f86020acc25840e98a820a02042c2691c9e09aa040c4310506007203ac5f9105d017e1f288c703ee249a018c11d0062017c30a81e305e9017e0188d6705a6011c040808300ea01fc0428cf1198635dc6d18d35018209f4510811d0b6234946d7819501d20e72018c101008e0ea40f080310aca0e8c29882d300be047c040808300fe02146788cc31aee368c6ce8d35018209dc20286f71d8e383c2338d2505de364c0cb808c823f17e4018854502020784298804705aa2f94253403182020e4457980ad03c200c470c81010722392c2f487788203) (ReplayFast.packedGroup 6 0x443ac80631c4607ec4da836301a9018e037801108de1d6202fc06f00221d6439f8731009623a4089858f0a820692028c057000d012e028806300a2388c0f2805f0bde131c01c884b10ea012c216887280a304d402f823d085a0142031c58f10fd017e3ac801100dd0176218800480a3388c02888df00ba244c1b284e90251017616484e902a901462ca8597085a2142020c1cf001e073c0e88e230072070c0db85ef002204743ac87610eb6168402880410926125c62d84bd136602c42c7815500ba112c22380910272040c51a405d823a18547118039091613fc28f405183a2002a020c1b703a2388c00887610b4200e429140338d46002a006c00d12ed008601283030c7218c431d800700420acc18d826b039e106c1a18345035e1cbc18e8b05030604f433540218c760c0c0e780330c72073c31d8631004a0c0c192841b068606bc7278021063a025c12f8b050082060407d823904360b5c1508eeb1e420174203823e8083073c31d8631060618e41a18025083606bc18e834500a217642f187f902621e52019c26501fe0612012c1d70cbe13dc18180c303be10c400f804100be090400282f9055602d4012803280bf007c21881df00820e0c01b81d3019a093202cc65d005501162fa8768800300040224057800203e202ac00103e9010e00084a2806f00040ed4035800237aa019c001055100ae000864a803700042f38086802f0d1c002c00f1c46000401584fd01160c0c00b801b000a01d4102865d0c9609fc23987f9041a001c16a80550512017c21c84e109323aac11b8c3b054e1d643a48f4d02ae133c2bf848e805706fc00bc00513aa01d40158e2300a6000403a802b0eca1d643878033000a197400b80f9148626c414e80068067025c0458336805700ac02081d7060200cc07a8719004a103422f83070812124c1e9403380563aac3ac8e2f0082006c002893502f20b3a015c00500022a5c27b81d7060207d40ed81b9000e00840d7842d160a018c527401b800a239a00bc00106061974230827f000f2e2c4e280171386003c4e1800700360c44471401b9382001c2c989c300e2006c3ec81371379001e4e089c310ee00ac00d89bd001600b41088006805727044e185ff00221d6439f873110ee026c3158e2311c6268402589ae802f270c0158005002e0acc32e841a802f00144e280110eb21cc42a780e716fa005c089402b938627144de801f0bfe18ac04087d91382002c43b81dd0b2605bc4d7402386c601d200dc0811379005e45b831114f9001e16485911341000600d80070786005c0008c64802f309400386450c8e18fc00b401b800e03340038c25027a09d46128143000d005e09e8056800f2b840038c0f006e001c31f85b50532042c00b859b09fe001c323802304d62eec2fc85f7033219bc02f40178b9e1754019848715c2005c03a80330056006c632402b8056005c57085f90bf60d445df80348067005c61286450bf2191c2fd814700660e0c1fe8141031100d61188bba8067005c5708c4500ea0eb4003863f005616d4628822f04622f6c0448bba8057001c6074017984a2b8401a8c6d000e18fc2da83bd076e10cc1d480cb0086005c6008c0517fa0d24205819f07261bcc7638e8d0066031c0158b8502ea05ac58f80cf16cd00ce0cf8059000e02340198be105d609a200bc059019231442058c45186e1bb40cf8279002d00d62e785d5090e173c2ea848b006a31b2021c2e90246053a01acae1006a30940968b9a806f08bc5ed403587fe00dc6324033800e067c03c813f04f22f0a011c0070bf2191c0f080228057001c06480c115f1008e1f8820480370ec462240178df60512003c00700560be4612400d8036249a003cc25001a00ac15b8007055e174c00b80c5017a046c0c585f9040a1914323863f0bf61754198833b039602a401c80750046014c5dd8b5518ca2e6c61b828900be03bc09d8149061e076402b8ae101c6031c0a64023801a008a015c02b001a11fc2fb82ff0bf208145d3816305120c8402f8309182900ae2eb802b051a0a2c346402b801a25a2011c5f90bee067200bc5f9001a005c041807f0d9e2eec5fa8b0d04a2068c3cc879f0f2e167463940178046005c2e785d70bee00ac0198035012610bc14682f7008500d605d84150986032a019c023024a04cc0158023002e173c2eb85f70baa03642438415083a10bc34682ff006900ae011800d051e046c01580b90c8e07240d980d9019500ae01180d7001a046c05b86450b9e191c2ea813d15da0524245812b0305008e00680170bf208140844017801a008c04c828b0446005c01584ad0bf217ec03a8389188a2b8438383ad18a1008e14585cf0baa028c06b8017004601cc11382b9023a38dc019812081330a2c00682270516026417c89688133175c0a986ff0ef101d65c5801d08d501ae037803900d5014e24c8052809f11cc263402584ca0022010c30301d609ea001c03b003e027401080ab016e02e40d881b30a1e1e040018025008617e4086868d0a8a088a012c6550c1a2e1c5a58471013201d416c4021813a02040108545018a1444318812e8043388c182803b00420f24027806d02020ff40784021860a027401d801f040202840568021004a01fc3f680e5013e1a3400740ad8102007c04e803b014202b40148510815b02ec2278af30d1a)) (q (ReplayFast.packedGroup 6 0x402084bd1c42001c1654009885a000c0408001040a017c218805d0706355a002c009009600140f980030cba00040208303040a0fbc00c8055039e0d041a2804d00f60f5a004c005000600040938038800b002401c800500ca000c000800e800b00140018001000d00160018bab000a0c0c27e8058800b2ea4004803900ca000c00080410066005c00280288013000c040802f1756010a002c00500ce013a001c0030095001e0f9806500bd000e0038051001200e4001866d0082015400b800b0052131c26b86e70b4e00340f4811d01ea00440158f8d03ee06dc0188ee5008e0012008c05518661962003c051001200e4001866d0082005c003800d80aa00fc26b80a7004d001e00381e901ea004402a800d000a00bc018400d823a1854182803b003a078c03284ad0672080404a844b002a2014012801a8013005c0258081000a000c02080090daa157401f8013005207f4265800c8013014404080050006010401f8013005207f400482cb0e720e32009c0810c56001401b800d0042150427081fb050100262d285cd010218ac002851303fa2b0401880f709d20a8c01e400380a2005c0258055008200240118039008a14a4016803306ba0d940028b5d00c2003402b80110026000a016c02d085600d2011c081000a10c401140098cda01040048049000a008c218800a8093020403140098052015427284c70d720d7400488c30f16009c15d82a317ce0c1c346820f046500260f983c900bd000e00180090ac5010602080690065010602080050b1e003200cc14b00323862020c02d00a5003e020800f000a017c02d80230856012202dc00d00aa03a200ac05b0229001e003806900d9001e03680070c5e137427d866d0ed21c5c035806f002a0032037c4fb002d01b627e803280d713dc003803f0a02002a034c59100190196080801c809f0d94018403580460012018c5f1023100be00281fb009500ae24a8074804b12e4288400789e2001a010c631000d006e01785e30035003e00685930b22163c007804f005a001200fc2bd004d0006012800106020acc00f865d004200d40e781bb023e071c069817700620f5439180688003095400082b30cba109c50481b90602008401580df02f60b1c1764001860219cc159865d00d6095421984270b5602f401080df038a053c03283a30c22063424484910bce0214000406b886609542d58673084e02f4159807c80b70594003405380b6041c0294005800a274a033c0050521018e00289cc80c300144ec405f800a0662024c00500910176002824080b700141e64057800a091a02ac0051835014e00288a280a300144c6404f800a2412025c00511d501060028910807f00144f04033800a26aa014c0051101009e002893a802f00144db4011800a1fb2007c00510b5003600289dc8013079c0034005801e004427d8005086e005c00280110012002c228800f0c2e001c26f801f003a00fc0064017800a00440d480168023001401385450022005c388805b0975009e0138011001e00140888016804f00440048039001e001400f865d005200cc013803903ca08ec173402790fe009c3af8561110603cc42f4033806622b4464889f11961324028403383ca00e417384b50a2900a60f2897911360972008c00f0cba0014008875b0012185c2f78029003a015c35d800b000e08ec0474029800a003c004865d003e185c00e80570d76001c005887f10ea220c2648872801f001430b801d0066003c01f8305005a00a40c7403f885609240ee8896801f001430b801d0066003c21583a6801f001400480330c2e007431a800f00221d6438780030016125c1a78b508067003c30b8009000a0074019800c80532cd40ee400d80221d6471786170bde01c426382c90fce00a400640338072077436f810e801b171431688cf182214ca004c081000b012c2f7800900221d6c0068007000a00cc03389a4800b10b4002400d800a10b402580050c6200dc00480110eb2196c2f7835b009e041428c400980ba00160058009000a00443ac8053001a07cc01f804b000a00443ac8e2f11ce0b2c2e5843d1c4626ca01fc04b0bde0102006c009000a00443ac804b0bde0104004800500a60c1404b81b509fa05f40368f83007e0b0c34640098856003402585ef0012003c0088759008301044e889a50b22013a020c04b095d0036029800d00221d6402585ef1c4600e4027842b009600ce2ab89d0801b07cc182804b001e19741598057000e01041a1800d060e00ca029c04b0bde014c01c8055001e00443ac805f009d015602980390096197402b805500be01c202ac04b08e6017c035405380a60014030800e80a7012c2f780110eb6002c02982f1000e017c047405380221d64025805507ce014c02fc0dd13a1014e3ac804b08e617bc263804b10f6014c4734055809611cc2f7835b095e131a029c04b02be261a025ce2300de00443ac870f00e601d4025800702ce017c3ad85ef0822267a025c07300ea017c02580a503f6018a025c05f00a601cc00887590e62082c025830500aa26c403a80110eb20d4c51a40538096017c182805500e601d402980110eb21cc42908193135101ce218803900be01cc164837300ed01ce2c7859500be26a2031c0110eb21cc402f811301aa0d8c3988b7d0716035202fc05f01b610ac03a805f00de) (ReplayFast.packedGroup 0 0x5c58e2300960024002800305f2007c02a80390cda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29104 : (runProg 6 (evenMask 217) (s29104,get4 s29104 0) p29104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h52 h64 h76 h78 h84 h90 h93 h104 h107 h116 h117 h118 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s29104 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4490,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,Z5630,Z909,Z909⟩,⟨(R Z1975 u118 118),Z6502,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5233 u29 29) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5828 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2226 107),Z6724,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3375⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R Z5367 u90 90),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R u126 Z1541 126),Z6068,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2404,(R (R Z7126 u52 52) u116 116),Z2404,Z2404⟩,Z3665⟩,⟨⟨(R u78 Z700 78),(R (R Z5511 u29 29) u93 93),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1757,Z6300,Z1757,Z1757⟩,⟨Z2731,(R (R Z7683 u52 52) u116 116),Z2731,Z2731⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4587 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z5692 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2022 71),(R Z6555 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u71 Z318 71),(R Z5264 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1187 20),Z5898,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u107 Z2271 107),Z6786,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3430⟩,⟨⟨(R u107 Z535 107),(R Z5401 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1604 u127 127),Z6128,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2479 u40 40) u64 64),(R (R Z7246 u52 52) u116 116),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3754⟩,⟨⟨(R u71 Z733 71),(R (R Z5534 u29 29) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1797,Z6352,Z1797,Z1797⟩,⟨Z2839,(R Z7756 u28 28),Z2839,Z2839⟩,(R (R (R Z4258 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4716 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1049 u29 29),(R Z5731 u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2115 121),Z6616,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z335 7),(R Z5297 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),Z5980,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2304,(R Z6841 u28 28),Z2304,Z2304⟩,Z3521⟩,⟨⟨(R u76 Z588 76),Z5437,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1655,(R Z6194 u28 28),Z1655,Z1655⟩,⟨(R u57 Z2512 57),(R Z7450 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3805⟩,⟨⟨(R (R Z784 u12 12) u14 14),(R (R (R Z5562 u29 29) u93 93) u117 117),(R (R Z784 u12 12) u14 14),(R (R Z784 u12 12) u14 14)⟩,⟨Z1859,Z6404,Z1859,Z1859⟩,⟨(R u57 Z2942 57),(R (R Z7821 u52 52) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4346⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5211,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1110,Z5766,Z1110,Z1110⟩,⟨Z2161,Z6672,Z2161,Z2161⟩,Z3318⟩,⟨⟨Z387,(R (R (R Z5330 u29 29) u90 90) u93 93),Z387,Z387⟩,⟨(R Z1364 u28 28),(R (R Z6022 u52 52) u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2354 62),(R (R Z6915 u52 52) u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3608⟩,⟨⟨(R u78 Z626 78),Z5471,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1724,Z6242,Z1724,Z1724⟩,⟨(R Z2611 u118 118),(R (R Z7586 u52 52) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3863⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5586 u29 29) u93 93) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u117 117),Z6450,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2958 121),(R (R Z4403 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4510 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5634 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z6512,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z268 u14 14),Z5241,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1158 71),(R Z5839 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2237 107),(R (R Z6746 u52 52) u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3385⟩,⟨⟨Z493,(R Z5374 u90 90),Z493,Z493⟩,⟨Z1560,Z6086,Z1560,Z1560⟩,⟨(R u107 Z2432 107),(R (R Z7161 u52 52) u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3677⟩,⟨⟨(R u78 Z704 78),(R (R Z5516 u29 29) u93 93),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1762,(R Z6310 u28 28),Z1762,Z1762⟩,⟨Z2741,Z7706,Z2741,Z2741⟩,(R (R Z4197 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4647 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R (R Z5704 u117 117) u127 127),Z969,Z969⟩,⟨(R u104 Z2067 104),(R Z6568 u28 28),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3124⟩,⟨⟨(R u71 Z322 71),Z5270,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1206 u56 56),Z5954,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z6804 u52 52) u116 116),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3446⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6154,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2487,(R (R Z7270 u52 52) u116 116),Z2487,Z2487⟩,Z3762⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,(R Z6363 u28 28),Z1818,Z1818⟩,⟨(R u120 Z2857 120),(R Z7765 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5193 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5737 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6628,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z340 7),(R Z5303 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1296,(R Z5990 u28 28),Z1296,Z1296⟩,⟨Z2316,Z6857,Z2316,Z2316⟩,Z3534⟩,⟨⟨(R u76 Z592 76),Z5454,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1663 1),Z6204,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R (R Z7484 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3823⟩,⟨⟨(R u76 Z790 76),(R (R Z5567 u29 29) u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1873,(R Z6412 u28 28),Z1873,Z1873⟩,⟨(R u57 Z2946 57),(R (R Z7838 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4370 u29 29) u93 93)⟩⟩,⟨⟨⟨Z141,Z5217,Z141,Z141⟩,⟨Z1119,Z5772,Z1119,Z1119⟩,⟨Z2185,Z6698,Z2185,Z2185⟩,Z3322⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,Z6034,Z1373,Z1373⟩,⟨(R u62 Z2365 62),Z6984,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3616⟩,⟨⟨(R u78 Z679 78),(R Z5487 u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1735,Z6252,Z1735,Z1735⟩,⟨Z2633,(R (R Z7610 u52 52) u116 116),Z2633,Z2633⟩,Z3873⟩,⟨⟨(R u65 Z849 65),Z5598,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1933,Z6464,Z1933,Z1933⟩,(R u121 Z2962 121),(R (R Z4414 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4534,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z918 20),(R Z5652 u127 127),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z6528 u52 52) u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u78 Z287 78),Z5251,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1167 71),(R (R Z5849 u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2241 107),Z6752,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3412⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5380 u90 90),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1574 u29 29),Z6100,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2451 u127 127),Z7179,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3712⟩,⟨⟨(R u7 Z713 7),(R (R Z5522 u29 29) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1771,Z6320,Z1771,Z1771⟩,⟨(R u62 Z2780 62),(R Z7738 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4670 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z982 20),Z5711,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6586,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z327 71),Z5275,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,Z5962,Z1222,Z1222⟩,⟨(R u76 Z2281 76),Z6812,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3472⟩,⟨⟨(R u76 Z580 76),(R (R Z5423 u29 29) u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1637,Z6172,Z1637,Z1637⟩,⟨(R u104 Z2491 104),(R Z7358 u28 28),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3776⟩,⟨⟨(R u71 Z749 71),(R (R Z5544 u29 29) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,Z6370,Z1833,Z1833⟩,⟨(R u120 (R u104 Z2914 104) 120),(R (R Z7785 u52 52) u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5197 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z5743 u117 117),Z1082,Z1082⟩,⟨Z2136,(R (R Z6646 u52 52) u116 116),Z2136,Z2136⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6000,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2334,Z6865,Z2334,Z2334⟩,Z3564⟩,⟨⟨(R u76 Z596 76),(R Z5460 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1689 65),Z6220,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2581 u52 52),Z7515,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3833⟩,⟨⟨(R u78 (R u76 Z797 76) 78),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1885,Z6424,Z1885,Z1885⟩,(R u121 Z2950 121),(R (R Z4380 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5223 u29 29) u93 93),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1128 u118 118),(R Z5782 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u107 Z2216 107),Z6708,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3326⟩,⟨⟨(R u65 Z431 65),(R Z5346 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,Z6044,Z1389,Z1389⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3642⟩,⟨⟨(R u78 Z684 78),Z5492,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1744,Z6268,Z1744,Z1744⟩,⟨(R Z2661 u116 116),(R (R Z7632 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3877⟩,⟨⟨Z859,Z5606,Z859,Z859⟩,⟨(R Z1950 u40 40),Z6480,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4419 u29 29) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4562,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z5670,Z928,Z928⟩,⟨(R u71 Z2016 71),(R Z6538 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z296,Z5260,Z296,Z296⟩,⟨(R u71 Z1174 71),(R (R Z5865 u117 117) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2256,(R (R Z6762 u52 52) u116 116),Z2256,Z2256⟩,Z3424⟩,⟨⟨(R u76 Z525 76),(R (R Z5396 u90 90) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1585,Z6110,Z1585,Z1585⟩,⟨Z2461,(R (R Z7213 u52 52) u116 116),Z2461,Z2461⟩,Z3735⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5528 u29 29) u93 93) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1791 u43 43),Z6340,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 Z2792 62),(R Z7750 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4691 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,(R Z5716 u127 127),Z1027,Z1027⟩,⟨(R u57 Z2089 57),(R (R Z6596 u52 52) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u71 Z331 71),(R Z5291 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),Z5972,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,Z6831,Z2295,Z2295⟩,Z3509⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1644,Z6182,Z1644,Z1644⟩,⟨(R u104 Z2500 104),(R (R Z7393 u52 52) u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3783⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R (R Z5550 u29 29) u93 93) u127 127),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u104 Z1851 104),Z6392,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2938 57),Z7812,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4322⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5204 u90 90) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5752 u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2151,Z6660,Z2151,Z2151⟩,(R u126 Z3303 126)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5326 u90 90) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1358,Z6008,Z1358,Z1358⟩,⟨Z2345,(R (R Z6879 u52 52) u116 116),Z2345,Z2345⟩,Z3570⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z5466,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u65 Z1698 65),Z6232,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2586 u52 52),(R (R Z7550 u52 52) u116 116),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3859⟩,⟨⟨Z811,(R (R Z5579 u29 29) u93 93),Z811,Z811⟩,⟨Z1895,Z6440,Z1895,Z1895⟩,(R u121 Z2954 121),(R (R Z4392 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5228 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z5821,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2222 107),Z6718,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3351⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z5361 u90 90),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u76 Z1426 76),Z6058,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2391 126),(R (R Z7032 u52 52) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3649⟩,⟨⟨(R u78 Z692 78),(R Z5502 u127 127),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1752,Z6292,Z1752,Z1752⟩,⟨Z2665,(R Z7651 u28 28),Z2665,Z2665⟩,Z3881⟩,⟨⟨(R u20 Z877 20),Z5615,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1957,Z6492,Z1957,Z1957⟩,(R u126 (R u121 Z2996 121) 126),Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4494,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5631 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1977,Z6504,Z1977,Z1977⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5234 u29 29) u93 93) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5831 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2230 107),Z6725,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3376⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R (R Z5369 u90 90) u117 117),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6072,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2409,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2409,Z2409⟩,Z3666⟩,⟨⟨(R u78 Z701 78),(R (R Z5513 u29 29) u93 93),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1759,Z6304,Z1759,Z1759⟩,⟨Z2732,(R Z7693 u28 28),Z2732,Z2732⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4624,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z5696,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),(R Z6560 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u71 Z319 71),Z5266,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1193 20),Z5902,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6787,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3441⟩,⟨⟨(R u76 Z573 76),(R (R Z5402 u90 90) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6130 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7254 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3756⟩,⟨⟨(R u71 Z736 71),(R (R Z5535 u29 29) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u107 Z1799 107),Z6356,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2848 u56 56),(R (R (R Z7757 u28 28) u52 52) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R (R Z4260 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4719 u117 117) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1072 u117 117),Z5732,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2117 121),Z6620,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z336 7),(R Z5299 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),Z5982,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2308,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2308,Z2308⟩,Z3524⟩,⟨⟨(R u76 Z589 76),Z5444,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1656,(R Z6196 u28 28),Z1656,Z1656⟩,⟨(R u57 Z2518 57),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3806⟩,⟨⟨(R u78 (R u76 Z785 76) 78),(R (R Z5564 u29 29) u93 93),(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨(R u104 Z1862 104),Z6406,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z2943 57),Z7827,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5212,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1113,(R Z5767 u127 127),Z1113,Z1113⟩,⟨Z2177,Z6692,Z2177,Z2177⟩,Z3319⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5332 u29 29) u90 90) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R (R Z6024 u52 52) u116 116),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2356 62),(R (R Z6957 u52 52) u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3610⟩,⟨⟨(R u78 Z629 78),(R Z5472 u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1726,Z6244,Z1726,Z1726⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7593 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3864⟩,⟨⟨(R u65 Z843 65),Z5588,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1921 u117 117),Z6452,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2959 121),(R (R (R Z4406 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4511 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),Z5636,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1995 7),Z6518,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z269 u14 14),Z5242,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1161 71),Z5841,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2238 107),Z6748,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3386⟩,⟨⟨(R Z514 u12 12),(R Z5375 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1562,Z6092,Z1562,Z1562⟩,⟨(R u107 Z2434 107),(R (R Z7168 u52 52) u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3703⟩,⟨⟨Z705,(R (R (R Z5517 u29 29) u93 93) u117 117),Z705,Z705⟩,⟨Z1763,(R Z6312 u28 28),Z1763,Z1763⟩,⟨Z2744,(R (R Z7710 u52 52) u116 116),Z2744,Z2744⟩,(R (R Z4200 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4648 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z971 20),(R Z5707 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6572,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z324 71),Z5271,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1210,Z5956,Z1210,Z1210⟩,⟨(R u107 Z2276 107),Z6807,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3469⟩,⟨⟨(R u76 Z577 76),(R (R Z5418 u29 29) u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6160,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2488 104),(R (R Z7276 u52 52) u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3763⟩,⟨⟨(R u71 Z745 71),(R (R Z5540 u29 29) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,(R Z6364 u28 28),Z1820,Z1820⟩,⟨(R u120 Z2858 120),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z5739 u117 117),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6632,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨(R u7 Z342 7),(R Z5306 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5992 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2318,Z6860,Z2318,Z2318⟩,Z3546⟩,⟨⟨(R u76 Z593 76),Z5456,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u1 Z1666 1),Z6208,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z7494,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3824⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1874,Z6416,Z1874,Z1874⟩,⟨(R u57 Z2947 57),(R (R Z7842 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4371 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z5218 u117 117),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R Z1124 u118 118),(R Z5773 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2186,Z6700,Z2186,Z2186⟩,Z3323⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5338 u29 29) u90 90) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,Z6036,Z1375,Z1375⟩,⟨(R u126 Z2377 126),(R (R Z6990 u52 52) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3619⟩,⟨⟨(R u78 Z680 78),Z5488,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1739,(R Z6256 u28 28),Z1739,Z1739⟩,⟨(R Z2635 u52 52),(R (R Z7616 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3874⟩,⟨⟨(R u65 Z851 65),Z5600,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1934,Z6468,Z1934,Z1934⟩,(R u121 Z2963 121),(R (R Z4415 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4540 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z919 20),Z5661,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6532,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u78 Z290 78),Z5256,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1169 71),(R Z5852 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,Z6756,Z2242,Z2242⟩,Z3413⟩,⟨⟨(R Z519 u43 43),(R (R Z5381 u90 90) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1577 u29 29),Z6102,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2454,Z7185,Z2454,Z2454⟩,Z3713⟩,⟨⟨(R u7 Z714 7),(R (R Z5524 u29 29) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1787 u43 43),Z6324,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2781 62),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4671 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5712,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6588,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z328 71),(R Z5276 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1223 120),Z5964,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2282,(R (R Z6816 u52 52) u116 116),Z2282,Z2282⟩,Z3501⟩,⟨⟨(R u76 Z581 76),(R (R Z5424 u29 29) u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1638,Z6174,Z1638,Z1638⟩,⟨(R u104 Z2495 104),(R Z7359 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3778⟩,⟨⟨(R u71 Z751 71),(R (R Z5545 u29 29) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1845 104),Z6374,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u120 (R u104 Z2924 104) 120),(R (R Z7792 u52 52) u116 116),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,(R (R Z4313 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5198 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1086,(R Z5746 u127 127),Z1086,Z1086⟩,⟨Z2140,(R (R Z6648 u52 52) u116 116),Z2140,Z2140⟩,(R Z3234 u64 64)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5317 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1341,Z6002,Z1341,Z1341⟩,⟨Z2336,Z6866,Z2336,Z2336⟩,Z3566⟩,⟨⟨(R u76 Z597 76),Z5462,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1692 65),Z6224,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2582 u52 52),(R (R Z7520 u52 52) u116 116),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3835⟩,⟨⟨(R u78 Z798 78),(R (R Z5575 u29 29) u93 93),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1888,Z6428,Z1888,Z1888⟩,(R u121 Z2951 121),(R (R Z4384 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5224 u29 29) u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,(R (R Z5785 u117 117) u127 127),Z1129,Z1129⟩,⟨(R u107 Z2217 107),(R (R Z6710 u52 52) u116 116),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3333⟩,⟨⟨Z436,(R Z5352 u90 90),Z436,Z436⟩,⟨Z1390,Z6048,Z1390,Z1390⟩,⟨(R u126 Z2386 126),(R Z7000 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3644⟩,⟨⟨(R u78 Z686 78),(R Z5493 u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1746,Z6272,Z1746,Z1746⟩,⟨(R Z2662 u116 116),(R Z7648 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3878⟩,⟨⟨Z864,Z5609,Z864,Z864⟩,⟨(R u104 Z1951 104),Z6484,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4420 u29 29) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R Z5671 u127 127),Z943,Z943⟩,⟨(R u71 Z2018 71),(R Z6544 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 Z305 7),Z5261,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R (R Z5871 u117 117) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2259,Z6772,Z2259,Z2259⟩,Z3425⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z5397 u90 90),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6118,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2467,Z7220,Z2467,Z2467⟩,Z3737⟩,⟨⟨(R u7 Z722 7),(R (R Z5530 u29 29) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1793 107),(R (R Z6342 u52 52) u116 116),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2825,(R Z7751 u28 28),Z2825,Z2825⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4702,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u29 29),Z5725,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2093 57),Z6600,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z332 71),Z5292,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z5974,Z1235,Z1235⟩,⟨Z2297,Z6832,Z2297,Z2297⟩,Z3512⟩,⟨⟨(R u76 Z585 76),(R (R Z5429 u29 29) u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1649,Z6184,Z1649,Z1649⟩,⟨Z2503,(R (R Z7409 u52 52) u116 116),Z2503,Z2503⟩,Z3789⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R Z5559 u29 29) u93 93),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1853,(R (R Z6394 u52 52) u116 116),Z1853,Z1853⟩,⟨(R u57 Z2939 57),(R (R Z7813 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4326⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5206 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z5761,Z1103,Z1103⟩,⟨Z2157,Z6664,Z2157,Z2157⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1359,Z6014,Z1359,Z1359⟩,⟨Z2346,(R (R Z6881 u52 52) u116 116),Z2346,Z2346⟩,Z3572⟩,⟨⟨(R Z621 u14 14),Z5467,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1704 65),Z6234,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,(R (R Z7562 u52 52) u116 116),Z2596,Z2596⟩,Z3860⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5580 u29 29) u93 93) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R (R Z6442 u52 52) u116 116),Z1897,Z1897⟩,(R u121 Z2955 121),(R (R Z4394 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5229 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5822 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2223 107),Z6719,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3353⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z5363 u90 90),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R u76 Z1430 76),Z6060,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z7051 u52 52) u116 116),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3651⟩,⟨⟨(R u78 Z693 78),(R (R Z5505 u117 117) u127 127),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1754,Z6294,Z1754,Z1754⟩,⟨Z2722,(R (R Z7658 u52 52) u116 116),Z2722,Z2722⟩,Z3882⟩,⟨⟨(R u20 Z879 20),(R Z5616 u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u104 Z1961 104),(R Z6496 u28 28),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u126 (R u121 Z2997 121) 126),Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4498 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5632,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6506,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5236,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2233 107),Z6728,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3382⟩,⟨⟨(R u76 Z481 76),(R Z5371 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6076,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2427 u43 43),(R (R Z7150 u52 52) u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3668⟩,⟨⟨(R u78 Z702 78),(R (R Z5514 u29 29) u93 93),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1760,Z6306,Z1760,Z1760⟩,⟨Z2735,(R Z7694 u28 28),Z2735,Z2735⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4630,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R Z5697 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3120⟩,⟨⟨(R u71 Z320 71),(R Z5267 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1194 20),Z5910,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u107 Z2273 107),(R (R Z6791 u52 52) u116 116),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3443⟩,⟨⟨(R u76 Z574 76),(R Z5406 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1606,Z6136,Z1606,Z1606⟩,⟨(R u104 Z2482 104),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3759⟩,⟨⟨(R u71 Z739 71),(R (R Z5536 u29 29) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u107 Z1808 107),Z6360,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2849 u56 56),(R Z7763 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4730 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5734 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R (R Z6622 u52 52) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z337 7),Z5301,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z5984,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z6849,Z2310,Z2310⟩,Z3525⟩,⟨⟨(R u76 Z590 76),Z5447,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1658,Z6200,Z1658,Z1658⟩,⟨(R u121 Z2535 121),(R (R Z7466 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3808⟩,⟨⟨(R u78 Z787 78),(R (R (R Z5565 u29 29) u93 93) u127 127),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1868 u116 116),Z6408,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2944 57),(R (R Z7828 u52 52) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5215,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,Z5768,Z1114,Z1114⟩,⟨Z2180,(R (R Z6694 u52 52) u116 116),Z2180,Z2180⟩,Z3320⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5333 u29 29) u90 90) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,Z6026,Z1369,Z1369⟩,⟨(R u62 Z2360 62),Z6964,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3613⟩,⟨⟨(R u78 Z632 78),(R Z5484 u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1729,Z6248,Z1729,Z1729⟩,⟨Z2613,(R Z7594 u28 28),Z2613,Z2613⟩,Z3866⟩,⟨⟨(R u65 Z845 65),Z5591,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1923 u117 117),(R Z6456 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z2960 121),(R (R (R Z4407 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4524,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5639 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z6524,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z270,(R Z5243 u117 117),Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z5842 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2239 107),Z6749,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3388⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5376 u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1563,(R (R Z6094 u52 52) u116 116),Z1563,Z1563⟩,⟨(R u107 Z2438 107),(R (R Z7170 u52 52) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3707⟩,⟨⟨(R u7 Z707 7),(R (R Z5519 u29 29) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1764,Z6314,Z1764,Z1764⟩,⟨Z2745,(R (R Z7716 u52 52) u116 116),Z2745,Z2745⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4654,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z973 20),Z5709,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6576,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z325 71),Z5272,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1212 120),Z5958,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6810,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3470⟩,⟨⟨(R u76 Z578 76),(R (R Z5420 u29 29) u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6162 u52 52) u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2489 104),(R (R Z7288 u52 52) u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3764⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5541 u29 29) u93 93) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z6366,Z1822,Z1822⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7767 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5195 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z5741,Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z6638,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3231⟩,⟨⟨(R u71 Z361 71),(R Z5308 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5996,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2319,(R (R Z6861 u52 52) u116 116),Z2319,Z2319⟩,Z3550⟩,⟨⟨(R u76 Z594 76),Z5457,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u1 Z1668 1),Z6212,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2548 121),(R (R Z7499 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3825⟩,⟨⟨(R u78 (R u76 Z795 76) 78),(R (R Z5570 u29 29) u93 93),(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨Z1876,Z6418,Z1876,Z1876⟩,⟨(R u57 Z2948 57),(R (R Z7849 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4372 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5221 u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1126 u118 118),Z5777,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2187,(R (R Z6702 u52 52) u116 116),Z2187,Z2187⟩,Z3324⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5339 u29 29) u90 90) u93 93) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,Z6040,Z1376,Z1376⟩,⟨(R u126 Z2380 126),(R Z6997 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3620⟩,⟨⟨(R u78 Z681 78),Z5489,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1741,Z6260,Z1741,Z1741⟩,⟨Z2658,(R (R Z7621 u52 52) u116 116),Z2658,Z2658⟩,Z3875⟩,⟨⟨(R u65 Z853 65),Z5602,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1942,Z6472,Z1942,Z1942⟩,(R u121 Z2964 121),(R (R Z4416 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z922 20),(R Z5662 u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6534 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u78 Z291 78),(R Z5257 u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1171 71),(R Z5858 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2253,Z6757,Z2253,Z2253⟩,Z3415⟩,⟨⟨(R u76 Z522 76),(R Z5390 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1579 u29 29),Z6104,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2455,(R (R Z7200 u52 52) u116 116),Z2455,Z2455⟩,Z3715⟩,⟨⟨(R u7 Z716 7),(R (R Z5525 u29 29) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,Z6328,Z1788,Z1788⟩,⟨(R u62 Z2789 62),(R Z7745 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4674,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5713 u117 117),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u104 Z2078 104),Z6592,(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z329 71),Z5285,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1224 120),Z5968,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u76 Z2286 76),Z6822,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3503⟩,⟨⟨(R u76 Z582 76),(R (R Z5425 u29 29) u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1640,Z6176,Z1640,Z1640⟩,⟨(R u104 Z2497 104),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3780⟩,⟨⟨Z754,(R (R (R Z5547 u29 29) u93 93) u117 117),Z754,Z754⟩,⟨Z1848,Z6380,Z1848,Z1848⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z7801 u52 52) u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R (R Z4314 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5200 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R Z5748 u117 117),Z1088,Z1088⟩,⟨Z2141,Z6652,Z2141,Z2141⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u71 Z365 71),(R Z5320 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1352,Z6004,Z1352,Z1352⟩,⟨Z2342,(R (R Z6867 u52 52) u116 116),Z2342,Z2342⟩,Z3568⟩,⟨⟨(R u76 Z598 76),(R Z5463 u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1694 65),(R (R Z6226 u52 52) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2584 u52 52),(R (R (R Z7529 u28 28) u52 52) u116 116),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3854⟩,⟨⟨(R u78 Z799 78),(R (R (R Z5576 u29 29) u93 93) u127 127),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1893,Z6434,Z1893,Z1893⟩,(R u121 Z2952 121),(R (R Z4390 u29 29) u93 93)⟩⟩,⟨⟨⟨Z194,(R (R Z5225 u29 29) u93 93),Z194,Z194⟩,⟨(R u7 Z1132 7),(R Z5788 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2220 107),(R (R Z6712 u52 52) u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3337⟩,⟨⟨Z440,(R Z5353 u90 90),Z440,Z440⟩,⟨Z1391,Z6052,Z1391,Z1391⟩,⟨(R u126 Z2388 126),(R (R Z7014 u52 52) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3645⟩,⟨⟨(R u78 Z689 78),(R Z5495 u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1749,Z6284,Z1749,Z1749⟩,⟨(R Z2663 u116 116),(R Z7649 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3879⟩,⟨⟨Z873,Z5610,Z873,Z873⟩,⟨(R u104 Z1952 104),(R (R Z6486 u52 52) u116 116),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u62 (R u57 Z2972 57) 62),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4582,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,(R Z5686 u127 127),Z958,Z958⟩,⟨(R u71 Z2019 71),(R Z6548 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z306 7),Z5262,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1177,Z5886,Z1177,Z1177⟩,⟨(R u107 Z2269 107),Z6773,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3427⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5398 u90 90),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6120,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z7225 u52 52) u116 116),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3739⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5531 u29 29) u93 93) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1794,(R (R Z6344 u52 52) u116 116),Z1794,Z1794⟩,⟨Z2836,(R (R (R Z7752 u28 28) u52 52) u116 116),Z2836,Z2836⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4706 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R Z5728 u117 117),Z1046,Z1046⟩,⟨(R Z2105 u43 43),Z6608,(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u71 Z333 71),(R Z5294 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),Z5976,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2299,Z6833,Z2299,Z2299⟩,Z3517⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5430 u29 29) u93 93) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1650,Z6188,Z1650,Z1650⟩,⟨Z2507,(R (R Z7421 u52 52) u116 116),Z2507,Z2507⟩,Z3801⟩,⟨⟨(R Z782 u14 14),(R (R Z5560 u29 29) u93 93),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u104 Z1855 104),(R (R Z6396 u52 52) u116 116),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u57 Z2940 57),(R (R Z7815 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4330⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5207 u90 90) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5763,Z1105,Z1105⟩,⟨Z2159,(R (R Z6666 u52 52) u116 116),Z2159,Z2159⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1360,Z6016,Z1360,Z1360⟩,⟨Z2348,(R (R Z6883 u52 52) u116 116),Z2348,Z2348⟩,Z3575⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z5468,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1712,Z6236,Z1712,Z1712⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7566 u52 52) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3861⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1899,(R (R Z6444 u52 52) u116 116),Z1899,Z1899⟩,(R u121 Z2956 121),(R (R Z4396 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5230 u29 29) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5824 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2224 107),Z6720,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3372⟩,⟨⟨(R u76 Z470 76),(R Z5365 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1439 76),(R Z6062 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z7105 u52 52) u116 116),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3661⟩,⟨⟨(R u78 Z696 78),(R (R Z5509 u29 29) u93 93),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1755,Z6296,Z1755,Z1755⟩,⟨Z2723,(R (R Z7665 u52 52) u116 116),Z2723,Z2723⟩,Z3883⟩,⟨⟨Z882,Z5626,Z882,Z882⟩,⟨(R u104 Z1963 104),Z6498,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3018,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4506,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),Z5633,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),Z6508,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3031 57)⟩,⟨⟨Z247,Z5239,Z247,Z247⟩,⟨(R u7 Z1149 7),(R Z5837 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2236 107),(R (R Z6729 u52 52) u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3384⟩,⟨⟨(R u78 Z484 78),(R (R Z5372 u90 90) u127 127),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1553,Z6080,Z1553,Z1553⟩,⟨(R u107 Z2428 107),(R (R Z7156 u52 52) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3675⟩,⟨⟨(R u78 Z703 78),(R (R Z5515 u29 29) u93 93),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1761,Z6308,Z1761,Z1761⟩,⟨Z2740,(R (R (R Z7695 u28 28) u52 52) u116 116),Z2740,Z2740⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4636 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R Z5701 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R Z3123 u116 116)⟩,⟨⟨(R u71 Z321 71),Z5269,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z1199 20),Z5930,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u107 Z2274 107),Z6800,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3445⟩,⟨⟨(R u76 Z575 76),(R (R Z5407 u90 90) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1614,Z6148,Z1614,Z1614⟩,⟨(R u104 Z2485 104),Z7262,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3760⟩,⟨⟨(R u71 Z740 71),(R (R Z5537 u29 29) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1814,(R Z6362 u28 28),Z1814,Z1814⟩,⟨(R Z2850 u56 56),(R (R (R Z7764 u28 28) u52 52) u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4270 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4732 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5736,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6624 u52 52) u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z339 7),(R Z5302 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5988,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2313,Z6856,Z2313,Z2313⟩,Z3528⟩,⟨⟨(R u76 Z591 76),Z5452,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1659,Z6202,Z1659,Z1659⟩,⟨(R u121 Z2541 121),(R (R Z7472 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3821⟩,⟨⟨(R u78 Z788 78),(R (R Z5566 u29 29) u93 93),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1871,(R Z6410 u28 28),Z1871,Z1871⟩,⟨(R u57 Z2945 57),(R (R Z7830 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4369 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5216,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,(R Z5770 u117 117),Z1116,Z1116⟩,⟨Z2183,(R (R Z6696 u52 52) u116 116),Z2183,Z2183⟩,Z3321⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5334 u29 29) u90 90) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1372,Z6028,Z1372,Z1372⟩,⟨(R u62 Z2362 62),(R (R Z6969 u52 52) u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3615⟩,⟨⟨(R Z651 u93 93),Z5486,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1734,Z6250,Z1734,Z1734⟩,⟨Z2632,(R (R (R Z7595 u28 28) u52 52) u116 116),Z2632,Z2632⟩,Z3868⟩,⟨⟨(R u65 Z847 65),Z5596,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z6460,Z1924,Z1924⟩,(R u121 Z2961 121),(R (R (R Z4408 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4528,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z5646 u127 127),Z917,Z917⟩,⟨(R u7 Z1997 7),(R (R Z6526 u52 52) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z271 u14 14),Z5248,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1165 71),(R Z5846 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2240 107),Z6751,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3390⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5377 u90 90),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1571,(R (R Z6096 u52 52) u116 116),Z1571,Z1571⟩,⟨(R u107 Z2440 107),(R (R Z7172 u52 52) u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3708⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5520 u29 29) u93 93) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,Z6316,Z1765,Z1765⟩,⟨(R u62 Z2777 62),(R (R Z7728 u52 52) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4212⟩⟩,⟨⟨⟨Z35,Z4666,Z35,Z35⟩,⟨(R u20 Z976 20),Z5710,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6580,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z326 71),(R Z5273 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1217 120),Z5960,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6811,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3471⟩,⟨⟨(R u76 Z579 76),(R (R Z5421 u29 29) u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1633,(R (R Z6164 u52 52) u116 116),Z1633,Z1633⟩,⟨Z2490,(R (R Z7290 u52 52) u116 116),Z2490,Z2490⟩,Z3775⟩,⟨⟨(R u71 Z748 71),(R (R Z5543 u29 29) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1827,Z6368,Z1827,Z1827⟩,⟨(R u120 (R u104 Z2912 104) 120),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5196 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z5742 u127 127),Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z6644,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z5309 u117 117) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1312 u28 28),Z5998,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2320,Z6863,Z2320,Z2320⟩,Z3563⟩,⟨⟨(R u76 Z595 76),Z5458,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u1 Z1672 1),Z6218,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z7514,Z2560,Z2560⟩,Z3830⟩,⟨⟨(R u78 (R u76 Z796 76) 78),(R (R (R Z5571 u29 29) u93 93) u127 127),(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨Z1879,Z6420,Z1879,Z1879⟩,⟨(R u121 Z2949 121),(R (R Z7851 u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4374 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5222 u29 29) u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1127 u118 118),(R Z5778 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2188,(R (R Z6704 u52 52) u116 116),Z2188,Z2188⟩,Z3325⟩,⟨⟨(R u65 Z424 65),(R Z5341 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,Z6042,Z1384,Z1384⟩,⟨(R u126 Z2382 126),(R Z6998 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3632⟩,⟨⟨(R u78 Z683 78),(R Z5490 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1743,Z6264,Z1743,Z1743⟩,⟨(R Z2660 u116 116),(R (R Z7628 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3876⟩,⟨⟨(R u65 Z856 65),(R Z5604 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1945 u40 40),Z6478,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4418 u29 29) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4551 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z926 20),(R Z5668 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6536 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3071⟩,⟨⟨(R u78 Z293 78),Z5258,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1172 71),(R (R Z5859 u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2254,Z6758,Z2254,Z2254⟩,Z3422⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z5393 u90 90) u117 117),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1584,Z6106,Z1584,Z1584⟩,⟨Z2458,Z7202,Z2458,Z2458⟩,Z3733⟩,⟨⟨(R u7 Z719 7),(R (R Z5526 u29 29) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u43 43),Z6334,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2790 62),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4686,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5715,Z1023,Z1023⟩,⟨Z2083,(R (R Z6594 u52 52) u116 116),Z2083,Z2083⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z5288 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1228 120),Z5970,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u76 Z2287 76),Z6823,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3505⟩,⟨⟨(R u76 Z583 76),(R (R Z5426 u29 29) u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1643,Z6180,Z1643,Z1643⟩,⟨(R u104 Z2498 104),Z7367,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3782⟩,⟨⟨Z758,(R (R Z5549 u29 29) u93 93),Z758,Z758⟩,⟨(R u104 Z1849 104),Z6386,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z2936 57),(R (R Z7806 u52 52) u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4316 u29 29) u93 93)⟩⟩,⟨⟨⟨Z88,(R Z5201 u90 90),Z88,Z88⟩,⟨(R Z1098 u30 30),(R (R Z5749 u117 117) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2147,Z6658,Z2147,Z2147⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z366 71),(R Z5321 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1353,Z6006,Z1353,Z1353⟩,⟨Z2344,(R (R Z6872 u52 52) u116 116),Z2344,Z2344⟩,Z3569⟩,⟨⟨Z599,Z5465,Z599,Z599⟩,⟨(R u65 Z1695 65),(R (R Z6228 u52 52) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2585,(R (R Z7544 u52 52) u116 116),Z2585,Z2585⟩,Z3858⟩,⟨⟨(R u78 Z800 78),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1894,Z6436,Z1894,Z1894⟩,(R u121 Z2953 121),(R (R Z4391 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5227 u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5819 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2221 107),Z6714,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3339⟩,⟨⟨Z460,(R Z5356 u90 90),Z460,Z460⟩,⟨Z1393,Z6056,Z1393,Z1393⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z7020 u52 52) u116 116),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3647⟩,⟨⟨(R u78 Z690 78),(R Z5498 u127 127),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1750,(R (R Z6288 u52 52) u116 116),Z1750,Z1750⟩,⟨(R Z2664 u116 116),(R (R (R Z7650 u28 28) u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3880⟩,⟨⟨(R u20 Z875 20),Z5611,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u104 Z1954 104),(R (R Z6488 u52 52) u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u126 (R u121 Z2992 121) 126),Z4430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4586 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R Z5689 u117 117),Z961,Z961⟩,⟨(R u71 Z2021 71),(R Z6554 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 Z317 7),Z5263,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,Z5890,Z1182,Z1182⟩,⟨(R u107 Z2270 107),(R (R Z6777 u52 52) u116 116),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3428⟩,⟨⟨(R u107 Z532 107),(R (R Z5399 u90 90) u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6126,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2478 u40 40) u64 64),Z7240,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3753⟩,⟨⟨(R u7 Z725 7),(R (R Z5532 u29 29) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1796 107),Z6348,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2837,(R Z7755 u28 28),Z2837,Z2837⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4707 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1047 u29 29),Z5730,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6614,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3200 126)⟩,⟨⟨Z334,Z5296,Z334,Z334⟩,⟨(R u57 Z1244 57),Z5978,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2300,(R (R Z6837 u52 52) u116 116),Z2300,Z2300⟩,Z3519⟩,⟨⟨(R u76 Z587 76),Z5433,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1654,Z6192,Z1654,Z1654⟩,⟨(R u57 Z2509 57),(R (R Z7442 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3803⟩,⟨⟨(R Z783 u12 12),(R (R Z5561 u29 29) u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u104 Z1857 104),Z6400,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2941 57),(R (R Z7817 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5208 u29 29) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z5764 u117 117),Z1108,Z1108⟩,⟨Z2160,(R (R Z6668 u52 52) u116 116),Z2160,Z2160⟩,(R u126 Z3306 126)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z5329 u29 29) u90 90) u93 93),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1363 u28 28),Z6020,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2351 62),(R (R Z6899 u52 52) u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3579⟩,⟨⟨(R Z625 u29 29),(R Z5469 u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1723,Z6240,Z1723,Z1723⟩,⟨(R (R Z2608 u116 116) u118 118),Z7581,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3862⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,Z6448,Z1919,Z1919⟩,(R u121 Z2957 121),(R (R Z4399 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5827 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2225 107),Z6723,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3373⟩,⟨⟨(R u78 Z473 78),(R Z5366 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6066,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2401,(R (R Z7116 u52 52) u116 116),Z2401,Z2401⟩,Z3663⟩,⟨⟨(R u78 Z699 78),(R (R Z5510 u29 29) u93 93),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1756,Z6298,Z1756,Z1756⟩,⟨Z2725,(R (R Z7676 u52 52) u116 116),Z2725,Z2725⟩,Z3886⟩,⟨⟨Z897,(R Z5628 u117 117),Z897,Z897⟩,⟨(R u104 Z1965 104),Z6500,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u57 Z3019 57),Z4486⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29104 ok29104)
