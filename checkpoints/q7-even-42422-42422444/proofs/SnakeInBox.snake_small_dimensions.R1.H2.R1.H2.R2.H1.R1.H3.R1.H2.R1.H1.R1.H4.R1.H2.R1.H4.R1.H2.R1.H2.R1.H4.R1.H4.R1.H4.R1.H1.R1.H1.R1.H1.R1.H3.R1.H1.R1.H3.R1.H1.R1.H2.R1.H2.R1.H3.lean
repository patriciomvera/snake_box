import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s31053 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080990361923141643) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 100067101442102) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510599237829) (lf 134702523645972) (lf 121510599237829) (lf 121510599237829)) (node (lf 25233924184) (lf 828759099465662500) (lf 25233924184) (lf 25233924184))) (node (node (lf 1663115) (lf 136347495497752) (lf 1663115) (lf 1663115)) (node (lf 864788446912544912) (lf 954868686333313078) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 105785658223678075989245982) (lf 1103512763877933126) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277083) (lf 7969885249331675054128) (lf 3277083) (lf 3277083))) (node (node (lf 10403111059) (lf 100066027929654) (lf 10403111059) (lf 10403111059)) (node (lf 106115221553312) (lf 1080983770222166106) (lf 106115221553312) (lf 106115221553312)) (node (lf 9076870068535266394278) (lf 1044923084412551188) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424599)) (node (node (lf 2214846491) (lf 126455380754472) (lf 2214846491) (lf 2214846491)) (node (lf 1053955576127045770) (lf 131948912345164) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9372026984762365821102) (lf 936849887629803542) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 9060024331))) (node (node (node (lf 1204359) (lf 131951865233432) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 128655746760810) (lf 129204361732267) (lf 129204361732267)) (node (lf 103367511432038939215151174) (lf 1103489671583268896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210015244697694) (lf 7969885242734605287460) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 385035) (lf 126450683002904) (lf 385035) (lf 385035)) (node (lf 303125) (lf 8855392018564662329398) (lf 303125) (lf 303125)) (node (lf 14564335777) (lf 7305577262904345001996) (lf 14564335777) (lf 14564335777)) (node (lf 3309867) (lf 127556637884486) (lf 3309867) (lf 3309867))) (node (node (lf 116558232961156) (lf 10469687368) (lf 116558232961156) (lf 116558232961156)) (node (lf 1613893) (lf 5771984968) (lf 1613893) (lf 1613893)) (node (lf 1630363545428901930) (lf 7231916391796985692180) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3514795)) (node (node (lf 1318945) (lf 12885721128) (lf 1318945) (lf 1318945)) (node (lf 6376005711) (lf 9371999948313946046548) (lf 6376005711) (lf 6376005711)) (node (lf 132507057660081) (lf 7969930271034297679894) (lf 132507057660081) (lf 132507057660081)) (lf 139647037456408))) (node (node (node (lf 2483134469) (lf 11543347224) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907620) (lf 119858310889548) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16644776148) (lf 1103496269055787046) (lf 16644776148) (lf 16644776148)) (node (lf 3514795) (lf 936849888703545382) (lf 3514795) (lf 3514795))) (node (node (lf 1433759) (lf 1144050653250650136) (lf 1433759) (lf 1433759)) (node (lf 136902151184567) (lf 12885606472) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772442819) (lf 7969759128750899150860) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 1044943978355015748) (lf 3547567) (lf 3547567))) (node (node (lf 819742003734659206) (lf 1053958871507091540) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 56630687899719) (lf 119852807929928) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726061) (lf 7969885233938512265236) (lf 15906726061) (lf 15906726061)) (lf 3162479)) (node (node (lf 2886000675) (lf 5771984936) (lf 2886000675) (lf 2886000675)) (node (lf 16040714439) (lf 1117012562409193562) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 1044953871141240858) (lf 2007251) (lf 2007251)) (lf 11543863382))) (node (node (node (lf 4899151889) (lf 12885524504) (lf 4899151889) (lf 4899151889)) (node (lf 1433771) (lf 128654404042838) (lf 1433771) (lf 1433771)) (node (lf 999920078253867162) (lf 134703731900490) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 127555698245674) (lf 3211535) (lf 3211535))) (node (node (lf 11879456909) (lf 12886311068) (lf 11879456909) (lf 11879456909)) (node (lf 12953510047) (lf 116561118150740) (lf 12953510047) (lf 12953510047)) (node (lf 13208400238163494748198) (lf 6051207677487115059220) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375437) (lf 8191291226307494019142) (lf 3375437) (lf 3375437))) (node (node (lf 14698127515) (lf 139648446742628) (lf 14698127515) (lf 14698127515)) (node (lf 5973286983) (lf 1053968763756265544) (lf 5973286983) (lf 5973286983)) (node (lf 140203907735787) (lf 1044923084546768918) (lf 140203907735787) (lf 140203907735787)) (lf 3408249)) (node (node (lf 94569074278532) (lf 128649974693928) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295916739) (lf 9372063014101892137072) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 999900283084193824) (lf 8523800679) (lf 8523800679)) (lf 126450682888203)))) (node (node (node (node (lf 155659) (lf 10469310488) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 100067101671478) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9003002018649834406084) (lf 134705744871444) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136904835801273) (lf 1044931881579446308) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9887797105876965343236) (lf 6711509016) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080969475564880016) (lf 1144019870683217974) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 17114587343) (lf 1103512764549021776) (lf 17114587343) (lf 17114587343)) (node (lf 3244321) (lf 8781623053369664536624) (lf 3244321) (lf 3244321))) (node (node (lf 14161240211) (lf 12886179916) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 128655746220132) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 7231862348601457147924) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342681)) (node (node (lf 6375596059) (lf 105565330522152) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921925) (lf 1117024657037197388) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 7305793441184017317910) (lf 62129856716849) (lf 62129856716849)) (lf 10470088728))) (node (node (node (lf 1335435) (lf 100059182333976) (lf 1335435) (lf 1335435)) (node (lf 15771984035) (lf 11543347272) (lf 15771984035) (lf 15771984035)) (node (lf 66526426882133) (lf 134702523777060) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114718431) (lf 1044953871812329508) (lf 17114718431) (lf 17114718431))) (node (node (lf 9961593105864873607178) (lf 139646433148952) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1396180759362289686) (lf 1053942375477182518) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122060287901856) (lf 8191020978444014092300) (lf 122060287901856) (lf 122060287901856)) (node (lf 3244337) (lf 972891881070067792) (lf 3244337) (lf 3244337))) (node (node (lf 47830433718291) (lf 131951865233480) (lf 47830433718291) (lf 47830433718291)) (node (lf 55531042054213) (lf 128649974612040) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407546245323) (lf 936849887495585812) (lf 131407546245323) (lf 131407546245323)) (lf 3457381)) (node (node (lf 1297054836638023696) (lf 136352327729192) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 7449731147) (lf 1053962166686400598) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367919390896) (lf 828753601236353050) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 116558702665812))) (node (node (node (lf 10000375941) (lf 11543543832) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 136350985551948) (lf 1433647) (lf 1433647)) (node (lf 1558297154224275530) (lf 1103512761730449446) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 1071957877524906022) (lf 3211529) (lf 3211529))) (node (node (lf 1187857) (lf 10469572648) (lf 1187857) (lf 1187857)) (node (lf 16644513974) (lf 128655746220104) (lf 16644513974) (lf 16644513974)) (node (lf 195719848542276) (lf 909828289194442764) (lf 195719848542276) (lf 195719848542276)) (node (lf 3162439) (lf 7969930296323065118788) (lf 3162439) (lf 3162439))) (node (node (lf 48930482233367) (lf 10469802070) (lf 48930482233367) (lf 48930482233367)) (node (lf 12027736550504854519879) (lf 131948912230472) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 62129856929895) (lf 7969903248337021779988) (lf 62129856929895) (lf 62129856929895)) (lf 3408241)) (node (node (lf 11476967587) (lf 136347495530536) (lf 11476967587) (lf 11476967587)) (node (lf 12396576851988690042896) (lf 9372063002007264231514) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 828753601639006240) (lf 2023603) (lf 2023603)) (lf 100064618414134))) (node (node (node (lf 1188989885655154692) (lf 12885721112) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 1958063) (lf 1053962171115716698) (lf 1958063) (lf 1958063)) (node (lf 1810651) (lf 16443572408) (lf 1810651) (lf 1810651)) (node (lf 3326223) (lf 7969903260431649685546) (lf 3326223) (lf 3326223))) (node (node (lf 14027202705) (lf 11544002646) (lf 14027202705) (lf 14027202705)) (node (lf 1499311) (lf 1053958873923010644) (lf 1499311) (lf 1499311)) (node (lf 135805726957799) (lf 7231799298206673846292) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178833) (lf 1044953874094030918) (lf 3178833) (lf 3178833))) (node (node (lf 88521223397517) (lf 1144042958682570858) (lf 88521223397517) (lf 88521223397517)) (node (lf 5973352521) (lf 1144042956669141064) (lf 5973352521) (lf 5973352521)) (node (lf 140203907735759) (lf 7969732112650693017622) (lf 140203907735759) (lf 140203907735759)) (lf 3506553)) (node (node (lf 94569074278532) (lf 119853479051304) (lf 94569074278532) (lf 94569074278532)) (node (lf 981901281160872082) (lf 1103472078054785036) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798647) (lf 7969876233336327274528) (lf 7986798647) (lf 7986798647)) (lf 136348770959432)))) (node (node (node (node (lf 548883) (lf 10469572632) (lf 548883) (lf 548883)) (node (lf 3288670247) (lf 1144014372453990454) (lf 3288670247) (lf 3288670247)) (node (lf 9003002018649834291348) (lf 134702523662358) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1121530463204868280) (lf 972878685588357156) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 6346382602072256233604) (lf 116554004594712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499315) (lf 981884780365283382) (lf 1499315) (lf 1499315)) (node (lf 14967087313) (lf 5682263784414951669772) (lf 14967087313) (lf 14967087313)) (node (lf 3211559) (lf 972885284000301124) (lf 3211559) (lf 3211559))) (node (node (lf 5704458261) (lf 12886179940) (lf 5704458261) (lf 5704458261)) (node (lf 14161584323) (lf 1053968769527660646) (lf 14161584323) (lf 14161584323)) (node (lf 16108036326) (lf 7231871355800711905300) (lf 16108036326) (lf 16108036326)) (lf 3473755)) (node (node (lf 1319071) (lf 1053942375476805672) (lf 1319071) (lf 1319071)) (node (lf 1495239061920104516) (lf 1117009263874195540) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317723467824) (lf 8191237156723686408214) (lf 202317723467824) (lf 202317723467824)) (lf 9060286488))) (node (node (node (lf 1597603) (lf 6711214104) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 11543543880) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882073) (lf 134705745002532) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 7969759143044550311974) (lf 3195139) (lf 3195139))) (node (node (lf 1433745) (lf 1144034160575987736) (lf 1433745) (lf 1433745)) (node (lf 101717107957911) (lf 9150620988537844842550) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181475939) (lf 7453160222693544607756) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 127557845844056) (lf 3473717) (lf 3473717))) (node (node (lf 47830836371475) (lf 10469687372) (lf 47830836371475) (lf 47830836371475)) (node (lf 14228693186) (lf 116554004594760) (lf 14228693186) (lf 14228693186)) (node (lf 131407411765419) (lf 1071957876316946452) (lf 131407411765419) (lf 131407411765419)) (lf 3408231)) (node (node (lf 106113677893777) (lf 5771952168) (lf 106113677893777) (lf 106113677893777)) (node (lf 14027448523) (lf 128649974808662) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 972878684917268506) (lf 974931) (lf 974931)) (lf 9328721960))) (node (node (node (lf 13221666949) (lf 139649520484376) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 116559776088148) (lf 3154468903) (lf 3154468903)) (node (lf 122610379350219) (lf 1103512761998884906) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 8191237165519779430438) (lf 3326217) (lf 3326217))) (node (node (lf 5435957261) (lf 119857237147688) (lf 5435957261) (lf 5435957261)) (node (lf 1466523) (lf 116561118134348) (lf 1466523) (lf 1466523)) (node (lf 195719848296484) (lf 7969876222341210996748) (lf 195719848296484) (lf 195719848296484)) (node (lf 3293511) (lf 8191327254005001420868) (lf 3293511) (lf 3293511))) (node (node (lf 5972959257) (lf 139648446742614) (lf 5972959257) (lf 5972959257)) (node (lf 126457193447558) (lf 1035947767908483144) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826572574767) (lf 1044953870738587668) (lf 69826572574767) (lf 69826572574767)) (lf 3359091)) (node (node (lf 12013854883) (lf 116554944118824) (lf 12013854883) (lf 12013854883)) (node (lf 16174948497) (lf 1117024657037197412) (lf 16174948497) (lf 16174948497)) (node (lf 1108019663920054450) (lf 7305676353091263610912) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 12886007880))) (node (node (node (lf 1138699) (lf 136352327729176) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795094032) (lf 136350985551972) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810589) (lf 1103496271069052996) (lf 1810589) (lf 1810589)) (node (lf 3162391) (lf 972878686393663536) (lf 3162391) (lf 3162391))) (node (node (lf 1812111379) (lf 128654404452458) (lf 1812111379) (lf 1812111379)) (node (lf 2089119) (lf 12885721174) (lf 2089119) (lf 2089119)) (node (lf 135805324288167) (lf 7969669061156398088212) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342673) (lf 1044953874362466378) (lf 3342673) (lf 3342673))) (node (node (lf 121506840682645) (lf 100067101294632) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829979623499) (lf 1053958868151468108) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994799) (lf 7305658333195195957270) (lf 131407411994799) (lf 131407411994799)) (lf 3416479)) (node (node (lf 56628003282983) (lf 128649974808616) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933972254741) (lf 1103490769752735756) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 7969885240535582031904) (lf 16712130743) (lf 16712130743)) (lf 1035944471588290644)))) (node (node (node (node (lf 1138821) (lf 119857237147672) (lf 1138821) (lf 1138821)) (node (lf 10994736874783047434250) (lf 12886310998) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232641470487) (lf 1103512760656707606) (lf 52232641470487) (lf 52232641470487)) (node (lf 16376496348) (lf 7674728330355460833316) (lf 16376496348) (lf 16376496348))) (node (node (lf 774704907278172292) (lf 1117009263874179096) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466515) (lf 1116992771199664182) (lf 1466515) (lf 1466515)) (node (lf 14966988961) (lf 6272559594774731063308) (lf 14966988961) (lf 14966988961)) (node (lf 3326247) (lf 909835988728627270) (lf 3326247) (lf 3326247))) (node (node (lf 117108525670533) (lf 136352328024184) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235342531) (lf 1117021363334217834) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 1044926382947483668) (lf 1925227) (lf 1925227)) (lf 3244383)) (node (node (lf 14966579355) (lf 12885524520) (lf 14966579355) (lf 14966579355)) (node (lf 1495239061920055308) (lf 1080980466318475348) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192074417) (lf 8191246163922941165590) (lf 132507192074417) (lf 132507192074417)) (lf 126452897726488))) (node (node (node (lf 172037) (lf 139646432772120) (lf 172037) (lf 172037)) (node (lf 130304007577765) (lf 136350985551944) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426767385) (lf 134702523793446) (lf 66526426767385) (lf 66526426767385)) (node (lf 3318163) (lf 1044931881713664038) (lf 3318163) (lf 3318163))) (node (node (lf 1695883) (lf 1117019159478976536) (lf 1695883) (lf 1695883)) (node (lf 12282388647) (lf 9150666024534118629430) (lf 12282388647) (lf 12282388647)) (node (lf 7181459491) (lf 828752500785184780) (lf 7181459491) (lf 7181459491)) (node (lf 3408183) (lf 7453376426261984362564) (lf 3408183) (lf 3408183))) (node (node (lf 10256777044239291965458) (lf 136349911810124) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 116561454579844) (lf 1053958868151468104) (lf 116561454579844) (lf 116561454579844)) (node (lf 1071986469458493610) (lf 7969876226739257507860) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3391851)) (node (node (lf 864779649745649808) (lf 131948912115752) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13893198023) (lf 1117024657037197398) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 7969885237237047148570) (lf 679987) (lf 679987)) (lf 128652189450280))) (node (node (node (lf 1368199) (lf 1053942375476805656) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 1144030865128407124) (lf 11879702695) (lf 11879702695)) (node (lf 122610245066907) (lf 1103500667773452336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 1044943976341749798) (lf 3260685) (lf 3260685))) (node (node (lf 3288604689) (lf 131951865233448) (lf 3288604689) (lf 3288604689)) (node (lf 1581231) (lf 128655746220108) (lf 1581231) (lf 1581231)) (node (lf 65428391780423) (lf 7969903243938975268876) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162443) (lf 1071984267817238596) (lf 3162443) (lf 3162443))) (node (node (lf 10671595675) (lf 126454307012708) (lf 10671595675) (lf 10671595675)) (node (lf 48933166964805) (lf 128649974808648) (lf 48933166964805) (lf 48933166964805)) (node (lf 110620845065368920025317422) (lf 6125039690877872898070) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506547)) (node (node (lf 1351717) (lf 1144030862041055272) (lf 1351717) (lf 1351717)) (node (lf 6107603027) (lf 9150666050922397696102) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 891813892027105312) (lf 8523817079) (lf 8523817079)) (lf 116557292929096))) (node (node (node (lf 614411) (lf 5771952152) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 1144042959756312682) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825364451359) (lf 1103496271203270726) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326231) (lf 7969876242132420296752) (lf 3326231) (lf 3326231))) (node (node (lf 10134659219) (lf 100066027700278) (lf 10134659219) (lf 10134659219)) (node (lf 12953526449) (lf 136352327729238) (lf 12953526449) (lf 12953526449)) (node (lf 135805726941383) (lf 7231844334202947633172) (lf 135805726941383) (lf 135805726941383)) (lf 3473749)) (node (node (lf 990879889489084556) (lf 116559775957032) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 99740291233317385788735498) (lf 126450683002956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773452463) (lf 7969786155846221561878) (lf 140203773452463) (lf 140203773452463)) (lf 3441023)) (node (node (lf 10847144907794660253730) (lf 1080992560946429992) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1531270608053633044) (lf 134705744805900) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2039929) (lf 7305658340891777351716) (lf 2039929) (lf 2039929)) (lf 119853479051275))))) (node (node (node (node (node (lf 155653) (lf 1117019159478976523) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 100067101474870) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510599237781) (lf 1103489670777962516) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905775456473) (lf 7231916400593078714404) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1155085) (lf 139646433034264) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880044) (lf 105565330784310) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14967070927) (lf 1103496271471706186) (lf 14967070927) (lf 14967070927)) (node (lf 3326235) (lf 1044943977012838448) (lf 3326235) (lf 3326235))) (node (node (lf 12013723795) (lf 1053942378832674870) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 1117012567241195610) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 6125057704176870785044) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490135)) (node (node (lf 2214846487) (lf 131952938975272) (lf 2214846487) (lf 2214846487)) (node (lf 1053962173398212746) (lf 136347495727180) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 9372026984762097385646) (lf 972878684648833046) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 9060319243))) (node (node (node (lf 1335431) (lf 136349911810072) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 131954281644144) (lf 11611234467) (lf 11611234467)) (node (lf 103367511432038939215151126) (lf 1103490771094913056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210015244632158) (lf 1044943976207532068) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 385055) (lf 128649974693912) (lf 385055) (lf 385055)) (node (lf 169328146415636) (lf 9150539923744552026166) (lf 169328146415636) (lf 169328146415636)) (node (lf 122060556402896) (lf 7453151215494289850380) (lf 122060556402896) (lf 122060556402896)) (node (lf 3326251) (lf 936859785516154954) (lf 3326251) (lf 3326251))) (node (node (lf 954848892909928580) (lf 10469802056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 46734143692867) (lf 119852807848008) (lf 46734143692867) (lf 46734143692867)) (node (lf 1630361895557480490) (lf 1044931880505704468) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3375461)) (node (node (lf 1297054836638023696) (lf 126456722931752) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 7449747535) (lf 9150666041026793046100) (lf 7449747535) (lf 7449747535)) (node (lf 132506789224625) (lf 1044953870872805398) (lf 132506789224625) (lf 132506789224625)) (lf 10469310475))) (node (node (node (lf 4630618117) (lf 116559775957016) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907596) (lf 11543543884) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1794139) (lf 1103500667102363686) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 972878685722574886) (lf 3547567) (lf 3547567))) (node (node (lf 1695903) (lf 11544002600) (lf 1695903) (lf 1695903)) (node (lf 12886417590) (lf 119859653066824) (lf 12886417590) (lf 12886417590)) (node (lf 15772442787) (lf 1044931879968833548) (lf 15772442787) (lf 15772442787)) (node (lf 3178821) (lf 8781541999571487998020) (lf 3178821) (lf 3178821))) (node (node (lf 18143619768341) (lf 1080980469271363668) (lf 18143619768341) (lf 18143619768341)) (node (lf 12027664488512367419458) (lf 6711590984) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16175177901) (lf 8191246162823429537812) (lf 16175177901) (lf 16175177901)) (lf 3285391)) (node (node (lf 3422871587) (lf 6711509032) (lf 3422871587) (lf 3422871587)) (node (lf 16040845519) (lf 1144034160576069722) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 828752502127362080) (lf 2007219) (lf 2007219)) (lf 126455380754443))) (node (node (node (lf 4899282961) (lf 116561118134296) (lf 4899282961) (lf 4899282961)) (node (lf 16040452267) (lf 136350985551958) (lf 16040452267) (lf 16040452267)) (node (lf 999920078253801626) (lf 134704134553680) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 7305793452179133595690) (lf 3244303) (lf 3244303))) (node (node (lf 14026940557) (lf 11544002632) (lf 14026940557) (lf 14026940557)) (node (lf 17114341559) (lf 981901279884951636) (lf 17114341559) (lf 17114341559)) (node (lf 131407277777123) (lf 6124994653782087483412) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391821) (lf 1044949476047454278) (lf 3391821) (lf 3391821))) (node (node (lf 14698111123) (lf 1117019161895043174) (lf 14698111123) (lf 14698111123)) (node (lf 48933703852101) (lf 1144040757645852744) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192090799) (lf 6125057705276382412822) (lf 132507192090799) (lf 132507192090799)) (lf 3424633)) (node (node (lf 11544076450) (lf 131948912230440) (lf 11544076450) (lf 11544076450)) (node (lf 14295916691) (lf 1103463281961631756) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 127555698163744) (lf 8523800663) (lf 8523800663)) (lf 128652189450312)))) (node (node (node (node (lf 286731) (lf 11544002584) (lf 286731) (lf 286731)) (node (lf 1035927981531652230) (lf 1053942379906416694) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9003002018649834406036) (lf 1103512760522489876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521933528) (lf 882806693040783396) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 86321394720901) (lf 128649974611992) (lf 86321394720901) (lf 86321394720901)) (node (lf 1080969475564863632) (lf 100060658991158) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 17114587295) (lf 134705745428568) (lf 17114587295) (lf 17114587295)) (node (lf 3277089) (lf 891820490707484740) (lf 3277089) (lf 3277089))) (node (node (lf 7748434236364146507923) (lf 116561118724180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5570617411) (lf 131954281152612) (lf 5570617411) (lf 5570617411)) (node (lf 136905372803303) (lf 1044925283435839508) (lf 136905372803303) (lf 136905372803303)) (lf 3359067)) (node (node (lf 6375596055) (lf 100060390408232) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921869) (lf 1144050653250650188) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723713616) (lf 7453367393773962166294) (lf 202317723713616) (lf 202317723713616)) (lf 10470121496))) (node (node (node (lf 1597579) (lf 12885229592) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 116559775957064) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106603545) (lf 1103489671851704356) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204243271902) (lf 8781623046772594769956) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1187979) (lf 119853479051288) (lf 1187979) (lf 1187979)) (node (lf 11437512780695877238806) (lf 1080963973644058678) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120960776274080) (lf 1044916486805815308) (lf 120960776274080) (lf 120960776274080)) (node (lf 3309873) (lf 999913478834339920) (lf 3309873) (lf 3309873))) (node (node (lf 30238650343447) (lf 136349911810120) (lf 30238650343447) (lf 30238650343447)) (node (lf 55531042086981) (lf 131948912148552) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307900137643) (lf 972878684514615316) (lf 130307900137643) (lf 130307900137643)) (lf 3506533)) (node (node (lf 158331889188880) (lf 139650862661672) (lf 158331889188880) (lf 158331889188880)) (node (lf 6375989319) (lf 1117012562409111638) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367650955440) (lf 882806692369694746) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 126454307012619))) (node (node (node (lf 11074117765) (lf 126455380754456) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 139649520484428) (lf 3288719403) (lf 3288719403)) (node (lf 1558297154224275482) (lf 134702523826218) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 7305793449980110340134) (lf 3227913) (lf 3227913))) (node (node (lf 139277) (lf 10469605416) (lf 139277) (lf 139277)) (node (lf 136352328261814) (lf 131954281152584) (lf 136352328261814) (lf 136352328261814)) (node (lf 195719848542244) (lf 936849886958714892) (lf 195719848542244) (lf 195719848542244)) (node (lf 3211591) (lf 8191291225207982391364) (lf 3211591) (lf 3211591))) (node (node (lf 5972893719) (lf 126454307012694) (lf 5972893719) (lf 5972893719)) (node (lf 12027736550504854511682) (lf 136347495612488) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 69826572574827) (lf 7969930269934786052116) (lf 69826572574827) (lf 69826572574827)) (lf 3441009)) (node (node (lf 12013838499) (lf 139646433067048) (lf 12013838499) (lf 12013838499)) (node (lf 101553901283135817486237712) (lf 1053968763756265572) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 7231871362397781671968) (lf 1859795) (lf 1859795)) (lf 954863185621057590))) (node (node (node (lf 1188989886728896516) (lf 126456722931736) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 1450033) (lf 1117012565899018330) (lf 1450033) (lf 1450033)) (node (lf 14832853205) (lf 134706147819630) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 8781623050071129653290) (lf 3178773) (lf 3178773))) (node (node (lf 936845490254913676) (lf 119858311430234) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1499295) (lf 1080980471687282772) (lf 1499295) (lf 1499295)) (node (lf 131407277777095) (lf 7305586274501646270484) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211601) (lf 1044957172628963398) (lf 3211601) (lf 3211601))) (node (node (lf 121506840682651) (lf 1117024659453182064) (lf 121506840682651) (lf 121506840682651)) (node (lf 12101460473106039095364) (lf 1117024657037197384) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140203907735727) (lf 1044925283570057238) (lf 140203907735727) (lf 140203907735727)) (lf 3539321)) (node (node (lf 11544076420) (lf 1053962166686400552) (lf 11544076420) (lf 11544076420)) (node (lf 1744981) (lf 1103478675124649996) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 8191237162221244547104) (lf 7986667575) (lf 7986667575)) (lf 126450682920971)))) (node (node (node (node (lf 548899) (lf 10469605400) (lf 548899) (lf 548899)) (node (lf 3288670245) (lf 12886310984) (lf 3288670245) (lf 3288670245)) (node (lf 52232775721031) (lf 1103489670912180246) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007277) (lf 127555698196516) (lf 2007277) (lf 2007277))) (node (node (lf 702640716170477700) (lf 981901273039798296) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12282388643) (lf 100062269603894) (lf 12282388643) (lf 12282388643)) (node (lf 14967087265) (lf 5903624713299868942348) (lf 14967087265) (lf 14967087265)) (node (lf 3227943) (lf 999906881764573252) (lf 3227943) (lf 3227943))) (node (node (lf 5704425477) (lf 126456723374182) (lf 5704425477) (lf 5704425477)) (node (lf 15235326147) (lf 1080990367291932774) (lf 15235326147) (lf 15235326147)) (node (lf 16644907238) (lf 7305658332095684329492) (lf 16644907238) (lf 16644907238)) (lf 3490139)) (node (node (lf 14966595743) (lf 1080963973643681832) (lf 14966595743) (lf 14966595743)) (node (lf 12248998395249496195084) (lf 1144030862041071700) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192107241) (lf 1044942875756363798) (lf 132507192107241) (lf 132507192107241)) (lf 9060401176))) (node (node (node (lf 7158066364012550996100) (lf 128649974317080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 126455380754504) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526426865737) (lf 1103512761596231716) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 828759099599880230) (lf 3227907) (lf 3227907))) (node (node (lf 1695889) (lf 128649974808600) (lf 1695889) (lf 1695889)) (node (lf 12416639143) (lf 8855491097756464660534) (lf 12416639143) (lf 12416639143)) (node (lf 7181492323) (lf 7674521151578461880332) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 1071975470918910040) (lf 3506485) (lf 3506485))) (node (node (lf 10256632915856673923090) (lf 10469802060) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 116561454579844) (lf 981901273039798344) (lf 116561454579844) (lf 116561454579844)) (node (lf 129207851638955) (lf 7305793440084505690132) (lf 129207851638955) (lf 129207851638955)) (lf 3424615)) (node (node (lf 10805813393) (lf 119852807815208) (lf 10805813393) (lf 10805813393)) (node (lf 14027448519) (lf 136347495727190) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 127555698114586) (lf 974899) (lf 974899)) (lf 116557292929064))) (node (node (node (lf 13221798021) (lf 100060390408216) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 1035944474071318612) (lf 7449468971) (lf 7449468971)) (node (lf 122610379350171) (lf 1103489672657010736) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 1044942876830105638) (lf 3178765) (lf 3178765))) (node (node (lf 270353) (lf 10469802024) (lf 270353) (lf 270353)) (node (lf 1400987) (lf 12885606476) (lf 1400987) (lf 1400987)) (node (lf 1892455) (lf 1044942875085275148) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 1044953873959813188) (lf 3342663) (lf 3342663))) (node (node (lf 1269787) (lf 119857237229658) (lf 1269787) (lf 1269787)) (node (lf 126457663250566) (lf 1117012562409111624) (lf 126457663250566) (lf 126457663250566)) (node (lf 69826438324327) (lf 8781623037976501747732) (lf 69826438324327) (lf 69826438324327)) (lf 3391859)) (node (node (lf 15235080355) (lf 1053958868151468072) (lf 15235080355) (lf 15235080355)) (node (lf 131955422773392) (lf 1144046255204073572) (lf 131955422773392) (lf 131955422773392)) (node (lf 2040053) (lf 7231916398394055458848) (lf 2040053) (lf 2040053)) (lf 116561118584916))) (node (node (node (lf 106507) (lf 139650862661656) (lf 106507) (lf 106507)) (node (lf 106114751783085) (lf 139649520484452) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832803997) (lf 1103500669115629636) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 127555698294832) (lf 3227927) (lf 3227927))) (node (node (lf 3422724115) (lf 136350985846904) (lf 3422724115) (lf 3422724115)) (node (lf 17114259631) (lf 126456722931798) (lf 17114259631) (lf 17114259631)) (node (lf 128108608413863) (lf 1044917586854330388) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375445) (lf 1044953874765119568) (lf 3375445) (lf 3375445))) (node (node (lf 121506840682637) (lf 12886310952) (lf 121506840682637) (lf 121506840682637)) (node (lf 99739700883462732043010058) (lf 1080980466318344268) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773485263) (lf 7969741119849947774998) (lf 140203773485263) (lf 140203773485263)) (lf 3359103)) (node (node (lf 56628540153895) (lf 131948912345128) (lf 56628540153895) (lf 56628540153895)) (node (lf 1531272257522516036) (lf 1103492968776024076) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114783975) (lf 1044943975939096608) (lf 17114783975) (lf 17114783975)) (lf 1035944469373550603)))) (node (node (node (node (lf 1204357) (lf 10469802008) (lf 1204357) (lf 1204357)) (node (lf 1342130966160039946) (lf 119859653738586) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 47834326425623) (lf 134702523695130) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089087) (lf 7969876235535350530084) (lf 2089087) (lf 2089087))) (node (node (lf 253969) (lf 1144030862041055256) (lf 253969) (lf 253969)) (node (lf 417829) (lf 1144014369366540342) (lf 417829) (lf 417829)) (node (lf 14832836817) (lf 6493920523659648335884) (lf 14832836817) (lf 14832836817)) (node (lf 3162411) (lf 936857586492899398) (lf 3162411) (lf 3162411))) (node (node (lf 85771907383428) (lf 139650862907518) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161633475) (lf 1144042961098489962) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 828755799856988180) (lf 61030076604459) (lf 61030076604459)) (lf 3277151)) (node (node (lf 1302679) (lf 116561118134312) (lf 1302679) (lf 1302679)) (node (lf 1695823) (lf 1117009263874310228) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 1044943975268007958) (lf 132507191877809) (lf 132507191877809)) (lf 131950455947288))) (node (node (node (lf 303109) (lf 100067101294616) (lf 303109) (lf 303109)) (node (lf 130304007577741) (lf 139649520484424) (lf 130304007577741) (lf 130304007577741)) (node (lf 12691760790363645214744) (lf 1103489671985922086) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935))) (node (node (lf 1302663) (lf 1117021358502264856) (lf 1302663) (lf 1302663)) (node (lf 12282388631) (lf 9372026953419035902006) (lf 12282388631) (lf 12282388631)) (node (lf 15772475619) (lf 7231862344203410636812) (lf 15772475619) (lf 15772475619)) (node (lf 3424567) (lf 7674737355146901635140) (lf 3424567) (lf 3424567))) (node (node (lf 819742003734659206) (lf 139648446742604) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14228693124) (lf 1080980466318344264) (lf 14228693124) (lf 14228693124)) (node (lf 1062978719843958954) (lf 8191237155624174780436) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3441003)) (node (node (lf 1335331) (lf 136347495497768) (lf 1335331) (lf 1335331)) (node (lf 14966972619) (lf 1144050653250650198) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 1044943975536443418) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 131950724382760))) (node (node (node (lf 1630343) (lf 1080963973643681816) (lf 1630343) (lf 1630343)) (node (lf 1450159) (lf 119858310889558) (lf 1450159) (lf 1450159)) (node (lf 122610245001371) (lf 134705745100848) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 7969930279830390702118) (lf 3293453) (lf 3293453))) (node (node (lf 5436088337) (lf 136349911810088) (lf 5436088337) (lf 5436088337)) (node (lf 1581215) (lf 131954281152588) (lf 1581215) (lf 1581215)) (node (lf 61029808136231) (lf 7969930265536739541004) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 7674755370644922777670) (lf 3195211) (lf 3195211))) (node (node (lf 120407194837147) (lf 128653330301028) (lf 120407194837147) (lf 120407194837147)) (node (lf 4899528773) (lf 131948912345160) (lf 4899528773) (lf 4899528773)) (node (lf 110621361578709332299202606) (lf 828750302432985110) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3539315)) (node (node (lf 6778298403) (lf 119852807929896) (lf 6778298403) (lf 6778298403)) (node (lf 6107619411) (lf 9372063008604333998182) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 909828290536620064) (lf 8121147495) (lf 8121147495)) (lf 9060401224))) (node (node (node (lf 1155211) (lf 119852807815192) (lf 1155211) (lf 1155211)) (node (lf 132504104607917) (lf 1117024660526923888) (lf 132504104607917) (lf 132504104607917)) (node (lf 12913288357382577635406) (lf 1103500669249847366) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3162395) (lf 8191237171017337569328) (lf 3162395) (lf 3162395))) (node (node (lf 10403094675) (lf 100066027733046) (lf 10403094675) (lf 10403094675)) (node (lf 12953526433) (lf 139650862661718) (lf 12953526433) (lf 12953526433)) (node (lf 131407143297191) (lf 7305631310497920057364) (lf 131407143297191) (lf 131407143297191)) (lf 3490133)) (node (node (lf 990878240020267148) (lf 11543429160) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 120410416439491) (lf 136347495612492) (lf 120410416439491) (lf 120410416439491)) (node (lf 9372026984762366017742) (lf 882806692101259286) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3473791)) (node (node (lf 10847144912192706764834) (lf 1144042956669141032) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1531272257522401300) (lf 1103512759985618956) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 206716307161176) (lf 7969741127546529169444) (lf 206716307161176) (lf 206716307161176)) (lf 1035947767908483083))))) (node (node (node (node (node (lf 286725) (lf 1117019160754192486) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 954863188104085558) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311307415701) (lf 1103490770289606676) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456441) (lf 7305703376888051138596) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1206973497100812292) (lf 116553870311448) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1080961229026328720) (lf 105565330898998) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 17114587355) (lf 1103500669920936016) (lf 17114587355) (lf 17114587355)) (node (lf 3178785) (lf 7969903263730184568880) (lf 3178785) (lf 3178785))) (node (node (lf 14161207443) (lf 1116992773615976502) (lf 14161207443) (lf 14161207443)) (node (lf 4765294659) (lf 1144034165005467738) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 6493992585651732906004) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178841)) (node (node (lf 6375612447) (lf 136350985551912) (lf 6375612447) (lf 6375612447)) (node (lf 1053962173196812426) (lf 139646433263692) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9372022478413690945710) (lf 999900282413105174) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 9060401163))) (node (node (node (lf 1597575) (lf 139648446742552) (lf 1597575) (lf 1597575)) (node (lf 129204227498147) (lf 136352328155256) (lf 129204227498147) (lf 129204227498147)) (node (lf 1777753) (lf 1103473179177041956) (lf 1777753) (lf 1777753)) (node (lf 17114783983) (lf 7969903257133114802212) (lf 17114783983) (lf 17114783983))) (node (node (lf 647199) (lf 131948912230424) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 1080963973643943990) (lf 1499191) (lf 1499191)) (node (lf 122060556402848) (lf 7674512144379207122956) (lf 122060556402848) (lf 122060556402848)) (node (lf 3178801) (lf 972888582535184458) (lf 3178801) (lf 3178801))) (node (node (lf 116558702747780) (lf 126454307012680) (lf 116558702747780) (lf 116558702747780)) (node (lf 46734412161093) (lf 6711509064) (lf 46734412161093) (lf 46734412161093)) (node (lf 13355938164155175485482) (lf 882806691967041556) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3391845)) (node (node (lf 1297054836638023696) (lf 128655746220072) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 5302214727) (lf 9372062998708729348180) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367919587536) (lf 8781623039076013375510) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 10470088776))) (node (node (node (lf 4630683653) (lf 11543429144) (lf 4630683653) (lf 4630683653)) (node (lf 1062944631225090188) (lf 126455380754508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232909905995) (lf 1103503965637296166) (lf 52232909905995) (lf 52232909905995)) (node (lf 3383707) (lf 999900283486847014) (lf 3383707) (lf 3383707))) (node (node (lf 1695919) (lf 100066027552808) (lf 1695919) (lf 1695919)) (node (lf 136352328261814) (lf 12885721160) (lf 136352328261814) (lf 136352328261814)) (node (lf 1053968771877191842) (lf 882806691430170636) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3195205) (lf 7969903274725300846660) (lf 3195205) (lf 3195205))) (node (node (lf 1677910037) (lf 1117009266290393172) (lf 1677910037) (lf 1677910037)) (node (lf 12027736546106405347394) (lf 126450683002952) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131957302050988) (lf 1044943975133790228) (lf 131957302050988) (lf 131957302050988)) (lf 3309935)) (node (node (lf 6644097059) (lf 128649974612008) (lf 6644097059) (lf 6644097059)) (node (lf 1712209) (lf 9150639022727563657306) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 7305649331493499338784) (lf 2023651) (lf 2023651)) (lf 136350985674872))) (node (node (node (lf 4899282969) (lf 12885606424) (lf 4899282969) (lf 4899282969)) (node (lf 1433767) (lf 139649520484438) (lf 1433767) (lf 1433767)) (node (lf 990912328639266970) (lf 134704671424600) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 7674737340853250474026) (lf 3260687) (lf 3260687))) (node (node (lf 11879587985) (lf 11544002636) (lf 11879587985) (lf 11879587985)) (node (lf 17114341551) (lf 116561118265428) (lf 17114341551) (lf 17114341551)) (node (lf 128108608643271) (lf 6272568606372032331796) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457357) (lf 8781587036667273412678) (lf 3457357) (lf 3457357))) (node (node (lf 8043492070650799079562) (lf 1080992563899269226) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5436416069) (lf 1080992560946430024) (lf 5436416069) (lf 5436416069)) (node (lf 140203907735783) (lf 6493992586751244533782) (lf 140203907735783) (lf 140203907735783)) (lf 3449251)) (node (node (lf 94569074278532) (lf 136347495612456) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569923) (lf 1103466580496564236) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 7305793446681575456800) (lf 8523800631) (lf 8523800631)) (lf 131950724382792)))) (node (node (node (node (lf 548875) (lf 100066027552792) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 1080963977670688822) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9002984002601856041108) (lf 1103473178237517846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521933496) (lf 891813892295540772) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 95118293082253) (lf 136347495530520) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 954863182198407222) (lf 1466419) (lf 1466419)) (node (lf 1144036915530023070) (lf 134706148212846) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326241) (lf 909834889216999492) (lf 3326241) (lf 3326241))) (node (node (lf 1220629) (lf 12886179926) (lf 1220629) (lf 1220629)) (node (lf 13356277955) (lf 136352327729252) (lf 13356277955) (lf 13356277955)) (node (lf 136355549880550) (lf 6494001592850987663380) (lf 136355549880550) (lf 136355549880550)) (lf 3391835)) (node (node (lf 10805829787) (lf 954863182198259752) (lf 10805829787) (lf 10805829787)) (node (lf 42336231399437) (lf 1035944469373567060) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723713584) (lf 7674728322658879438870) (lf 202317723713584) (lf 202317723713584)) (lf 9060024344))) (node (node (node (lf 1335443) (lf 4832165912) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 11543429192) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426882121) (lf 1103490771363348516) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162371) (lf 1071984265669754916) (lf 3162371) (lf 3162371))) (node (node (lf 1187975) (lf 1053962166686400536) (lf 1187975) (lf 1187975)) (node (lf 12416639155) (lf 1116992771199893558) (lf 12416639155) (lf 12416639155)) (node (lf 1859683) (lf 8781316788803793485836) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 127557308973136) (lf 3375413) (lf 3375413))) (node (node (lf 47830836387863) (lf 139648446742600) (lf 47830836387863) (lf 47830836387863)) (node (lf 97926090784102505085681668) (lf 136347495530568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407411962059) (lf 999900282278887444) (lf 131407411962059) (lf 131407411962059)) (lf 3539301)) (node (node (lf 10805829789) (lf 5100863528) (lf 10805829789) (lf 10805829789)) (node (lf 7449731143) (lf 1144034160575987798) (lf 7449731143) (lf 7449731143)) (node (lf 1085497268139327664) (lf 891813891624452122) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 100064618266664))) (node (node (node (lf 13221601413) (lf 128654404042776) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 116559775973460) (lf 3288719399) (lf 3288719399)) (node (lf 1558297154224209946) (lf 1103489672254357546) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 7674728331454972461094) (lf 3260681) (lf 3260681))) (node (node (lf 2214731789) (lf 116558702215208) (lf 2214731789) (lf 2214731789)) (node (lf 16644571321) (lf 136352327729224) (lf 16644571321) (lf 16644571321)) (node (lf 1603336999258325028) (lf 127555697999884) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 1044949475913236548) (lf 3227975) (lf 3227975))) (node (node (lf 2214797333) (lf 128653330301014) (lf 2214797333) (lf 2214797333)) (node (lf 113263053914246) (lf 139646433149000) (lf 113263053914246) (lf 113263053914246)) (node (lf 69826572574823) (lf 1044949472692011028) (lf 69826572574823) (lf 69826572574823)) (lf 3457393)) (node (node (lf 15235063971) (lf 116554004594728) (lf 15235063971) (lf 15235063971)) (node (lf 12396716465226540187664) (lf 1117019159478976612) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1859763) (lf 7305658338692754096160) (lf 1859763) (lf 1859763)) (lf 100064618528822))) (node (node (node (lf 1188989886728962052) (lf 128655746220056) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 1369121227842846736) (lf 1144034163663290458) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14832853149) (lf 1103490773510832196) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 882806693846089776) (lf 3195157) (lf 3195157))) (node (node (lf 1204243) (lf 11544002660) (lf 1204243) (lf 1204243)) (node (lf 2089143) (lf 1117009268706312276) (lf 2089143) (lf 2089143)) (node (lf 131407277777063) (lf 7453160227091591118868) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244369) (lf 1071984267951456326) (lf 3244369) (lf 3244369))) (node (node (lf 86322065875085) (lf 1144046257217454192) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 1144046255204073544) (lf 1663051) (lf 1663051)) (node (lf 140203773485287) (lf 6494001593950499291158) (lf 140203773485287) (lf 140203773485287)) (lf 3187075)) (node (node (lf 1368103) (lf 1117012562409111592) (lf 1368103) (lf 1368103)) (node (lf 48933972369477) (lf 134702523580428) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114800375) (lf 1044942876427452448) (lf 17114800375) (lf 17114800375)) (lf 136348770959436)))) (node (node (node (node (lf 9518817198302440800260) (lf 116558702215192) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1400875) (lf 12886310988) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 1103490770423824406) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007261) (lf 1071957877390688292) (lf 2007261) (lf 2007261))) (node (node (lf 774698310208405636) (lf 116554944118808) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388627) (lf 1053942375476953142) (lf 12282388627) (lf 12282388627)) (node (lf 14967054545) (lf 6051198665889813790732) (lf 14967054545) (lf 14967054545)) (node (lf 3260711) (lf 127556503666756) (lf 3260711) (lf 3260711))) (node (node (lf 10182981044251920580612) (lf 128655746629738) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13624729795) (lf 1117019164310962278) (lf 13624729795) (lf 13624729795)) (node (lf 136355549880550) (lf 7674593213570546450452) (lf 136355549880550) (lf 136355549880550)) (lf 3162463)) (node (node (lf 10671579287) (lf 1116992771199516712) (lf 10671579287) (lf 10671579287)) (node (lf 12248998395249496195084) (lf 9150566961834990714964) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192107217) (lf 7674737329858134196246) (lf 132507192107217) (lf 132507192107217)) (lf 119855827861528))) (node (node (node (lf 1089541) (lf 131948911853592) (lf 1089541) (lf 1089541)) (node (lf 130303739125901) (lf 128654404042824) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972287513) (lf 1103475378334548006) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 7305703377987562766374) (lf 3252619) (lf 3252619))) (node (node (lf 1302667) (lf 136347495727128) (lf 1302667) (lf 1302667)) (node (lf 12416639127) (lf 9150639002936354357302) (lf 12416639127) (lf 12416639127)) (node (lf 6913024067) (lf 7231844329804901122060) (lf 6913024067) (lf 6913024067)) (node (lf 3522869) (lf 127558248497246) (lf 3522869) (lf 3522869))) (node (node (lf 10256777031044749778962) (lf 126454307012684) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 13222035588) (lf 116554944118856) (lf 13222035588) (lf 13222035588)) (node (lf 1071986469458690250) (lf 7453367392674450538516) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3457383)) (node (node (lf 12953329821) (lf 6711476264) (lf 12953329821) (lf 12953329821)) (node (lf 14966989007) (lf 1053968763756265558) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 1044942876024799258) (lf 811091) (lf 811091)) (lf 9060401192))) (node (node (node (lf 882795696851353733) (lf 100061329932312) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 7449468967) (lf 1053958872580833364) (lf 7449468967) (lf 7449468967)) (node (lf 121510733373595) (lf 1103490772168654896) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 7674737338654227218470) (lf 3195149) (lf 3195149))) (node (node (lf 401425) (lf 126454307012648) (lf 401425) (lf 401425)) (node (lf 11946770586) (lf 119859653066828) (lf 11946770586) (lf 11946770586)) (node (lf 61029808365639) (lf 7674737324360576057356) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457353) (lf 8781623064364780814404) (lf 3457353) (lf 3457353))) (node (node (lf 1270031589404983306) (lf 1053962170041974874) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1035941177349128326) (lf 1144034160575987784) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076833839) (lf 1044957169273520148) (lf 61030076833839) (lf 61030076833839)) (lf 3424627)) (node (node (lf 15235113123) (lf 1080980466318344232) (lf 15235113123) (lf 15235113123)) (node (lf 1728595) (lf 1144050653250650212) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 7305703374689027883040) (lf 2007253) (lf 2007253)) (lf 126456722931723))) (node (node (node (lf 221195) (lf 5100863512) (lf 221195) (lf 221195)) (node (lf 132503030849709) (lf 1117019162968784998) (lf 132503030849709) (lf 132503030849709)) (node (lf 1826911) (lf 134705745264708) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 7305793455477668479024) (lf 3277079) (lf 3277079))) (node (node (lf 5570207763) (lf 139649520730238) (lf 5570207763) (lf 5570207763)) (node (lf 17114259615) (lf 128655746220118) (lf 17114259615) (lf 17114259615)) (node (lf 131407143526599) (lf 8781325800401094754324) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 1044957173300052048) (lf 3391829) (lf 3391829))) (node (node (lf 720662262378037388) (lf 11543314472) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99740291179273090748661770) (lf 1117009263874179148) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485231) (lf 7969759134248457289750) (lf 140203773485231) (lf 140203773485231)) (lf 3383707)) (node (node (lf 56628540203047) (lf 139646433263656) (lf 56628540203047) (lf 56628540203047)) (node (lf 1531272257522515988) (lf 1103496267310956556) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114783927) (lf 828753601907441700) (lf 17114783927) (lf 17114783927)) (lf 126452897726550)))) (node (node (node (node (lf 1335429) (lf 126454307012632) (lf 1335429) (lf 1335429)) (node (lf 10994736874783047434250) (lf 12886311012) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232641372183) (lf 1103472079396962336) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563640414) (lf 1044942876695887908) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 385041) (lf 119852807929880) (lf 385041) (lf 385041)) (node (lf 417813) (lf 1116992771199696950) (lf 417813) (lf 417813)) (node (lf 14832836769) (lf 828743704692031500) (lf 14832836769) (lf 14832836769)) (node (lf 3195179) (lf 972886383511928902) (lf 3195179) (lf 3195179))) (node (node (lf 954848892909928580) (lf 10469605448) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235375299) (lf 1117024661869101168) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098570) (lf 7969759133148945661972) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3318163)) (node (node (lf 14966579351) (lf 12885606440) (lf 14966579351) (lf 14966579351)) (node (lf 5436465227) (lf 1144030862041186388) (lf 5436465227) (lf 5436465227)) (node (lf 132507057856721) (lf 7674755344256643710998) (lf 132507057856721) (lf 132507057856721)) (lf 136348502523928))) (node (node (node (lf 565253) (lf 12886310936) (lf 565253) (lf 565253)) (node (lf 130303739076749) (lf 116559775957068) (lf 130303739076749) (lf 130303739076749)) (node (lf 12691900403601495359512) (lf 1103490771497566246) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3449251) (lf 891813892429758502) (lf 3449251) (lf 3449251))) (node (node (lf 1433735) (lf 1144042956669141016) (lf 1433735) (lf 1433735)) (node (lf 16577388695) (lf 12885524552) (lf 16577388695) (lf 16577388695)) (node (lf 15504007363) (lf 828753600296828940) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 7969885260326791331908) (lf 3522871) (lf 3522871))) (node (node (lf 86871553228934) (lf 116558702346324) (lf 86871553228934) (lf 86871553228934)) (node (lf 1630279) (lf 1117009263874179144) (lf 1630279) (lf 1630279)) (node (lf 1071985919098699946) (lf 1044942875622146068) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3457387)) (node (node (lf 2617548835) (lf 139646433034280) (lf 2617548835) (lf 2617548835)) (node (lf 16040714443) (lf 1053962166686482522) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 7969930273233320935450) (lf 2023669) (lf 2023669)) (lf 11543830600))) (node (node (node (lf 2751602693) (lf 1116992771199516696) (lf 2751602693) (lf 2751602693)) (node (lf 16040468655) (lf 11543543894) (lf 16040468655) (lf 16040468655)) (node (lf 120410684874907) (lf 134703329247300) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 8781623047872106397734) (lf 3326221) (lf 3326221))) (node (node (lf 5436219409) (lf 139648446742568) (lf 5436219409) (lf 5436219409)) (node (lf 2089153) (lf 136352327729228) (lf 2089153) (lf 2089153)) (node (lf 13208400242012121219142) (lf 8781623033578455236620) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293515) (lf 1044946177512521798) (lf 3293515) (lf 3293515))) (node (node (lf 10537361555) (lf 131951865233508) (lf 10537361555) (lf 10537361555)) (node (lf 48933703852103) (lf 136347495727176) (lf 48933703852103) (lf 48933703852103)) (node (lf 110621361574202983892762670) (lf 7305631311597431685142) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3252619)) (node (node (lf 6778331173) (lf 6711590952) (lf 6778331173) (lf 6778331173)) (node (lf 5839151123) (lf 9150666053121420951658) (lf 5839151123) (lf 5839151123)) (node (lf 8121147479) (lf 936849888300892192) (lf 8121147479) (lf 8121147479)) (lf 9328836680))) (node (node (node (lf 1269899) (lf 6711476248) (lf 1269899) (lf 1269899)) (node (lf 132503030833297) (lf 1144050656337707128) (lf 132503030833297) (lf 132503030833297)) (node (lf 12913148743045081579550) (lf 1103503967784779846) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195163) (lf 1044942877501194288) (lf 3195163) (lf 3195163))) (node (node (lf 12013707411) (lf 954863187030343734) (lf 12013707411) (lf 12013707411)) (node (lf 12953460897) (lf 119859653148762) (lf 12953460897) (lf 12953460897)) (node (lf 135805189808295) (lf 7674566191972782178324) (lf 135805189808295) (lf 135805189808295)) (lf 3539285)) (node (node (lf 990879889489035404) (lf 119858310889512) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 129207314768067) (lf 1117012562409111628) (lf 129207314768067) (lf 129207314768067)) (node (lf 9372026984762366017710) (lf 891813891356016662) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3506559)) (node (node (lf 10847144912193109426215) (lf 1117024657037197352) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 119311307530437) (lf 1103473178103300116) (lf 119311307530437) (lf 119311307530437)) (node (lf 25233924214) (lf 1044926384021225508) (lf 25233924214) (lf 25233924214)) (lf 126450683117579))))) (node (node (node (node (node (lf 548869) (lf 1144040757645852683) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 981884785868357686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510330671253) (lf 1103496267847827476) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775325369) (lf 7969786163542802956324) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9887797105876965343236) (lf 5771984920) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8855301943827497320592) (lf 1053947878135644214) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967070879) (lf 134705745363024) (lf 14967070879) (lf 14967070879)) (node (lf 3211553) (lf 7969930285327948841008) (lf 3211553) (lf 3211553))) (node (node (lf 12013756563) (lf 12886179912) (lf 12013756563) (lf 12013756563)) (node (lf 5033730115) (lf 126456722931812) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266164902) (lf 828752501322055700) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277145)) (node (node (lf 2080595991) (lf 139649520484392) (lf 2080595991) (lf 2080595991)) (node (lf 8634058124478159274122) (lf 1117021358502264908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 127555698081814) (lf 1974385) (lf 1974385)) (lf 126452897726475))) (node (node (node (lf 1204363) (lf 11543052312) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 139650863038590) (lf 15772000427) (lf 15772000427)) (node (lf 48934106603593) (lf 1103478676735262756) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783967) (lf 7969930278730879074340) (lf 17114783967) (lf 17114783967))) (node (node (lf 647215) (lf 136347495612440) (lf 647215) (lf 647215)) (node (lf 1396180759362289702) (lf 1116992771199778870) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 122060556337312) (lf 7969660049559096819724) (lf 122060556337312) (lf 122060556337312)) (node (lf 3211569) (lf 127556906319946) (lf 3211569) (lf 3211569))) (node (node (lf 1237015) (lf 128653330301000) (lf 1237015) (lf 1237015)) (node (lf 55530505183301) (lf 126450682921032) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407546245347) (lf 891813891221798932) (lf 131407546245347) (lf 131407546245347)) (lf 3424613)) (node (node (lf 158331889238032) (lf 131954281152552) (lf 158331889238032) (lf 158331889238032)) (node (lf 6375989323) (lf 1035947767908483158) (lf 6375989323) (lf 6375989323)) (node (lf 1085498367919587504) (lf 7969732114849716273178) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 116558702633044))) (node (node (node (lf 4630814725) (lf 119858310889496) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693858444) (lf 128654404042828) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232909840411) (lf 134705745018918) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 127555698212902) (lf 3178761) (lf 3178761))) (node (node (lf 7600842271574581133446) (lf 12886179880) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136352328261814) (lf 126456722931784) (lf 136352328261814) (lf 136352328261814)) (node (lf 55531981545509) (lf 891813890684928012) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227973) (lf 1044946177378304068) (lf 3227973) (lf 3227973))) (node (node (lf 2214797335) (lf 1144030864054665300) (lf 2214797335) (lf 2214797335)) (node (lf 12027736550504451858498) (lf 128649974693960) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1957999) (lf 7674755343157132083220) (lf 1957999) (lf 1957999)) (lf 3342703)) (node (node (lf 11208532131) (lf 131948912148520) (lf 11208532131) (lf 11208532131)) (node (lf 62127843418185) (lf 9150666044325327929434) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023635) (lf 1044925284241145888) (lf 2023635) (lf 2023635)) (lf 136350985707640))) (node (node (node (lf 1188972293469110276) (lf 119859653066776) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 16040452263) (lf 119858310971482) (lf 16040452263) (lf 16040452263)) (node (lf 999919527894007962) (lf 134705074077790) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 1044943976610185258) (lf 3293455) (lf 3293455))) (node (node (lf 14027071633) (lf 116559776546900) (lf 14027071633) (lf 14027071633)) (node (lf 17114341535) (lf 1035944475413495892) (lf 17114341535) (lf 17114341535)) (node (lf 128108608643239) (lf 828744804740546580) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490125) (lf 8191327255104513048646) (lf 3490125) (lf 3490125))) (node (node (lf 88521223397525) (lf 1117021360918298730) (lf 88521223397525) (lf 88521223397525)) (node (lf 5973286981) (lf 1117021358502264904) (lf 5973286981) (lf 5973286981)) (node (lf 132507192058063) (lf 828752501456273430) (lf 132507192058063) (lf 132507192058063)) (lf 3473785)) (node (node (lf 11074289796) (lf 139646433148968) (lf 11074289796) (lf 11074289796)) (node (lf 14698569875) (lf 1103469879031496716) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 7674728328156437577760) (lf 7986798679) (lf 7986798679)) (lf 136348502523976)))) (node (node (node (node (lf 286739) (lf 12886179864) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 1116992774689718326) (lf 2751782949) (lf 2751782949)) (node (lf 9003002017000365523092) (lf 1103478675795738646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521802424) (lf 936849888569327652) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 95118293049477) (lf 139646433067032) (lf 95118293049477) (lf 95118293049477)) (node (lf 450611) (lf 100061330079798) (lf 450611) (lf 450611)) (node (lf 14967087321) (lf 5534689831825006821388) (lf 14967087321) (lf 14967087321)) (node (lf 3162407) (lf 936856486981271620) (lf 3162407) (lf 3162407))) (node (node (lf 5704425491) (lf 119859653607514) (lf 5704425491) (lf 5704425491)) (node (lf 13624713411) (lf 139650862661732) (lf 13624713411) (lf 13624713411)) (node (lf 136355549880550) (lf 828753600833699860) (lf 136355549880550) (lf 136355549880550)) (lf 3440987)) (node (node (lf 10805829783) (lf 981884780365135912) (lf 10805829783) (lf 10805829783)) (node (lf 44535388872717) (lf 1053958868151484500) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792661942320) (lf 7969876227838769135638) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 12886007832))) (node (node (node (lf 1597587) (lf 5100601368) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 119858310889544) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106505241) (lf 1103496268921569316) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 828755801064947750) (lf 3187075) (lf 3187075))) (node (node (lf 1302673) (lf 1117012562409111576) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 1144014369366769718) (lf 101717107957927) (lf 101717107957927)) (node (lf 6913040483) (lf 7231799293808627335180) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 999917876880851032) (lf 3391797) (lf 3391797))) (node (node (lf 47832447000599) (lf 116558702215244) (lf 47832447000599) (lf 47832447000599)) (node (lf 97926681079912863791333380) (lf 139646433067080) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407411962027) (lf 127555698065428) (lf 131407411962027) (lf 131407411962027)) (lf 3359079)) (node (node (lf 12953329823) (lf 116553870278696) (lf 12953329823) (lf 12953329823)) (node (lf 7449862223) (lf 126450683117654) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 936849887898239002) (lf 974947) (lf 974947)) (lf 9060286504))) (node (node (node (lf 11074183301) (lf 136350985551896) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 981901278542774356) (lf 7449485359) (lf 7449485359)) (node (lf 1558295504352788506) (lf 1103496269324222506) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 7969876236634862157862) (lf 3293449) (lf 3293449))) (node (node (lf 3288473613) (lf 10469687336) (lf 3288473613) (lf 3288473613)) (node (lf 1466539) (lf 139650862661704) (lf 1466539) (lf 1466539)) (node (lf 1603336999258325028) (lf 7305793435686459179020) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 8781587035567761784900) (lf 3260743) (lf 3260743))) (node (node (lf 5972893717) (lf 136349911810134) (lf 5972893717) (lf 5972893717)) (node (lf 1035941177349128326) (lf 119853479051336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856897071) (lf 8781587009179482718228) (lf 62129856897071) (lf 62129856897071)) (lf 3482023)) (node (node (lf 11476983971) (lf 981901273039798312) (lf 11476983971) (lf 11476983971)) (node (lf 16174948559) (lf 1117021358502264932) (lf 16174948559) (lf 16174948559)) (node (lf 1728691) (lf 7674593220167616217120) (lf 1728691) (lf 1728691)) (lf 1080963975456096310))) (node (node (node (lf 1188989886728962064) (lf 131954281152536) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 11216124826914795094032) (lf 126455380754532) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810645) (lf 1103492972534120516) (lf 1810645) (lf 1810645)) (node (lf 3227925) (lf 891813893100847152) (lf 3227925) (lf 3227925))) (node (node (lf 1543675923) (lf 126455381196902) (lf 1543675923) (lf 1543675923)) (node (lf 2089135) (lf 1144030866470584404) (lf 2089135) (lf 2089135)) (node (lf 135805324288199) (lf 7674521155976508391444) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260753) (lf 1044949476315889738) (lf 3260753) (lf 3260753))) (node (node (lf 88521223348365) (lf 1144050655263965304) (lf 88521223348365) (lf 88521223348365)) (node (lf 50032947060803) (lf 1144050653250650184) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411994831) (lf 828753600967917590) (lf 131407411994831) (lf 131407411994831)) (lf 3219847)) (node (node (lf 30239321546787) (lf 1144034160575987752) (lf 30239321546787) (lf 30239321546787)) (node (lf 46734814781461) (lf 1103489670241091596) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 7674737335355692335136) (lf 16712130791) (lf 16712130791)) (lf 116557292945492)))) (node (node (node (node (lf 1106053) (lf 10469687320) (lf 1106053) (lf 1106053)) (node (lf 1342097980609806346) (lf 116561118855252) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 48934106488855) (lf 1103496267982045206) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941725) (lf 7305793448880598712356) (lf 1941725) (lf 1941725))) (node (node (lf 774704907479523466) (lf 1053958868151468056) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1466531) (lf 1080963973643829302) (lf 1466531) (lf 1466531)) (node (lf 14967054497) (lf 6124985642184786214924) (lf 14967054497) (lf 14967054497)) (node (lf 3309863) (lf 1071964475802632260) (lf 3309863) (lf 3309863))) (node (node (lf 117108525670547) (lf 131954281513072) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161600707) (lf 1144040762075234406) (lf 14161600707) (lf 14161600707)) (node (lf 16644964585) (lf 7969741118750436147220) (lf 16644964585) (lf 16644964585)) (lf 3211615)) (node (node (lf 1302683) (lf 12885491752) (lf 1302683) (lf 1302683)) (node (lf 1495237412451287052) (lf 9371927890719907987540) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192074449) (lf 7969885235038023893014) (lf 132507192074449) (lf 132507192074449)) (lf 9060515864))) (node (node (node (lf 106501) (lf 136347495235608) (lf 106501) (lf 106501)) (node (lf 97318390243469) (lf 131952938975304) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426865689) (lf 1103478676869480486) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260675) (lf 7969786164642314584102) (lf 3260675) (lf 3260675))) (node (node (lf 1433739) (lf 139646433263640) (lf 1433739) (lf 1433739)) (node (lf 101717107859607) (lf 9371999931821271629878) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913024035) (lf 7305631306099873546252) (lf 6913024035) (lf 6913024035)) (node (lf 3359031) (lf 130857454469230) (lf 3359031) (lf 3359031))) (node (node (lf 10256777044239291973655) (lf 128653330301004) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 116561454579844) (lf 1035944469373550664) (lf 116561454579844) (lf 116561454579844)) (node (lf 1071986469458690218) (lf 7674728321559367811092) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3359083)) (node (node (lf 12953329809) (lf 128649974579240) (lf 12953329809) (lf 12953329809)) (node (lf 16040730831) (lf 1117021358502264918) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 7674737332057157451802) (lf 811059) (lf 811059)) (lf 126453166161960))) (node (node (node (lf 1237127) (lf 981884780365135896) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 1117009267364134996) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066955) (lf 1103496269726875696) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 7969885243834116915238) (lf 3244301) (lf 3244301))) (node (node (lf 663569) (lf 128653330300968) (lf 663569) (lf 663569)) (node (lf 1581239) (lf 12885721164) (lf 1581239) (lf 1581239)) (node (lf 61029808365607) (lf 7969885229540465754124) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490121) (lf 1044957172494745668) (lf 3490121) (lf 3490121))) (node (node (lf 10404368998033136959498) (lf 1117012564825276506) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 44535120453701) (lf 126450683117640) (lf 44535120453701) (lf 44535120453701)) (node (lf 110621361578709332567834670) (lf 1071984264596013076) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3473779)) (node (node (lf 8338730055520019054755) (lf 1117009263874179112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839167571) (lf 9150639029324633423974) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 882806692772347936) (lf 2023543) (lf 2023543)) (lf 136352327884920))) (node (node (node (lf 352267) (lf 116553870278680) (lf 352267) (lf 352267)) (node (lf 132504104607919) (lf 1117021361992040554) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825364451415) (lf 1103512763743715396) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293463) (lf 7674728336952530599984) (lf 3293463) (lf 3293463))) (node (node (lf 1812127763) (lf 105565331357750) (lf 1812127763) (lf 1812127763)) (node (lf 1144019870683611294) (lf 131954281152598) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 127008828350631) (lf 828750302298767380) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 1044957173836922968) (lf 3424597) (lf 3424597))) (node (node (lf 990879889489084564) (lf 11543347240) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99740291233317385855918090) (lf 1144030862041055308) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773452495) (lf 7305703369191469744150) (lf 140203773452495) (lf 140203773452495)) (lf 3408255)) (node (node (lf 10846928735012546469922) (lf 1117019159478976552) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 12544182333624451366932) (lf 1103503963892465676) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781943) (lf 7231871364596804927524) (lf 16577781943) (lf 16577781943)) (lf 126450683002891)))) (node (node (node (node (lf 1597573) (lf 128653330300952) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 126456723505254) (lf 11745468587) (lf 11745468587)) (node (lf 65426780905495) (lf 134702523744288) (lf 65426780905495) (lf 65426780905495)) (node (lf 210015244697710) (lf 7674737337554715590692) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 647185) (lf 6711590936) (lf 647185) (lf 647185)) (node (lf 3422855189) (lf 8634031089679745056822) (lf 3422855189) (lf 3422855189)) (node (lf 14832771233) (lf 7231790286609372577804) (lf 14832771233) (lf 14832771233)) (node (lf 3244331) (lf 999907981276201030) (lf 3244331) (lf 3244331))) (node (node (lf 116558702747794) (lf 116558702215240) (lf 116558702747794) (lf 116558702747794)) (node (lf 8338874188302428700867) (lf 1144050657679884408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098538) (lf 828759098391920660) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3342687)) (node (node (lf 1826975) (lf 119859653066792) (lf 1826975) (lf 1826975)) (node (lf 5436465223) (lf 9150639019429028773972) (lf 5436465223) (lf 5436465223)) (node (lf 132507057856689) (lf 7969903249436533407766) (lf 132507057856689) (lf 132507057856689)) (lf 136348770959384))) (node (node (node (lf 1409392645) (lf 11543314456) (lf 1409392645) (lf 1409392645)) (node (lf 792728653582860428) (lf 11543429196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16711885013) (lf 1103492970520854566) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 909828290939273254) (lf 3482023) (lf 3482023))) (node (node (lf 1695879) (lf 1117024657037197336) (lf 1695879) (lf 1695879)) (node (lf 9076626847213796245654) (lf 116561118134344) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007331) (lf 1044926382410612748) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 8191246189211708604484) (lf 3350935) (lf 3350935))) (node (node (lf 100066162565254) (lf 1035944472997576788) (lf 100066162565254) (lf 100066162565254)) (node (lf 47834058006599) (lf 1144030862041055304) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177963) (lf 7674737328758622568468) (lf 16175177963) (lf 16175177963)) (lf 3506539)) (node (node (lf 2885984291) (lf 116553870311464) (lf 2885984291) (lf 2885984291)) (node (lf 14966972615) (lf 1080983764853358682) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 1044949473094664218) (lf 2007267) (lf 2007267)) (lf 11543863368))) (node (node (node (lf 4899151877) (lf 12885491736) (lf 4899151877) (lf 4899151877)) (node (lf 11745452199) (lf 126455380754518) (lf 11745452199) (lf 11745452199)) (node (lf 999920078253867210) (lf 134703463465030) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 972878685991010346) (lf 3162383) (lf 3162383))) (node (node (lf 10805715085) (lf 100067102130230) (lf 10805715085) (lf 10805715085)) (node (lf 12953510063) (lf 139650862661708) (lf 12953510063) (lf 12953510063)) (node (lf 13208400242012121219110) (lf 5903633724897170210836) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342667) (lf 7969930297422576746566) (lf 3342667) (lf 3342667))) (node (node (lf 120407060603027) (lf 136349911810148) (lf 120407060603027) (lf 120407060603027)) (node (lf 5436416071) (lf 139646433263688) (lf 5436416071) (lf 5436416071)) (node (lf 132507192090855) (lf 7969714098252183502870) (lf 132507192090855) (lf 132507192090855)) (lf 3375481)) (node (node (lf 6778298373) (lf 126450683002920) (lf 6778298373) (lf 6778298373)) (node (lf 14698586323) (lf 9372063010803357253738) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 972878685319921696) (lf 8121147447) (lf 8121147447)) (lf 9328951368))) (node (node (node (lf 1400971) (lf 128649974579224) (lf 1400971) (lf 1400971)) (node (lf 132504104607889) (lf 105565330669622) (lf 132504104607889) (lf 132504104607889)) (node (lf 12913288357382577569822) (lf 134705745281094) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244315) (lf 7674737344151785357360) (lf 3244315) (lf 3244315))) (node (node (lf 14161191059) (lf 100066027814966) (lf 14161191059) (lf 14161191059)) (node (lf 106115288670369) (lf 1053962172457893978) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394310) (lf 7969714097152671875092) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359063)) (node (node (lf 1302559) (lf 11543543848) (lf 1302559) (lf 1302559)) (node (lf 981897982089117834) (lf 128649974808652) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 909828289865531414) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 9059893259)) (node (node (lf 10847144912193109418018) (lf 105565331488822) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 117112149942421) (lf 1103478675661520916) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161176) (lf 7969759141945038684196) (lf 206716307161176) (lf 206716307161176)) (lf 1053968763756265483))))))
set_option maxRecDepth 524288 in
private def p31053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c2dd46378ea216ea00ac637002918ce31980148c6318c400a462d8c5a00527c7c0f71f1d40b60c0902ca01b0ecc8064fc780b23f1a787c05b1e1d0dfe040837e813301ec04c409580f60252102c05904090e060408380870b02041c2420d80b20832104c0590411081e02c820684170164105422b80fe08aa305c5d30c15102e2ea840a827f015c09f414180ae050204bc07b012d04f602b813c88231754208440d8baa1032204c5d50811103e2ea840e8c1b174c306460f8ba6183a780c07d1e01059603e816486a3016c1a8435380b60d4a7a8c5ef1ea13cae18a8f2a9df7016477d4f8980ae3e22816c07501e205527dac4c100653e8e06a8fb48d37037c049c07b012504ee02b818f0275086634d82188d3b3e8c34e502b8092046a1aac05b06a940a62a08242a04f039c1e946df8d7e1b7a812c6530cf71db433d404180e6033c0208084a04703bc0a18132a04301f40cc9014a03f0774786501d831e031a80dc03106711996131858481531994054501985fe0b0a80bc0e90766031a80ac0e920270ed40634ff3802a3fcc32b50118d92191a31cc0790c723ff2807c67d0d95403602c84f306a53f3e7e781a89f2f3e5c0544f7784a23dda805c6cb0db71dbc36d500980fe095c063438381020e0a32fc0a90cbe1db4323806b000a3faa803c27d018d3e760548f9d02690e1e0408386a00b016412c80c6a0070d941e45001876a12327ffc0b30511022601b80889ffb0e741848ffb86be0d12331c66301513fe637483ca9fef165c28246638cc63fd6325806a8cd319a40544ff38eba18ca7f8c14702693fbe32586ec9fdb197c0544feb83d607e27d2c609058d1d4e3b887530b753e1e2d182888d53083c01d80668d2f192c3544677828e034c108824d0cee1c7434b81f7001e00147c346778c9e19dc7d24f979f2e07f27f4c5a305091a8638e86a09fcf015c0ce813c8d8f1d743634fe58392090a7f1c0f91ef11b4e35f86d29fc3012c7efc2311fbb07240f046618cc202a278fc0a9079a3c7c32f4fdb838e3e427ecc5f905913f5e02b819b02753f56065808500d23f4e32586569edb01647b64fd187b20fca10bc077042d3f3e33986889f9b1bc435f865c8cb71a8438e865a9f97038411b8280812301ec070823701213f2640f811112813f1e12c82049f8b0f6421b8f6a8c83190437d4f6d84b23db27e1c5d90bf93cde3bb870d8ee21c323b1c7650ec5199e33380a88deb1dc437a469b8d363cdc1364f7181be3dc23b9c7750ee63da2336c66d0ede19227e0c3b7018d3de602b819b1ef13efe3b6869a9f7b145c2804fbb8382136c0ff46938eba1a4a7dcc6890c971d743254fb584223ed27dbc0a91f3a04e27dac03900cd19563b786548d4b1a941374fb39e0a1c8a7d8c4cb1eff16ec7bf87228123012c0484faf80ee07047d482190d223e6e3b7869c9f2f3e6c349468f836a0c0231dc0a9010e197c3b686528c731b4c054863b0cd118be34786970c5e18e432386d11f2d1b3633180a88c6b02a432f86630c5e18d432386cd1f2f3e5c0354fad8eba1b327d5c6970e3a1b427d4c1c103f13e9e184841d06953e96033800302653e8e3b786a69f4302047cfc3b1018d3e667cc80a88ce71d743394839906a152c41c4f9d8ce63e6e3ae86629f33199479981328d5718e43554f97800e0d127b8c07b02de3dc2338c76d0ce13e5601d80d3028e3e4e0338f7381523dcc3234f9184ca016415982048d031d0c3404f839f061a3a7c7c18702653e363b6868e8cfb1dbc33e46c98eda1b227c5c68503493e2607c813a8ceb19d43a186949f0f04cc0338f858ce23e0e3b686469f031dbc3364f7f8eea1d427bec6390d2d3dee3bb87398ee21ce27bcc2b5027507ae34b80a90c72199a0f1c1e3003a07aa7bbc1c103ed3dd613686a581521a947b9c76d0cbd3dc602480909edf01641328f6d838e08123a6c405024118fe31f874c9e0f11d425346458bb2191430f46bd8bb23c1a321c6430d79074e0e881d30ba13dae1fa87698df617fc320c6410ed1191632287729ed317643104f678ec21abe3b886ae8c8b19143af85fe9ecb17c42e982c10c1d3d462e98f509ec717642ff4f619e5a00ca7afc6f707e93d762f286208d6f1dd435b4f5b87b20fd27acc12f05511d563aa85ba8def1d9437b4f5785f20bec2d485ab0c2e18242554f558de61c2e3ba870a9ea71c2c3ba875e9ea3142c3054f4f836a12aa31ec63d0d760aa27a6c6f30dff1dd437f4f4b84fe09dc0634f498b2618627a3c12f08453d162138f4387ae0fca7a0c01b005e0cca79fc1cb03920b5279ec2d500fe0724130822a9e330c5478c4f3b81020ee418a83869e73046c01681e69e6f1db4352434d80b60d3279ac6cf1e671d0c33a434f869e3cc627284ef0ba13cbe05c80bf00653cb60e581cd0ba13cae02d83b906993ca61e180c69e4f03fc1f447158eda1c52308c5d30c213c962e985ed0c1d3c8e07282ff05113c861e486c91e3f1db43744f1d8bda17cc2864f1b84ba160a78cc08107720dfa78bc49f0c313c5624886189e2302041878f109e27016c186834e9e230ec41bf4f0f87660d32786c5fd09963c2e3b087258ee21c92784c371089d3c1e2fe861f0ebe3c163ba87729e07177421885fe9e0304240b24eff8bbe17fa77ec3e107c600ca77dc1cf04be083277cc3db0891) (ReplayFast.packedGroup 6 0x1c942654803895e3ec2400c46f0c3104962378408823f049400d811e8fff152c30f47fd84c20bda3fdc48307011fde1ef84088fd710fc1ca47e18a7e18623e1c31506a90e4e2a1851080e31f0c3fe87e1222a01c440185d300f201cc30c85430a821fac40087ff064e0e4a3f9c4c90e4e1cea1c9c3c707251f562a086188677014419a43318662007c19d43938726448487947ab80a60cea371c04d061e0cca290c6e5072d0e5623583df081501c603887610a4101c639c839521da1c3403a8079220618642e085d500e244021cac70d22060e52226c6f50e4a13242da83f2872b1ff440086e3089a01e403987eb072a1fcc1958396872b1c34371807900e644442078321220a0e523c3c3df081d148687b88070bb21f842ff842d0fed11363d5844d0f0e1fec08684710c3217543f98f5f08661f82226c7870ff643e440087c30c2e43dc40385d900ea01e403b85410ffe152c290873b0e7e1ce43b187130e92449c22647878f0e43d487d47879ed611a430c807188d21e1c038807500e61f543d587c302c211845f282db05b2120c04680c6a253089c16a50f588d243dc40385d900f201dc87a87ff0a96148439d873d0e721d8c3bd87490c3a449e23a858b0bf60f14892c42509453dae08690f7100e17641ea83df0fe61fdc2148f6a8a43152c29051238b861862890c7370dc1444603a807907aa0f7c8884f5f80ea01e487483d91ebe1c3a88fc7610bfd4476236911b82c2118288cc3df08bd445e2e3845ea22b11c43d5500784ea401a889c5bd0c31444622787fa8ad715ac2b480c72216443e1e884a6a21b15ac063510b836606b40635109a1c2129a883c4290bfd44161e387e0a20701d403c846908de44063fd90e90fe543fe1138536a1fb09ec2d450fb900243e62a187c2a1ef0b743ea50f58a821f0a879c07900ee43aa878c7630bfd43be1da83d1018d43b603c80770a7e1ff43ff90eb8962148a874c3d9089d439e3688fad1efa4396366800b03f1438e03c83a90e41438603d80df018d437e186834ca1bb013404950db809e079a86cc345202201aa809c19301ce404a79ac41d0eca3cd409c50d7807e033404287590ce2194a86ac4bb0a6918ee067838d008618ea869c47102f9434601e835b068a433e8088068a19b432c74083671ce9432e1ad83611cf1432612d82f91f0d431e1db857ea18b11647805075810a41d40d250c3861a41a2830c0d100864182860c285018a0f4a85fc49b0c313ed62618fb489f300bc07e80ff06aa13d627a84f90ba1131626285d0a17b03940b78d9f8092024a6a4c5d50c3133b66768145029e367a676cced0296352285dc07b02f542e62398618a16f06440dc50b586320c5c2e850b382e6024a858c3b306a942be11d8094a15b15a431550ab9e7e079a84cc0e121313e0e0de86a91f0607da7c3c0e91f0d42a61df8354a14f0e8439050a5861a3c3a851c0570336031a850c03706ca0e3c84fc069213b3f4c043509b8ca21bc41e65099846e425e0258094a12b06740a050938a7e158429c509184ba1664142501d80ae4072847c5a10c31423612986cca11703941e985a11e2d422617b908785220b52842c2db018d420e12d819f20293ca60cf8f28a103160c2c0907f897614ea83ec305068541ee0298332a0f304f483bc02f069941d632a8686a0cf0f0c8335073857a0aec2e84f2984d23ca2838c3bf06a541be29f853aa0db3fbc1e4506b9f720692834c3bf0699419e3149048a0cb19ec0ab50038c9619bc339900300d1405e01b80cb202d418e2c38510a0c30e3c043505f8062079a82ed05b01be0f4a82dc59d0c3141660188334a0af1c8433486470da601ac82ac0070685414e7f88618a0a3174c30c504f8ce219aa826c41d0271412e3908f8a9ff31c847fc504984d2160a823c3f10229411601181e0a08707047df821c8433035412580770431410611e8618a07f0f04789503d854a0b0a81dc305068940e617d82c2a06f1ba41e450358c5209a417b47038e061d5a819c70b089140c61868334a05f038c04a5023861a0cda80bc0850cb60872801c115084e04d27fdc1730c310c4618983110ba13fc6025823d01293fb60c487209fab019c7c28f8e9f5f048423981789f4f0f6419283f29f2b051c7c74f398c12145234dc04902de1a6a3bacfab068918ee039863a869f016c1a74639874a18e23b8c1831f291dbe06b90028edb0e841e64765874e3e9a3aec0731fa91d6e0278f388eb3060c811475580b6405a3a7c1831fe119de0c186768e8f0e7c7fd408980e602223a2c2511f5d1d0e02781e082ab01d40aa415780ea055a042c07301090dd603c837486e701e41b9437780f20dda043c073010d087603b821c86f301e41bc421b80ee086a3a0c7650ea91cce3b287328e031d9438046bb8eca1aea393c7650e4d1b8e3b886e28c671d74319466f8eba19ba390c76d1fd918b63b6862c8db31db43a046c18eda1b6235ac6c10d691c4e39087128e071c8438146fb8e421bea373c7210dcd1b5e39086d68e7b1d3c39e47358e9e1cd2372c74f0dc91b563a786d48e531d3c39446378eea18da39bc7750e6d1cbe3ba872e8d7f1afc3a3471f8d7e1c7a384c6bf0e111bc635f86f08e3b1c743a2471b8e861c6a383c7430e0d1a2e3a1868a8c631dbc31846c58ede1b122ddc75b0b751d5e3ac85ba8ea3)) (q (ReplayFast.packedGroup 6 0x16c02c8e570a0f0da472a441f9dc60da477440bb8176016c20f8d3f246e48aa20fc05b017630146a180bf015a107c248925a883f016c6a240bb86be0d8405d8d511a9a12546aa40bb86b60d841af805724b202ec6948d4b0c12125c67e80d32422016468a805719de1e4c3bf879d0682106c20f833f0bf61d7c0e181c504aa353c3228506817702fc05d805b00b2015c2488495093234e46788cff028e1e649228395081612342e385cb0c52142292ec0bf015a496e82d83d2a4b348dc69d525788b6479a0e2c1830152199c3458f7d030607fc09781a8838707140e18636a4ab17ec31b875ea4a71b3c7d68f330d9a002409a52518c32493e2cf85168a0f18a43d045038a0e17142814c03804a005c2ea8337180549366bd81471bad492e74a835b1d41492674d924786b63a3a922c025002e0cda904ce012411490e30086411e8949060a38de499f7016c02b8d5d028a33ea91fc20f0f1948f62698514a47702fc0129234a2bb061c8ae523988d6186291bc025002e0cd291ac53f07014366009800521b148ce2f6860ca46312bc264522f84f60c02916c3651b1148ae02d922986be0d9469947f180ae19d23d9c7f10f65489e1af83651d1548962f882c10c19488e1af8e9ea44304441fd50d18d52191c0fa87209ab3016402b814b02a2356267bc28f19ed358e20b8d629c6b0c148684df99bf2084c71a521f8d2e09ba671c05900ae052c0a78ce299ef12bc7d885e91efd1fc63f881f30f951fd60a587928f9b1fd43e681f30f6919d633a8147029a339a33accf7028a356a09cc1ff0cea04e290ec021002e048290dc1451b01486620186189bc3051c6f052179b0a051469652158be21832909c46d02c205da908c147029a33ba907c4730665483611682808f4f1e9c3c4520b88da18623ccc7990f220d043c947ad8f1a1ed409787aca413016471982131be93806108820f1c01481e108878ca40b016c1078e0ca407005c01181e6a40311541bf51ff8c9a1b3c1af8343000e01a28fec24d1fd518be31781f8a3f7065409e51f9860a0d641a151f7837a47d612a81f8a3e711cc20451f187923fd67fa86eca3df3cbc1aa51ed87820d528f5c4f322c947a605980b10c5216128f3c30f06fd479612780cf0d99478e0e982048dbb0dd42ac871d0db9478622381568cb7092c32d51df8316199a8eec31d0ba1476e05680ab061e014401951d988b63c628ebc25103fd47561de852d063a0e028e9d10b2379474639e8710a39f206c088893c8f4f04443d351cd80b2081c01480c6a3971d8439284c8a39315948e3c5f30c55471619483fb0df21bf439486b5099e470e2db82a2a3830ca48dfc4b1099146f623884a6a3770c9c2644f67a3761ca426585af0b6e17f47b382a2a3771ac43b382a30b6617f28dcc191225546de0ee82a30d621acc39486fb099616d41fa51b5865211321f7c5b507de133a8d9c7490b2146c630b817902ee012404a51af8dce1caa3f9c4b10fe614728d6c4b10e461cdc28e507f810201fc83f51ab84d616328d4ce3b06b638f28d3ce2f1c7e146c72451a583b2132a3a5c7270e9532ce1e3858a995f46946598389195d46961c5838d1b19468e2f7860ca3430cac8cfc7570df60fca8cec07b004e006403e919b824205ea8ccc5470c3d463e234918ea32f01ec00c807f005245e28cac7290d6145de03d807f04f645da8c9c6170485463603d807d2319464625884caa31f020403e848508c5463623881b502f1462e1b8851ca3130dc422447a9810201f423591808f171e2c08887a89eb317ac7ac518787ae10ac1fa518586e2148a8c1c6b50df93ebe03d8027003201f47d78174a3030f7c232517f8c2e05e28bec03700cd45ee27185d0a2f3079c12251778a86090a8bac0b701560a228b9c0190052079a3b5c5df0ed518f631e8778a2e308e4142476b855217fc321876aa2df00dc84f516d84be073c103516b84b245924e8c04d012926fe4e889bf064e26ba8b4c5af0b6a10820eac5d103aa0b528b3c0770496199a8b2c1c7040d402e1d283090696402c1bc5163837a18b28b0c3a90612136c1a5515f89b60d228aec0f71f39456e03c83a70e414566070822f0129455e2f0861ea2ab03948a9c191018d45462d182ff0505453e072914d8326031a8a5ce9106ca3aa28a4cd2906ca34928a3c3c106a545162d1914387660f4a3b9c7730ebd45062588f0ca27f0f6422550cf89a2369678585fc9aeb12c42674d53a256031c03e82d49a3b0e2c1c48c9e99eb18fc3b34ceda19e0d0a672cced19ca05140a78da50a3635d2672cd1d0296339428d8cf49a3b347428d8d52a27b329c0a58c8e9e6f3cdc225513b86fe14f289cc2c30c1d44de07380df194944d601b838b010d1afe22383728d471afc3515133809e0482898c1c10cb7021432d8216a25f061c07b8154a25b3f4c0425047808a411a895c07f04c2031a893c265040919b61b383f10cda01a2890c0ef01ee3242336c66d022944563188648a223014c0f35105897a17dc2e85103816602c431485808d3b092c136869d042d440612581bf043943ee2c48270a1f3065408081408f870ee43e1477d8e261df4388873d0a9614742d7861ca1ef0b4484450f58476038404a428b8c2e05dc24b846085070a2c0588282a1db0c0484184aa9f6312bc2654f6b89be3d7e3978722900f) (ReplayFast.packedGroup 6 0x2ec0a6810d092210840be8788987b083c7024219817634543448da30c960534069803900b6016402b82191ae230f407790031cce395a10cc14d01a602fc05686a91cc61e2423882189ccf126c2104e6380b6005c01181e71859368e05d814d021a434c3c44d21802e411268ac0bb029a344e06981a49a2301dc0e0863099f303340434ccf807e045236ac025002e11bc199458f8b3e3c8a210c0bf015a086668a83d2838733d42c540bb8386016c02c842101760d9410c8d131caa30f472c8ccf24b9086621081c304321b5424d805b0b1e301430c46d5843202ec1b28421246e070c02d8d3f18fa1b52674c14720d6019a667c021002e100c238811c8dab008400b92190241086605d83650842016c01186d5199e08640e081bd19d2106c7328d111c3d33a602d80170046399c711823303d1333e02d8d3f0836351236ac0bb06ca48dc05f80ad00b649240e2924a843302ec1b284210386016c02b82191b363b8c2508df3028e02f4056805b0f1a08441078e831c4616848b84219838602ec1b2842100b61824927841b1cfe084428b80bd00b6008c2ce853f0a86164c91d822b1db63b9410c8e648177108491b81c30176016c02b8e8b1a6631b46c4818b0daa3aec06b83a11d8218246748de5093a1864690805b00b2392c9278e75042209346678cf9247a07e2690c05b00b2392c01181c1037a398c70b8d1184661d0a667c05b00b2392c12686931efa1b348b380731cc6333c11a8f7099f3016c02c8e4b017a008c2cf853f0a86164c91d8e7504563b0c75c8e630382086628d821899d3016c7458ec10c1234cc23a81a10882100c25346d5a46e108402d80571b12070c2508de5028e0f1474584251d820dac30486d50f3a300e3b3860088430d7c1ad9237038602ec05f80ad00ae368c601842119d21824220840319f21e4c20e8d1099f302ec0e1923706b60d7c6d18c0319d218242208403084202fc056805719f2344692d8d8c99f301948b480ba99d30d7c1ad92370386016c02b92491af633e40a384a11bad300e02b8ce9083a300a67ccda306be0d6c91b80bb017e02b402d805900ae49246bd8e3b07a61e142d18e6c98070eac05f80ad00b2015c6018d3719d234441e9818b0942126c2d18d1519f2348464f814700e633aa6d1c35f06b602ec91b81c300ae3b346c9841d094237b40a387928feb05a404944dd8a9a13723dac36106ce3a2a0e1c1c3004a008400b847108de0ccc3fa81230f6936462ee85fe8feb008400b812300b60d841b38d328f6b016c6a0835b1a71070e05d81c308ea128a0e1c0bf015a015c3fa835b06c23b840e1925b1b45070e05d87f503860d6c1b08d91083a48dc3da90ca9b23016491b8e4e8feb016c02c87f51cae0d9c91b8e4a8feb02fc056805b00ae1fd460a925b1b351fd60e1805b0fea48dc86647f5842202ec3fa805b18f6186491b8d910b3a3ba23c2c3ab031610743c28ceb81aa084412687211f3a191c00180668f6b08443da47f5882a1ed20e1c1c30fea0d6c1b092371a711fd605d805b00ae33ac3fa8d40a43b10543c9521186be352a8b4c41d0f691fd620a87f4a1b7436c1b0835f1d51436e74e83691d35070e0e180ba9dd33b041b38ee8838710840e1508b98f60d9c6364fa986b60d847694c7d98f219161b28c6c838711d40e184a4880f0d841af8ef2838702fc84584a2817702ec0e1864506be0d6c1b0840718f93e0e05f80ad1da63b9e2d183d2880f101c76884911d9131f632281c318f937c60e08fea98fb0d6c1b08ee11be231f2770c79518e537c61b0835b017e02b491b925b1da531f61b0835b06be009400b83351d91191605d81c300b6015c0118c7d0c8a37c41b48d9521b6052c91f8e1e9be3016c01280171dbe0d9419a8ebc9bcf09447d44c7d8386015c02d8de71b2e02ec63e84991be2051c06980591cae008c77086a921b63882770c05700b6365c24c8df10306051c767c0d320d5379e1b3805b1bce48dc7604e7b841e3e0a6f3c3670176070c63e84911b22016c6f38c6d20b5379e3ca905a9b2302fc05683d298fb02fc056805b1dce31f41b383691d7e3bac770840724b5350e3b98fc29a2b005c81787a18a8618623cdc5ed0c151e5e0c181a88f2b009400b85d5066d101e0128017080e0cca3a6c0bd015a0a22210c021002e10822c7c021002e352409044218baa04820e1c4250176016c02b81c306ca0d6c90e85d5087e11bc2c78ee11b2a125c6f781470f3a1e4c2ee85fb0ebe3c1437f842107b61e5424286210f41163e02d849524ba3baa20dc0bf015a07162ce83d2838702ec3a68495092e350c2478d15084a48742ea843f080a1e4c30c879d0bba1dfc069805b00b2015c3cb8ebb1b1a39341a0833f08363b342fd87670ebe18fc0e181c504aa0934767858f0b261e6a3cbc5dd06be17ec3b0875f0e4a1bfc8b484c90f2d350e02d8d431a9f37941af8de68e9b1d346a7835f1a86355676584a11bd5353e02d8d431d7d1d3602d8021002e353c3a68ebe9a9f034c68a842500b2015c1af8d4f243a10fc20287930efe1e7476b8d911d2639441a0833f0bba106c2fd875f038607141268d51a19239ea6a7cecb1a8710149224d158042005c3a6805b00ae34541af8ebf1b12125c9204d159a2a3b2c6c68497028e379a68ac495094236440a38dea99fb3a3c24a8e928c8b))) (q (q (ReplayFast.packedGroup 6 0x40f606b91f08dbb0ea436e503580a60cd23cac3bd0f29400e309917889bb178426e465b81ae47fa067c0cf0cb53fa603991e49f53037487d4f3583163cd227cc3c109f118e606b863886470f1419144218a821082667c0f1199d3ba67d48ee89fbb06248f04fcf875a457a7ddc0e922893e8e12d91549f0703a47f44f79807e02127b9c0d121411db606d876c9ee3094c7dd475d806e1d7272ac46d1ca934562358d149aa3014c6a84ce9873a33a23cec1990f393dae01f8cf89dcb063c09e4ee1820247ea76fc19f20693b6e07190ae9d9f037c8594089819602220e2c4e703893b2e0cc90c48133150c29f8df3013202cc04b80951ca2007c1c240998a8614fc6f983830702394400f80989be737cc73f80949d770e0c1c083df1d730c3c2074e8787060e0418d911a9cff007400f8e67845603141c04e658c2e18ac2e382d308c1398e26d862e8ff301d403c80770e161cdc87985230ff216d42274e5582c2118a728c6171bf3058423085cf05a937ce05880b3045600c41c04def9bb219047814deb8ec617f26f4c1b5237934560b08d149bcb071c1024dd98222461a6eac1dd0995374e21f860e9ba309641054dcd805a006c0f34dcb803600bc19a4209838e08226e2c0d50c5d0d1e18283469b47038c04b4d9b877a098c298857e8c5f43643174d998382475a6bbc04f024535c61958d749abb11bc205432386be0c8a5b0c54d0a962d8220fc2d5045a3cf2203c407083d3556195832913591e3601b878c9aa308b47ee4d4f88d234561ef846099fb17441888cfb897e00ca674c30707120dca61ec4eb23d91e5629883808467014c0f28233217d1e36065912d00cd1e266fc821118791dfe0808f788eb3230c0ee88ec8d770a042a182888b1f03940dc8281051215f623887a08af715ec062857c8843089c12042a78a9a187c3bc86bb0e660a9c2db84de867f12bc7d8854d1ed507162e285bf0b96074c12c8206817b176c25791cb0bf902ee26d91f4801f02f405d800f00ae0d841ad92371b1d02f605d800f017a0d6c19f849b00ae02fc0568619246e07146c9433f80ae1e5460940bd801e02ec91b805706b60d7c6c640bb801e016c05e923706b60d7c2c780bb1a9e125c3c48d54817702f43ac800f06b60d7c91b858f1d9a182421080591c9a02ec0a2833f0f1239dc765924f091e18622c7c0bd094202ec0a2877f001e0d6c91b80bd0eb2016424a878d01a61e24728833f0b1d1e2605d81450f12003a3c6c0591bd6372c6f6818b075610743c68ceb1ba532de17c85ac9847182428b47f182fa05923cec45b02c91e660c180d91f391e4e10b86a122cd1e3e06690748f1b18243c2c5a30a2d163e0c180ef1f9e163a36ac6890349163e3c18d511dad0cfe0c180d301de3e8c108824d0c8e192c3388f8d0e9e0d0419f90e488431e5463840bd801e0d7c1b0835b08423b2436a84071dc202ec3ac80bd09561e142c78e868f0b016472d8145240d108605d81450f2602ec0a2800f0f0a1dfc1ad836100b20cfc91b8e4f1f0637a486580d3030610823c2d237093202ec0a2800f06b60d8402c8e4f1da23e0c3c290ca8b1f163c30c475981761d640a2878d001e015c1b08d828f1b02ec08687590fe2003c02b835f0942486a3acc75900c61e323acc00f06be01643ac878f1c821aa49018e0e8f1f02ec01c875900ce1e3c3cc920324111e6605f80ad1dcd1e3e3ac800f017602fc056805b00b2391c7d18e7307a6166c28187988eb348dc3ac4789883a1e4a3c1c18b083a04d23acc6470ce2003c1af835b06c202ec02b8e911d1e35ec07784a119fa375c20e874e801f016c00787590f0648dc91384a11d351e0e05d805700b61d646be8145001e436c74e8499243a3a7a3acd237001e016c3ac8ee909420c8a3acc00f05f6003c05d87590f0605143c7478380b6015c9168d948eb302fc05681c5093e016c30c84a121150c8e76083651dc5086610c836906ce3aea10ccebd06ca3b7a007c0bb00b6003c6ec82191baa0c8c3ac823b015a005c049805b18461dae23886188eb302b400b80948647016c01c8cb701960c8c248c65701090c8e02d80571aba03bc0868cfb007219bc08a83eb1be649148648de506ca37ba10cc0bb001e016c02b8d5d01de043467d80591b9a3e8c32386491f02195406a8039022a0fac9228de5064a0c8c0438d11196e37447f08dc50f06458a007c0bb0072016c02c8057029a086424887590146060c6be8d711b2a35dc1b283691f4608446c48d971b36191c32486091f1a3e0492283eb022a003c07981f70ed61e723acc0bb01a600e402d805900ae1d6472a8d951cfe0844674475981760534069803900b6016402b8365034a1a24325866f0f123e8c6b887591c951e2602d80571cea35dc3acd24501de0fac08a449181a602ec01c805b021a02b402c80570f12124462f8e3d1afa060c674847121a6414c902449189220da41b28789017605340698d1503060be40d286890ce640f43ac4d1580b6015c0128017182a36246cb8d9b0c12483c9284491843202ec02d8e9b05f2016c05e80ad05123b8c02c805b1caa1664772825509211e2605d814d0f11124602b805b1b2a016472a814d01a600e400b802309221aa470f81e1046e08b466a91311cc912460c1814d1d9d10867d1824d1ee5086610c818300ae016c0c28d99182a) (ReplayFast.packedGroup 6 0x44e4b48de91635043e08780251e760db408984791cca37a41c18385018a030c1de8031005e0c74934822b02ca1d6416a8f570b92183c21284b90962132c39187372396466c1ec88ea897325844a984b912b1149652084b91489148e53784b98aa6178429287770c3d044e08785d3004a0db430c8383070a031406183b1077a00bc87e847124be0854935410f804a11e4089810e88f30ec41c1410f9e760db41c18385018a02cc06183bd20ea00c40178303063a08ac0aa810f144a37a4479410f88f2043c16b8fc71bd2059416a85c90a124552087c10f084a128c238925e88f30a046f488ea82ab23d48de81b5144d044e01288e906da0e0c1c280c501860ec41de802f060643f40898b0307b22c3456e8919233611c489241139cfe043c21284a308e2497c10a8522821f0f642ec8f6321e21d843af870f0dea1fe422490e907ea11e4089810f053a05543a986810972005273fce7f084a128c238890e91d300941c183b1077a43f458f8b0507b22b7c5878acf0866466a292c4b307b21c3439c875321d223a42925287842a0b52942c28f24a949be2ff87610e4a4704517526d865611328cdc32b1d0f466c37c83f29cff2bf4258926d15a9399673f83829be70ef487e891491d30854474485194222994097885091d3054c14682d4804b00942a18df311d2150c47348e9804a23a430b82dd0c264a149374e518c2e394474383bd1cc949be2a18a252392150c9438a1524de287a943c54314394a162f691690c560e048ea831b08c20b442e85109842a43aa474c0250a8637cc47880250a8637cc942928711d223d2872d0e50e5523a6012854311c20b5c46f85e5051e12c488487230c6e0f5c4745109804a150c8845287804a150c6f988e4a50b00942a18df311d94a0e0ee89869be7185c6f98e50a50312bc2ed8f0ca4ff0a3c2f48636a4fb07744bc527b852217dc15f527988ba174293bc0c10371477608888109bf317b43154025804a37e416e88e108da457c743519b8e5246fa8bcc5db0bf937e68bc8df9004a239c8bc8df9004a466c478515591ea455447751cb9276399c49a519b804a45e46fc91cb24c6239447688f311ea4144470845505ae466c16a88df0eee17342f2861f0a8e154c93488eea39737e447288ed11ea17648cd87610bfe10a4474519b8e4a44226fcc46d1bf1417e18d91dc9cff0314059905e9ccf12cc2a9851c9be7399c73f8df3233545e6012917924c2239a8cdc161233545e6012821506da4984478926111da43ac39d872711ca44263ac8d70a0bf0a0483a4e67805a00bc73343ef8096024a012c08124c20fbc884905108aa0b5414b829122f2417c8b48381004a007c80381e70481417e93b905f05ed45e605780c30702007c0499178a213442493083ef20be242a884c3ef24c249dc8e582f1010211a48af8381004a031c80383d12212090a8e5d1cb24c20fbc82f8914a39749841f7905f12362464484891109620cac8e58429121949de05880c504ea0e04121801f0125417e13d90750482090c1c0804b20bd49d62dc83f8a4e3038c049526d8656472e2648f0b1ec5439637d83faa15f11a430c5075876243924a6c3e702c61182332c1dd1f610fbe93083ef0cca250410a926106da12c4875873b125e1c9c8dd891e87df0fbc234905087df199493682dd04f60854930836d20ea24dc195896712d217644a685ff0ec21bd41fd82a107dd2536214894c87df17fc3b087250dea0fbc1f95075a1d61cec39f87270dce49c43b18939127617642ff843710251996930895b24c224f493682dd04f6088c10f821524c20db483a82d70cca25844808959051e42bc1eb89488ccb498c3325075a4da0b7410a926106da24cc4af89610bb2472c2ff876120ea0c9449151cb8866248a332c50b0bde19948e5527387620e02938c32b1ae20e5c0ec8083048d19962d683bd23aa081433240bd817a2c42937c32b017949b6930890b042a49841b6891524d7244448490eb0e761c9c6b881dd118d49a62859170a4cf0cac7a1526585224412931c31507720e02291c5231221498623690cb82c2432a92fc165211149760cb8164a4b7165c31552598bde1422927c0811dfa1024205830f022e00ca924c47708913ae6040803302363ae2922c0c305ed3d4e7a9844ea4831cec91fc727237d48f607d811a8fcf003c3f347d1801e1f4291dc28f054502fe01280bea45b172c27f521987b24862915c1111f8948761668c28a43700bc00f8120a43317fc3b086f50e1a0fd4874810d02a605ea05fc0bf070d483e0738178a413401c2d450af8966178485752078df61caa902c5f30a1147fe2dc83f4a3f70ef42c051f58ec217f26f5cdeb0e7547c63b08600a3cb1d242c551e18bc2153430e51cba44a472a8ebc4b11ba9472e1028502a30f03a414451718bde13fa859cd310b1234a2412c1111049148e25885230e7642cc48c51698bda42b28b1c3d921d23d541f9515fa22642b28aac5530d7945162268760a2630444407511b81ba3fe287dc4b1203d43ce00f81e6a1cb0ef42d450db84f2091a857d0af0a493fde3b985fe8a4b12cc2a985248ccb3fdc33250cd86523d12865c4610b821862862c73d0ef6187a859c7631f8542be3a0873aa14315348ab508b8bb23c3283ac6f50e720fcc2da8522a0a7003c3ec504584c616023d2c00f0f49)) (q (ReplayFast.packedGroup 6 0x11dc1ed92aca5cb02cc24652e386522cb2970c4b12572281296fc44b0e1e1bdc7e8832915164ab443a4b2386562c8a8d0cd7b0c12364a503c2dd140e288450b91091429281e72882ed14d2281c5278a5b148212c414785eb07ae4682591c32916454b76238856b0c55190e1ec8642a1970f641ed8b909ca311c42428e551ca2432a96dc47308154b4e80f8978942329941ed8a10a4ab4b4c52c4cfb87b2495225ec4bd19f51dce23b8772a5b312c44ff82ed144d27fe50c83db250a27fa96bc5d50a8a18627fbc5d91fed300e60184caa5ab0f5c942474187b61d02969ca6d07b228469428a108e830a3c2f28740a51b05849468a6ea5a33f341e452cf9442286c4ff92cd89620f6494252cb8aca47242d390830b494b263608652a27f054c89f4c038e52300a963d24125653c2e78586008f27092c3c952858bbe4a12785cf0b23214ab62f592aca58b17bc285860c9ae33dfc6b852ad825e4ab23abc5eb051e1d5a595c32b06522caa956d2ad089540ce8198722a5870f6c960c47708954afe054871b08f93cde2f183db08ee3cdc31052bd86e21c0283ac02d20e94aee194919ea51b11b494652b9851e17ac3a052b7a1f23f5c016829914dd4ad67d991909ef74a345374623a5663dec31150c5a18a4ace258851e83ab075453752b18e961642957c1f309bd4ab62928422a3a3474428e52ab80620fa2954c3f9240e46fa8c0c47302c24602953c37107214a961eb8e86a2130dc41958fd122c61be40a9873d22120b52951c5ed22714a861958fd1253f481c268528d803a00b49464711878e0e42290c5210e214a760bb817925370124090529987ae467a94bc54708ea37e294ac1051fad3e067c086caa52700740168120a52301340bd528f8702007c946c12123e91ff63fe82d4a517152c2f2861ca5130eec1c0526b864a3d12934c0b123611cd63b3873509bd1b0e31686c3065d49260c2878ea4571b9437c476988660c943b48fd0a4331a0400a51f582ee05ec06f8094a3970f6478451698a96162a153c5e5054d457e0078790a2ab01f40148a6ea20f0eec73250fd87060eec1de8df883870f1c0e14ab786e22ada878c19102ed42ee0708284a0eb05745374f3b852e0a640194ebf80fa42ea75cc5df0bba2a0a73fc0c501660a12733c8a306e2221a732c30f070137ce2e383fd0c1537ae0a98f089b4b15342c54bcb87820d3255bc3db08ee1df42244a678a961af2478c4770c391c061ed92488a4b1c0438740bf8bb2177c55b4025804a175405f80250a4a175423586190a8634544784525804a1494237843f09460ec423c838107be0c3c0924525804a175429280bf817e11bc23c84a707060e1406280c3006200bc00f831b061e299c75c840f02ce18642a1822b14de42242e490ac976317dc5d5c4bf0ba12c6e0ee898491db172c2e388ec94df0b54130822a94cf11bc6f48eb891db080428445258a4a009423585d50c32150c68a88f28a4b149401285d508d618642a18d1514ce176447684b1203e230a533c46b0baa186416e85431a2a23d2529cf0b0bf5291680f897092ab0c3c19d45258a4a009468a88e08a4b009405ec5d50a8648e204cc053009e103a012c099017a29540128099017a0e0c1de83b10a8643f457440bd817a026401289551e760e0c1c283bd063a49a41d885bb22d20db452c8a531cce1cec393852492b3154c7338f7b22ad255605e809911df285c2e985430c3211c448548e98ba60a442f885d08a4b29448eb8978817b02f416e8099004a3cec1c18385018a0ec41de8031063a16ec11585250b76295a292c3b1077a0b5c2dd8a050bbe0ec41de85bb05ae03141b685250226172416a815323ea1c34527844f0c870f6c52645258b7629642928a528b77150c87e40bd813202f4576809905da2a0414791c915ce12cc01285df15c60db457083db0eae16ec31b87130c861d7c22482a9082a17ea05ec099017a2bbc57685d90962407c4cd45258bb237ac73341559b4a46fa05ecae501330264012852502aa02648e482dd16322c2456c832b0179055604c82dd02aa00942924155804a11e404c8383070a03140598031005e007c474809504560552475c3d909730f5c5d54155a15a175c2e480c306da23ac30b84a305aa10940a9816509720552475c8e108e2457a474c099004a0e0c1c290ad0bae16f42e4802f01860db42a1861908e2059416a8215122243ac39d8919121a1d8c8834525a2d20e0a291c1dd12e512e625c87610bf62924535832b22c512e638690e914350556538921914cd043e11782d48133009479d810f0a860e0c1c283bd005e007c18e830f11d249a4090809914f205543ac8a69109a298408884771a7505565de8b7f17622f2c5ac832508ee0d0475f409986da009479d810f0c2e150c04c8383018a030c1d88385005e007c018831d077a23a493481550946109411585250a4612e41958de9237e1c8c39b8e6711dd148e2918a6691d30094087861707060ec422084a28973497c090817b02a6286c8b1832b1429044e1028508821f009423c810f0972009423c81130ba6043c30c84711be60e0a3acc32b06522ca2089c10f004a044c3ac47f982220fd23acc479097339946f488f0822700940878479022612e401284790eb2259c6f48b188eb300942ec922b08f20e0c1de90fd10d912e64aa8de915fd) (q (ReplayFast.packedGroup 6 0x369e73882111c85363605792e4972b09a42c24a69883a45723fdc46d07ce057c3fd846d14d211841c0815f1e5d12e686584b91729056e0ad84609b13003c57087ae99b317dc66c85d09ad300e403446dd8a361b72570cae11c0237d26a9c2bf19f704142e84cd985263362672c04d205d337605880b30b092b861098ae099b30a540194cc1801e1eba5dbc267040d0fce2d883f2912314944484b919ce62e3e1088e4695c338047194ab580a2048253cc47120a129be07e80ff0ba129b62a0905094d311b422f4a6181f605e252dc08d02f129561f3846094970974144444f87b6113a520c2d9210928be2a0876a9423023413c8242941728445058435084e2192508cae1157e10bc431489191222bb2292c5250852149421b88649417217c2158ac093ff447472a828b87ca0e02067c28b019e10d42158b4a91232be4215887090a310cc21c88908dff1bfc516843910891bfe2168431107d149655f842d15c10a360ac848c85172e4444c842f1679033e4408427114d02fe23880bf0baa033c30c828b0a8a0b5c42882dd0a4a17642ff875f0dfe0a345348a0b0bb227fa146c5d90bfe1d843928a55140228a441f8a2f051a28b2292ca7909621492428c2dd08e2175430c81b507be058468a8ab503aa05dc8d88475033e0a5c14c926323b60f4409e8ff71496214451d8327148127fe5308a05109914965088a6c8517033c16b80cf08e202fc2ea86190a8a0b740da828b09560f448d8816119b10a2e16e843f13fe173c292843f256e11c42ea86191a2a0a2c0ea8495080a498c5318a49109e28e41938a41025e283a520cd8d06be36224ffcab50a4b29dc5358a7d14c62924507884f051b17ac1ed837108ee28142928448819f02fc23880cf051a173c1488a410816102408c8335061e07544ff4a41851a0a442e780cf017e1754238861913fe058468a8a07033e125c93482f68f8b2a1c436812f15e90a3605f80cf0f8a2ad451086010ebe3c143b0872509620a342ec8621142646ec5208477147d27fe52d8a2f159212c44ff47c5819e02fc1768ab50f8a296e30087610e4a288452ac4b12376290451f8a0307b64a123e2c61b017e2ad40678a2f25b228823c6c4b123750a3652591bb1475033e05f8471051a033c2e785c9052e0a44205811922720b1c3e28a49249e3a940ea8a7706e229aa0eac16108c9033e51281d5051a2e3c05f85d5156a336483a81ad027a06cc238861914de35742088cdd0b8e0f846f989d10c1e44e41c285930b3e078c16982b31442295452d80cf0a3638c4660820f19ca1e32537cf510baa2ad466c907508e218645db81671dca17c479e8a6f0c16183c159803120b6164c2cf838506a2148c6fd8e2b1c4a389c6d38d691c0e388412684db030e18e266cc471094a12ac0cf83cf09192e3e5c78a24956b0f7c0b08a6f00622ad25dbc1ad02ce1ff25c7c4710a8a414255ac4711a2a1fee3fd84648517058414547e7816202bc17b41d5817e0a345c785d508e2186417682f1254607542e785c905320b3c5038cd90282122476f83831569075617882ef08e217548aa87e7176e102c0ea8167094a12ac91b90ee83ab0bc4177847114de075401186270c86128a5dbc7e708e20bb41789075028239442ea92a30c32171c1f083ff19b20e1476f8cdd05a62ad61638d831d663a9472f851b156a2edc09788ba99bb11c4537801d23e91f9e23882ed05e241d40a08e5122aa0bbc2ea8619081210442e383e1070a336489c82c71b063a947488079060e33740b384ab0fce43ba66ecf3d14de36c470881bb225e03dc023921899b3128c2ca862a971f11c496b80be819f39747448e6b19ba00ec0de80ce94b73a147348cd9007606fc0674a559bfe389428d8e2a863f0c7c79d4a45861a0d42321c3cf07a2354a225c4b10a390a3605f843f144902fe32182d7051a112c7bd8a55017e17ec3b092ad0899281623b8a5a851b12c4321844b148a0a3414c829105ba2e3c50292550bb233ec9374a05852212c450285df25a52916258864308964a3416e82d724aa1764812926f259a2912812c5d909624b4a7bdc2dd0c85295e1eb89da8c87285c32182910896295c96746438c863dea527c25b05ed190e225864305da3944967464395d2394422584b1149e190c94282ed14093d1e2fb850094b70f6c7a3444b94b6112a743c32b25c52e3e0da8471170f058494e4b23a04a44ba52dc4710532296c0da8a4c94b7288452b8a1b142e0f648cd8e87065228a252cc2c30c19295e14c85cf08e2058488e846509064a3a526c2d12539281e242911c912f04448e247598e4a4792225ca070eb2225c9468a4d176e2e1c5ef8bc507ae0cac23b83f30de61c2c2258153171d29365268b8f02a6295c8848a6a94af2df45bd90cb08ee112c38786f71bb22232526cbc922122e2a44bca0714ae1d667bd82d7171e054c0b081e30662296c44b83d9149a1d6453c8fd10de61c2c225847714c129368848a4b147e0f6423b92de912f225c5268a5908ee0f6c22592e10e1d296e5278b2314b627ac0ee8e0b1c36182470e4a5b94b62c8c9524f7b971e054c0b08f7b14d22ba453c8af507b211dc225870f0dee3f44956c32b148d225e44b8ba09ef72e3c0b08a1b1ef62b848848ad29ef72e3c0a98f3715de442456f4b8f88e23dea54fc6db0dd5225e5c78a9f112e) (ReplayFast.packedGroup 6 0x30347c6820f23ed4ece2e982cd18014ebe2e9827b275e4e8e2d193a2a75f03b4017801b275d4ec606b8369079a3fbc03453af8ba617541668c631802035c0a7866d275b0ce462e53ab9f9a0f2a9d4c5d5048a400c83d53a7a2da45ac12253a58ba609ec9d1c2cd18d14e861628c68a00700c400f9002a73f408c2208c72a0470134811539d8baa0cc29cdcbef18da498c044838b18dd4e667ce9253272f00441a153959c26083c7235393832e0b52661c81d022224fa65fccbf19854e462e6852f05a94c5e2e882cf0a75348e0ec84209a33348c1088d1888a3114498b51978a86465a9c7c3d708520fd234ecd291a0e347c68d80dd0d3947461b891d1089141fe2a0907ea71b42fc2d6538b88d21192843c07f00fa421a807c765201e3f729c4c54320a12eae2f98baa94a7177452991bea70f08bc12d82d5270b065c0635383844e10847dcc24501c2024a0d5cfb903554e0619591bea6f34de4643536786be0d949b3537f86be30b29bec5d30a2d4dee2e985d508814d9e9b38c7ea6f30d7c63f4c1586be31ea607cc0f182a304c06b8e34982f035c06a8c56981f305c2d18c0e83f706f410781faa6ef25840ee88dca35f0e648d784d0a6eb1b24382501ba036079a442c32711094dce80892cca6e3038c9b7c3b107a54db61509280a6d706d425253699efe13229b3cc7500a6408a9b2c1bd26c709340fc536181ae1d3a52ac1c914a939762df86131cb9408e2ea9022a6bf04444a2535d81c612aa9adc4af0bb6407a95ad2b50ffd4d662a084bb0a6d4abe2f492aea6af03ec3ce51b184d646c285cc5d521714d5612f85089aa70c6c22b8386857f0afc0cd8d5302794d4e15d8140a6a3088c16a4e1f86c2387a82cc01d20b1464e0719192a69f099415991e285cf0f0c17352b18ada37e271cd2b109a138261e183bb21a937f66fe8211041e38226fecdfd042638e29a6c0d5049602a29a5d31104261a5a91cc5d52471420e8418df8a69311a42388164a5cb11cc9725347809640ba819c3d909620cac264837120654d168e0843314a54d0e0288408a6830f6c8c45279a4f20b52728c4bb1ca14cfe2cc8d9aa67b03ec07f8460a67711cc20753398abe4352842c07f04c6421299bc61502ed4b8e97188c09cc70eb47315335819601aa999c3b306a54cc625180e709494cbe21f860aa65b0d6418281c1075a1dd267accf50b2128260ee8a088fc7146c3f14cbf842232fa988c03b26214cae01d8068a65308446b9532784d21602992c151028e360a34ac2110d294c8e0158334a64300dc04240f781ee04d26a4c46f1a914c7e07b8156a63b067498dc0f90279495e1dd9256a63335341af8d44a62f0eec8f3531588de12540ce840b07c604f2989c31306691a5e34b826c9f733ee403353118426019a987c0e907a54c3620b843aa61700dc0345309815e030c1e94e6587623992983c19d027d1a760df869c9eeb01dc1258f74a60b150453c425f839e097c1025303831e05da980c00d00263faa78dc25d1ffe3c6a97fc3af0ab94bf62a18240a5f711a42428460a5f303e47eb52f784ce082a97ac19b027d364637a8dd88c8319046c841e980a6406c0f452f3873a0f2a978c05303d14bbe2e5846108ca0c7494452ed87760dfa38bc47d02ae19f438b52eb8a961d648c852e9878e0c9c2c5874b09914b9e2a5815508960e242c552e59dfa10222ddc5470b754b8e8508fb31f6146c625887290e7a46c42654a5580a62952970c4db1d4137161268dc49f3f1c9437a84d105420fe231ec5e50c7a3d72023c18d00fa039c7cf4015860e011c00a52df82da059296cc03901e2034c96bc1571ce601a28fcc3ab23f14b4e1cf841723f14b3e03f825f018d4b361d2830906854ade078818102ad427e1b3838d213d4ab6080879ca54b0ec46d18093003e012c21083808cdb00e4336504d83164132822c53120894a3e2b08536a51b03540354de1897643fa211c5c70c4e44721eec0ef07ba108a6c2cde11b094a161b68534a4df003c3ed526981a649560d18fb900d1493e1ad8ecc99eb33d42fe521980b6016471e841d1c8947962e685c5057d445688a806aa38b015c67951b1a566076410a82408b4f150c13d85a6a1ff150487f4fa989f62eda19fc5e1067d33b61278fa88287050c6764e518a7e39420eac46d03a93de60668f7882bf11b40af47f788d61fda8cdc0f91dc9410e12890429f57136c8b08fab03f91dd626d8775017533b60c18e248e9f0d9401e80688d2b1a543268067000a07e232dc1470cb60d7c799874f0022000c676515d84f209cc063502588d240928aac0511e820472897c5ed04d218aa886c44118c944267a08ab4952b1c94268499188e2047a42cc859152a01944c850db80a20cca865c48b094d42160738fc0a0eb15a488642e784ba453a172c2e705ca031a812c485094d3dee69581451b053cf604690da9e5f02c405985809d67030406185809d13171c2e4810a9d0b01f403f80b5016e4222739c67d0c9139ae0da90d29cd30f641fc4e5f82fa05e407d91329cbb158c29b4bbb86822eea728c55f0a6d357e03e807f05a929560408d5e82bf057c52a4e31818a02cc1404e2b85ae0b226afc30f006533fe6af8cff028e33c2712c0ef0269380613d82469abf05140a68d5e9bff146c10e4df386360dfa6d8c19b02790c7e2e785cd063d))))) (q (q (q (ReplayFast.packedGroup 6 0x155c77d8ff589da32aa78fc3a11e3d3f2e0cf86290a623ea69c5848c9ee332747ed8c949dff134c2c18e518b3232aa6f8c35f06c2329424a8ca69bbf0e7c1ce83a31942328c6568d5b98421f0a6a3d0b51e1d344618a8f0e99db083c64e82b7192d337e64e82b7191d3226080813c8eeb062c0c48775191d320e64d821319d9320617c8c9c98df05046474c6b8322163a633c0d700d5319615b8c9c8d47094c10e86a30ab1318e12b82890502089c01283bb1aa5318612f855785663272143c2cf0c3602cc130822d083e0a1c28c85730b0e155c6564c5f80ee37c262ec18518a312546544c4f81ba09541088c4d86be398a625ccab0b2e0f4a624c07700ea311664c8c3f85a63242352c24d0d4930ae7958ca0984313ac6554c1f9e56328a60ecbe30c31306e7d686ed079930661d691d519591dd687c8c9080bb0eb426d81c100ee09543ba83450d961b447d68f7d1ee20a9402e8c150d990176069805d19263444076813a982b05fc09f4c1389b60c141d6834a982308dc6724c0f89d245ea606c08d02f930060639075215a0ed42d44bf786b60d7c7644bf39bbe052c6ad4bef9dfe2aba5f6c14b029e054466f4be9985e30ac1c78be891cf202c08888e682b711b40ad46d99a3a34da32ec65d1a8e0e34652465d871e0e24651464581ae3fd460d427582222222087c3c11f5213ec0188354802b174c13d82cd0029042e24490ac802b043c117807b021600542ea827504f6197436c93b318963b94608858717da30340a2803b0c2a318c06b864518ca128c9d8914f073e016c62f4bed828a00ec2c3839b079e318c06b93b10c8a319236ecc151909191624b8c6707421b7432386448dbb319c0c580ef00ee19c43908e250f060944129921918be31ac1e08fa28db305bc5f3465d821e042c00a86150baa09d413d929b183e4ecc0a68c1326f612ac252915f204119162ea874f0662317213ec2a11801043e13d8bed021e1d7413e80d7078a043c2a1810b03b2091401d85d30baa09ec1668bed010a195c7d6864b00d6083c6348c390b324e9c0e786d918d6134c62f83a318320d24218910c84fb174c13d82cd181a318a087c5d304f64e942d18c0f0ba6175413d8369059a4432085c5d30a86191436e810b078a043c9d283650b322fbc289410f8c8a09ec5f6810b0c8a1b74116900322e6043c00a827d04ea09ec2c38bf30cba0e3c2e98c3e8cbb035c2e985d522de022432e82cd22664ecc3788145079630441cd901c8217191436e822d0a864ea40854bf5819645ba085cbf70dba08b432285d30a86161c9d285130b4616642698e5117de2fd46278c8906b6094c0858c7897ef19145fb8bf50b462fe25fbc27b002a043c36e8c1d01962fdc8b74c1d8ba6175416691332766318c0a784a118c92fde322827b17ee2fb62e982cd17d92fde32286dd045a400c2e9827b17ee3074610838d187f0b3462e4c218ba60b346304c1d8ba649cc607c2cd18c52fde11685bf0a8614dc2cc859b190d2f9e024812286730e2460d851b0dd61b6c1ba410f84ea09ec08780d3019630747e58be6821f174c2a18c0f021e0ce49d285990a262fdc11b8c2b185e408c9bf4bf78baa2fbc1988c2a97df16fc116939d0a6e31c46268c7706be094c636939b09e6498c3298c3b18de3efc2dec1c11bfd0ce6087801504f6191419c8bf7184216f45f74bf7845a400c5f9c5d520f52f961528f708dbb09ec19c410f821e191613d82370673174c90e410f84f6303c087803d002a18542ea85430b0e19145fa8be906ca08b419c900300d21944378876d17ee1b741e18c1b17e60dfc221845b17ca05e40c092d91aee2f8a60dc38925e51b762df8bfb0a6e0e8c94483cb07122fca322c0150ba609ec2c38645274a0d941ad85130b3230bc6448c7909a608b46278e5104a6042e931810b190519162e9921d0b7b1d7419cc5d5029a44cc9d9410f8ba60b3460f410b860e0e3436e40158ba609ec166810b003609f400a80d30196307c5f6816f012500560108027002a401c08580fb1b9a30a401d86150b86175419c811f021e05e219cc02f00360e6c2ea8587217a2fb41e7808518c6197437883cd06ca4eb200ac0c3021603e460880fb1836061c6e68c2901da00bc00d8021004e18542ea85c1033e3e8c6338461023e306c03a86150baa05e41178c4b06720dfc0df8c5d18c20054223868102ad042e01080270b86170413e82750b7a042c9c285c30b8216f40858c3f04f6174c1668dcd18524ebc6078c6301ae03b4017801b005a175413a83370c8a31a22decc3f0ba609ec1668dcd18524ecc0808c13031e16f2609c5d5266e473c0ee88088b7b0084013827b0ba60b349d78c650c2a16f413e8275182530fe13d85d3059a4ecc9d78c650042009c30a85bd04fa09d40a2814d1822307c080818f182706e424b92dd02f608bc8444c0f84f6174c9d14c0d8b4631a236ccfa909e61692322c39b0ba609ac2cc8513181a1914323932b0d521d3c1af8c3b09e631b2322c5d30a26134c1cd85bd0ce21b0436c8c0f182619141dc83bf09e630fc8568c4518760e246748365164211dc597464589a616fc2de858702260a9409980a30316156c7fb8c1906be191260cc5d316ba07744dd4c1389a631dc6248e3509e63202607cf8d041e47dc6f382d318a130362698c191826303c3a784f30c8e) (ReplayFast.packedGroup 6 0xde464b80a90d02319465686cd1f5a03b46518fdd19520efc1da8ca1194a136c7fe4c6581da0f0c1de822b19511aa601080270012032406b80c7076e329227ec3a3075a32947878ca086f331941bc44f789ee13f42e843e7801204fa050c0a1049200b4102855701410de6016820484573f7465140a1813a0924076802f00360084013802d0012325c12a824d04a232b464d8c9901423e8c0638c931e760b4c64883790456107c8038c95220615fc6548f85020a0f9c6478387028e328c3548e731fb93e165f18c0f19550de664b825119320b4c0508255195a00241bc86df99521a0e3148fcb07ce12321bccc9704a2326412a8cad0a62328c28c82d31922029c076802f088e3f7434186df06f20c245e58ca08143325c12a8cad077a328c1e08ca106120f0c654802104a232641268c9b014e0284076802f0036009c79d82d31922111c7ee867f0d061b7c1bc8519083e32540de803b0c653e0e312852f0ba13ce66fc82ca9e4714b41c04c15856a305278fc009027939ee09e8c8e9aa700c41a84bb1830a3c7a476c51b19310a4e14988ed176133b61d183ad075232946508ca301021d525f2c25d20ea0b8c144477184224a323a2c25d1f81197e069815100d1140e19e854717c6325c281865f041e327464a915104723c5a32fc547067a140c2d18c9709a63274791915104ae4d6464c8745265a146c64f8e6519450d561aa81851926320412d800917c6163a1aac35f01ae0eb4129807701521c843348f330c8e1b4c1aa865f09b6325c8b58dd1192a0a9401d806b243a323c20e93972099197e03b8253075a0d5406b86671efa19a4369835f001218d47ca8c8f243a325c5f2813e86ab035c33486d306be002426986351f2a323c09e813f19da373464a41f184a637fa099c4d30266325c12c8dd10512143c1608c9c8267134c26d90671959018e9298342801300247c18ca52242328406183651fe900267c18ca500120e746519121185500266a98cab1f06329406b91211942018c64b80c3026632b42758f13193e0024128824d1932326c9c2933f0e9e1974836417f8de20f22004c0c3224232840998cad09d63c4c64f8f83194a035c0048063192e05fc366865f0c9608443a78c9b193a4e6c2cc8f3882673e0c65280d7224232840318c9702fe4e1412a86cd0c961d3c0348c9f006a40c2004c4d3224232847c18ca502fe030c09983550f860c346518c9f00f234740048ff90b0e4e8a099c063192e07d40f893851f0a1dc2004d39b1f0632940318c9702fe00f43a78e7b0c8e07cc338872100ea00246488133032a323a890d12126fd4e8e64e8c2319554e2e1ab907ca243448420e93a2a2433e0c652819119260e7c06d865a9f07018c64b817f195606440cb819f270a324c6488ca901a601d47c18ca12242327486490a51936327c1268211007a3e4a890c3af074e32b489d8ca29f07065c64880750322324c069819f1952066c6479121270a32ac0318c9702fe03041d5841d0f0633ac5348f33193609443268c990d523e0c64a513b862a30f27c1c22d1f053e167c2806e9feb437c64f4e7ba73605fc7c98d5380ea4e925d5c0d526211dc60c8819b032e324c5d58c8e80c7018c060913b193904d6279820680c74e2c647806301a6051c3b88cad1fea071c64a803b00ce191c338817f032e39ec89081348ee3051c3b8803b1aa632523b8d38500c6034c3b88fd5274b065c6484063a70a03040318c618aae082a031d37f195613b465684f319420eb463080632747067c6544c61995602bc0608205038e32541098c9b193a3184144850b0589318664e821305f2326a031cca1083a32b4269817f054a04dc33c86d31f2a0d2c031800d00223e641298c609feb03047fa8206868f0d1c64f539b994e44f40a8818f19254e169c2938b8322324a9c2c14726ff066c64752dd88de103a8f5cca109a60d4a89dc2b725b9307e1d683a9183e32827cac41d06911dc6152825f1932094c03b80c1040a071c64a820b0ee232ac1d684f31941354e65580d30182071c8f591651942134c2768cad075a38d48888c9e97573e546484631845a0a120e8c2a5040904c606b86628047073c64c8077038e3254647937f04ca1074654819f0376134c5f18e7b195a0eb401181d1194604c4652913701d2324c64d82130ee1074605981cf03a212fc01886311756363422d82d48c63115c89d8d5280473254647841d195206ec0148023018e0ed41dd8ca5194604c6184803b1ffa18e436581310c6139ee7fa81cf1932071c64a80310052008c8f68ca1083a105c6548ca71e5239ec24b849501d54dfe0e78c99038e325401880290046094c65693371e5232a420e8ca109f647b299bc253195a092c64d8ff51cf531866308c98a5e7097c64c52dd840a00b47eb521d84b245ac1058ced19294866072901ca2f70e7409cc30706e9002e004800b027145be1328c4f192d446e2c4911a835342f40d44cfb820633ea73dc0e9194a45bc06480e9194a03946498e7b192e02c490c8ca122f6081a90cc0e51926051c0c1807701d23294064835f0cb610749958ca90c8e194439086f104a632b48338587079945ee01880b306a945be1ce839f19461f0c6504e7b80ee051c128820f1cf61dc415283a1074632746548cad221b0be476f50bd828e31ba856c24b042d41ee20e8c6ea007)) (q (ReplayFast.packedGroup 6 0x1204282c07700f2326465183bd0a62058c1c344818152323c050818b193a07ec650841d01da3e747db8147227a0a9464982fb1f4908ae8739301069502ee0fd8ca10152323c0508075030e107c64b8683193608ac06a84d3017632a420e83ab0cd21b4c1a5801304223faa05dc0270d06326c01080d5090208ac05d8cad083e02a40a98e8903f63284017801b0c5215741d2839f1946329460c85050b2e4114353455d817632b431480270d06326c2ae80210012035424080c70152323c0c38075014203b4330867d02ae110c6c64683817632b40548c8f030e01d40fd8ca1014203b40108027001209743548481018e03940748c93194a051c1cf8c9d14d23e6465482a52219120605d8cad0152323c0c3807503f63284050839b077a0f0c1db8669194632a465286d3090108ae05d8cad0152323c0c3807503f632840508c9b01aa1b7c33486d304560ef41e183b7194632a46528481861210741af83428457054c017801b0042009c35381fb194202a4647800902a602ec6568c9b0aba1a0c654841d004e008406380d5030e028403a86df0cd21c7c330867d01da00bc115861b0902110c2238ca30a620e1a115ccdd0a6208aa341c0270042031c017801b23d23cec34182d48dbf157405d8cad02a607ec650802f00360084013800907360eac1d280c71952328c8f485310d4f3cec16a455d86f202ee20f8c970152323c0c381fb1942028426d83ad0d4e02ea2adc0d7092a329205dc1fb1942107c64b84db0152323c0768021004e002405d80c901ae031c65283b5076232a48078ca2817707ec65083ad083e325c26d80a9191e061c03a80a10cce19a47be86d316a2156c64d82110176004c002834b025e3e4a2adc0a9191e107c64b8c9d03f632841d68187014201d433486d30cce1c74330867d0dbe136c076802f00120be417b861b0ab615740ab85870a32110c1449187016632941c38ffd19452d460fd8ca1075a02a46478187014201d433486d30cce3df420f8c9709b603b47cc86918d223e5a36fc1fb19420eb420f8c9709b602a4647818700ea028407682a509ea199c3348f991f2e3df4369869183fe004c032834489eb07ec65080a9191e03b401080270012032406b80c7194a0ed41d88ca91e6a328a20fc02d04ca0a1e2ab820484e318a46c641fb8152323c01781fb031641a465441fb83f61a4464b8c9d04e213d426982a5014200bc00d8021004e00245f186a70dbe326c3aa82f9194a0bdc06b861b0be63cec143820f1956325427284eb0ba232b40848c9100ea199c38e855d0a32107a143c02f004e07ec05084f509a609c435382a50012327436f8c9b05f21d5465280d705ee317c64c82d3192201d47f58667037a1c7464a828706991b7e36f83c120ed1b7e05080d504e213d4269821118be326436f86a500ea30fa36fccad005e16247878ca48d4f096c1308c9b193203541088c5e8d2307ec152802d224d13f61698c9889eb00bc1a841fb805e0d4483b83bf195202a4647839b03160ecc65280d701da02841dc8ca300f23edc20a8ca71f32199c7be84d3028e32746498cab09e6182464b84411b3207f40fd849d07c632641088c95081e354464d43e787ce01aa233c2110ee20f9e00281f684e30e6c83b40a9815209c41bcc269195909c6054827104b6326a138c271192e327415b83e684e3084401784fd01aa09c40808c9100ea028405480c5005e00241a68ca109b63e5c152813e84e302a406280b1020232440828103014200bc0108027013606240c08ca919263ca47d18265195a326c64b821104e232846f88e6284e32f8c1a78caa815300bc23380a9069a3282054c271195a02a401380210012119c06380c906f2325c0808c910142136c1d684f5192606045a844f58192313489b4271820204140818be31e4609c49c885d0898b1a447cd821c84e3131423384f50b06161c004810102063c8c7e08ca30152009c01080c70192324405080ed057a0b5417b8f4b193609c4353867d1fba1b7a27acbe30202040c0828f231f82328c26984f518ca32827e0c53105a93c8e2628467020a040c0178be3172a134c27a8ca118ca0e046514c658152009c010800908ce031c0648379192e040464880a1074a2d440c08c93226e0d7c3174b5180ea3e5c15292f4898b009c010800908ce031c0648101192201d40828103014203b40178be30c4a18a42e88ca903123c8c65183a716a102a62338105020600bc5f18cab01520d3c65040a9804e00840048467018e03241bc8c970202324403a80a101da00bc2628cad09b608441d68c9b1f4603a46498ca50302327405486670c720ad417c86810e3a328c3f381570c36110c2ae8519070d13161bc8c9708ce32ac082810317c6303c6328c99098a160c2cc8f838422326a262c103020a303c017802d0c4a3e0c2624c658202040c943446788ce31925a8c0a90d023f72281c3bb1945119e1bc8c970202324408280d70d52329465683b3076a0ec46508ca908ce328c26d844701aa034c64d8c930942329c1b0850316a139ce64e90c9195531966328c15193931961cd80b306f2325c0808c9100ea028405486670d9a1a047be871d1f5a31946568e7307720ec46508ca509b61d1c00980bb0422326c7e085190ab2161c64082889f8303b401781571f0b110c1c24e738202324403a80a10736) (ReplayFast.packedGroup 6 0x35c0fd825720121aec1408289077e08b42c38ca9192a186410781bd00760ce465383870d9a3e4c34981f70b1e0a9485e8c92870f061424e8c9286730da484d8c6683f7035c6558c8106f232b40998c9709b6328426987c3194632640fd83a906ca0c1c831833886f3166452543479f763292099c4d3195604cc65285a30a2104ce2698cab22da32640048379195a09648e6834719420d5465481330b3e0e1c9d38e30870f0b5c6e8437984b2473405c8dd100b216648488be5274e15042bd434784b207f20e9c1d3040d052666f907a80c7093c366400d873e060c0a4835d082e018c006939880c705241ae806285cf3f9c65440638306105c0314287873e0d5c81d42679942325c12680d70736002c0048c4f195a0ef41e18ca3195201e4184835f04c2199c39086cd1efa191c7d6834320f60a941f34261831602a4647422b995a0f0c65481bb01ae0e6c0e78c990f26085e3ba81ff8316337a0fec135195507ee5228c9e826b354c09a41eb828e337a0d4ccab0b2e32740d48c23194d06a665581fb0352326c1db81eb03fe325c108824d192603540a881fd0d2e01ba0ffc0b109da31820fdc3b7189507ae1db800901ce07ac1088c9703df099c27691cc83d7128465380e701aa165c1db81ef03fe32643238fbf03f6325c13381ea83ff0edc0058009084a07f4037813d227907f61b38361193e32842758f1283f73e346f384d304d215fc28c904283df039c2cb83b7001201fc1319085203a016c0078c8f19421284653913d082e01bc80892cd1946366c29884d31cca0d1a0f5c00900b213b496791650afe326464a8519220107461868c3c835332ac05dc597076e4c3a054c00b1e3d027e12c828680e306148ad402981d21d12009cc93002601c47398c9a802700a4004801304ba4052014c00b005200640158081194632ac1d28ca109d647ba038c147013e0294005800900b2325c33b8211001e0a94037864d0d1606a2009cc931936004c64b855700e102861578c9c80e309a40a3809f014e37949a58c94802709a40a3809f014a029c00580090cee0a9487781a920ce1a2c2698694801700bc0fd8ca101763244005839b07560e940ff8ca8801702ec64880a9191e02840768021004e00240058ca9002601c40f58cad0a0a0f0c06381d1194a44dc8108c931936051c3cc41d183a207bc64941d183fa01c40f58cad0a0a002c65481d10026107c64b81fb194202a464780a10042009c173835f1936415c10b86d10da63df43288467025601ba10bc1fb19420d7c0f58cad001632a400983c30176324401792cd03ff120465141fd83d632b420f8c97001632a4010802703de324c1738f8283df01c40058ca903a2004c0fd8ca10152196c64741eb801632a403881d1002602ec64881fb194202a4647802103d6326c8108ca503de196c64941ef83de01c40058ca9004202ec64881eb193640846528013083e325c05081fb1942136c013914f05fa03941af83bb1c620a247e7820f1946161c3688c950e3a08b4476855883df01c40058ca9004202ec64881eb1936408465281fb1942107c64b81d1014231320f5c1fb1942107c64b84db001632a403881d1002602a464780a10042009c108822b0306324c8098c4f194901c6009841f192e07ec650807104d232b426d825b04c2326c64c821122de379c65286990da645846098ca31e22327a038c379017632440058ca908b6328c2218013083e325c0fd8ca109b6402c28d82611931004e0058ca903f632840548c8f082e329c2ad81fb194202a46478417194e002c65480130306125c6494013883e325c0fd8ca10026096c13082691936326465680770382136c10891fc8027004c28280711959004e0548c8f083e325c009812f03f6328405d8c9101421b34330864b1f3607ac0fe81ef05a6085c64c41fd883e325c05d8c910142317c27e41eb83e60d04037401383f632840548c8f082e329c0058ca90042009c0f58013195a14141e18495092e18a479481fd1dfe03aa0fec0a9191e02840768f990d9a1a4c7d6841f192e07ec3488ca0802707ac20f8c97001632a405d8c9103f63284050802109b601c43668f971f5a1a4c10881ff1936004c810834506be3292038c1fb1942107c64b84db0a8e002c65480bb192200bc0108027001201dc03c80711932328c1dd845b070e031c6c68533240907ae20f8c97001632a405d8c9103f632840178009018a07ac03b80791932328c131845b070e32b4246853309b6481403841eb83d6326c20f8c9701421b3434981fd195a098c64c82111eed07f60fd8ca10142136c10881fc83d7107c64b81fb1942028412e8257195a326426d807703d6366227ac3bb0903116c1bf41d18042009c00480c901ae031c1da8ca4801700b40058c9704ca07440058c9704ca02a4647818b03f6328420e80bb1922028407684811f6e01dc27e4481805a13d42698206801719f42408c9b03f632843348cad09b6096c0548c8f0316107405080ed09ea002c7db467d8902326c334825b08ea00241528c9d05f23ce417b46698902326c05d8c91001214143348c9305fa03940ae81b88a0b02ec648802f0a0919a62408c9b04ba1aa40548c8f031607ec650841d014203b40a38f9c8abb136c108822a890303540548c8f031607ec650841d01763244050802f042208ac26d8cad1956))) (q (q (ReplayFast.packedGroup 6 0x4ac0c38f77188906a6003805d019204d464d8697000e0174064806703d600040d441eb80ba02a46478183192644dc0c58ca901921d3c0378c9f06be430c65041a9826a326c00380a9191e017406480b30e421b347c98ceb0c8e1a4c002806f03f20d048f54135800e3124099c0a9191e01740728c93030603a465280c901661c847c98647007a04cc03740078152323c02e80c90166084464d80e901ca329464981470306312439086cd0c8e3eb43a78135193e001c0018f9903e61d1c06a413580ba0324059874f00d204ce64f835f01ab437c65040a1838e0174058820480bb04cc650813500ba0efc1308ca880bb04cc650805d0142325c10881350152323c0c38c9100fa016c0c58ca91e5232b40d48ca50b12093406a921f035232940998ca100ba028464b8211038a3fd209ac1a9194a04d40998ca100b601740508c97049a084406a800903d632640f78c9f007a0d94331807919460ee489541ef82663284186813319420d340d48ca5026a04cc650805d0142325c10880d507820ee46568ca30b1201e435241eb8352329409a8133194201740508c97049a084406a80770382317c8b386cd09a61a8432581c5193e0c343e191ed194637fc65641c5807a0d9463341a9835204cc65081eb038a328c656813319420ecc004805b2256326428d80a1192e070402e824d042213146f341eb89a64cca0e2c133185504d660f8cad0266328461091468267002c0048133014a04d2095c2a5001600240958c6e82d7002c004812d1cf504ce0508c97026632940b5805d042209340e280d50c5e0d84653800b00123174649813d191e062c24c8ca8838b002c0048135827a04d20b5c4db029104d60998ca5026a05260d48cac826b01740508c97191e04cc652824d0422035473183ad0aba0d8420e8c51194d04ce19e805d0142325c126821101aa0024627826706be0e7c656862f09a632ac0998c9900fe098c0638057191e04d43c087210d9a198c82b86470d260014037812f03ed04ce0508c9700ba0844126839f01aa0d7c3178cab09a6313c656833d04ce002c1348133026a323c851807d192206241734135801600245f181870316060c6488ca91926419c2c9861902d6114c0b241338142325c0e08077073e0d7c02e824d0422035400580090e421b3482b86470d2601bc0fb812f1cf50286132805900ba00240508ca51f42328c09a8ca103de04ca09ac0a1194a016400483b3018e00ac65584f3216104ce0508ca500b200240998ca9076a031c6f887b082670284652805d0016002409a83610352329c6568133049e0c241d2807901aa002c00486cd1f5a07143b281490695071612780d521c6191c005800909a6459464a93110942324c0f590bc826b0e9403c80a1194a017406a81a9195a093c10b86350cc6134c01d9165192904ce0ff818b18dd0286655805d0142328409984d309da32b41278589026a07140f7c2131ee1071606a81fb000e1d1c36886ab04dd04d62c4839f06be035484d41338142328402e826b0012459464a803b042607ec32786ab1906081c11591cc814313cc09a405d993632ac02e80a1192e096427981fc814302846528c9b00ba016c00481ef02660e8c1ce8cad1946097404080c68267327464d8cab026632b417c83788267326c0f7805d00b600240998ca30102096c0634133838a326412880a1194a035c09980770cce1a842de413383de071464c81c1193a326c02e805b026632ac00480a504b60be406383790512020465685871946146c35141ef838a32640e08251193a028465280d7193601741cd83bf07720f046548ca3195a07bc60a818b191d07be03b86670d4207c20e2c1c5193a083c64a8c9b05f20a020e2c0a1194a035c64d805d00b604cc0048c9d03de40240e2839b077e0ee41e08c951952328c65681bd00f247dc12a8f7d04ae3faa0f7cc9d0142329406b8c9b00ba016c0998cab0012326403b82511bce3df412d81ef018e0e6c1df86671952095e60a91df191d07be64c80810f6e328c27284eb0a7a32b428d87b8838b02846528c9b00ba016c004900904ae35441dc8587193e328c01e83650c89028664d8cab1f76017665580a11dce028465081331956002465280d706be0e7c02e8ca31ffa3eb437681c5193201fc8028c9719020d1c2c38599079632b468e8255083e35441078c94838b320410a805d19463284652835f014232ac0048355192e07140f790050a7a1f8c656435582663ff43658f9b195607041bc81f11959017602e8c8104b60a221a3c0090e9a402212bc2570c61017605080090102401464b8ca5194232ac2cc8cad04aa107c1078c9500ba09ec6908f4a80bb32ac2cc8cad194a167c5f1861904aa107c1078c95050232641aa8ca9073e0d7c06b813308a2327c1828e3500ba123c89e428184ae4832050cca1026632ac5f180c507360d1c30b838719020de47c38289195a32942c38281192e07149d383e709e2119c65183bb19520d5464c8c6301421742233c35f01ae306c7fe42818736095420f820f192a08b464c835503820a0220fc0d718990f9e12f8f6d04890e1e6408e30868f031460e8c810d750a063518ca90a36140a0fdc35f18cd04ce0998c97195632041bc8cad09b632841a38cab19020de46568133192e136c65084d30f86328c1d4807900b60954005800917c6) (ReplayFast.packedGroup 6 0x14761c4851c94ab00943534a4b9d6e4b847234a35890a471a095c12b104128ce1d1911a940b3cec3fe40678072034c0a6806683eb01dc12586cc826f07d409b49c38656439409a45018b92173428049bf895e46ea476c2810a1121e600c932290a30ef41bf47fb842209823fac07b047d0966103916d04b208fa3f1c825128d1efe017801f02451ef6344867301ed1ee6065917c8f6f4cc40dc84a48f63037c0dc4799a6be208a3c9c289047d1e0678291568eeb34040a28d608ecb475422f475982063f5a15cc5cd0b920ae428040cd83020332282c0e70a090d560c083548e9f0eac7ca400d81b600323a6c07726991d1607192a48d3300b434c46df871245ea317c46f0c5d1b461cf938a8d97032c98546c384f64bf235fc03726691aee20991f88d5b14fc94746a98a863802353c46b223105960b381648d4b14fc99c46a381c64372119c1c9046515ae238856a84ab09547d5469980361fea34ac5e31409033e26480ce8d270c3418b840e8d23037c3fa4683809e3d82066c0cd034919f608d811f00a21fda07bc18701ed19de026830f066919b60cb912a843308641b08bf68cd3489c74d466788de10fc251465b8232045c25e4645a28a180231ac4751a2918c62a190b8896f12bc25b86c287cf150c13d83e71c0118be21f840a8b7b10fc09e80f9020a35722d7c2d7027d163e23890ec8abb11c47a7455b80a2155e09983348a7b11c49b5453388663e9a28dc4af255d14161db8022869712146fc41f583ea2f642a98bdc83eb152c2a68bd6826f2f6c5f0854917bd0046065803700ce191c33886c900e6062c1d58783083a3e4c008813703ea0d2a281cb93086e22a227ec54b0eb246fa264c4c9085a2142264c4c9086210dc59844c990ee10a443c41d783ae25d2155c12f05551316132820a83af075c26286b30df61ac4394810d146207746ea8fb10b6a28cc2f7860b084a0fd49978a2a83af131435686b70d621ca42438a01051e1efc3de8a3103ba37548c884d1095a16bc51a832111c628a41958a2b023211cc41f8a2d25f204bc6b382ab0c1207b420492e50b9e08a40eb44c5890e2804147810d0546077451842e780a21014173448785ae284a240cdc9028e35ba233c43f0c21114e25685af233214da20fc5c724590f9e0f181e70a863f921e5cfb520dd0e1e5958b3b064e2dca1bcc16109190d560a692d8868f13b497b43378be612242bb862a84cf32bc6c5426184c2099c4e142e7a4360cda140d0b5069909be058927684cf26fc1308325136909866aa89be812f037c04b425da516095e7d991be849b152c959422d8756104c1a19375087508ae1d8837e842f03c433641ff874e1afa0fec179009205da0fcc04f009605ea0fbc04924e1059607d818d02c907be85a835082b7121c0ad41eb8be617b428941cf8a164b2a0dec541044e09120d4c7250d5e470c265416b8abe37820a4c54304f616b209ac32b099104ce017801f023504ae088894281b302041dd914c81ab36040a28d28815b3dec0a5814f19cd02a62a183d2814f14fc989853481434c945f9409f8852499a031c54126b209042a391aa80bb1504113853a804709a48a94013823e19d2005c0fb25bd002606c8062800f036c85340058af6160c1de853a8007001c1528009192e02a4647800300ba00147b68c95266e4bca002c0050006002c02e4007800a000c02e80070017326c075824f0291001e0048c97000602a4647805d000e326499b8c95038e027a003c009192e001c0548c8f000a324c0a3805d0192073c1698c911faa00d401d8c95045a0782004cc9d0152323c0028c93028e01740648009192a00ec001824d19360be41288c99000e0b0c1528fd5187d0026001824d19360be41288c9904aa32b41168e510505001e0018007192e093412a8251041e326c6568c991956325464e82f90b3208b414140078006029c0034005800601740728c9b049632641278cad049a400c64b400380ba000c0028ddf226d0016001800900ba03ac0028ca3001630aa002c0a9191e0ea41d380048013000c0058ca100ba02c400480e919da3294656839d1ab6328a005c0a9191e01741cf83ad0756329489b8005995a004c6544003800a325c00180078aae02a4647805d019202c4102820b1ede32541098c9b195603a407284f3194a324c65080230cb5000e0028c970152323c0018147193a324c15990388007000c0f586471f7e02a464781871922001464b8c490266326c1698c991ee206fc8564003800a325c62480a9191e01740648f93000600ec7cc8c95054a0282002c005192a06f402e80c9000e002c3238f8d03ee02b47df8135193642b464c81f90152323c62482d321a2061c64840ad800a32540de80070016191c7c681f700ba03240958c490e41002e0028c950076001c0548c8f00ba03240598067028e324c89b81c503f6035464f4005800e02a4647805d015a002c0d48147192644dc0f78647038a327c00286990d263df4369816b00ee01e464c8a55194505ae02e80a9191e051c6499137038a327c06486cd23be05ac65490c319420d7c82a81fa800b001c02e80a9191e06a40a38c93226e07bc32381c5193e014c0028c9d05f644f40fb82a51f4a32aa002c1c5193e017405680ab001606ec002803303f60c3465041ef8152323c0d4800700ba03247c68c490e42)) (q (ReplayFast.packedGroup 6 0x18fc8f08da508ea0f146f4444f8c822d7c54d8d790ec21c946c58b630e1a177c4968d99167e11cc6c48a3b1ece433c8c8810d06422da420785cf07be113c5aa4d999b12433c1958b2e9b1712bc6ea89bc889f37842a08227225215bc2b8908102a60db42278b4c958f150485c4a7f959e2b1c53f4d1588522d22563c5df1596284c7e1875f1e0a1af485087ff0a8e2b1c6f08ac8959f190456747d18fa234526c4c1dd1379350e164858e8c7b04bc23b863c992b152c64a458f836a46342c7853c98df31bc6a14d798bfa3f0c2ef8a9a994b329486a45938bda1754237843f265e3c94828905b0b263d5a6b9c2431e5a2f92007cdcb001d35b62a18d4894ab1f2c2428a548c830b743204d618e461cdc9594d5d9962102a6adc617048d1416282862a8c8319044834d59831e04fa664c0b3018606e2320c2dd0c8126ce4d989b5936a0e2c1c48cc4936b3a341c78cc89367332c751838d1d1d26b64da89ad136e1fcc4d94a0785921a3a320ca070c8210fc17692a2940f281c5094d5596ba21f42188b42940f19045628acd10be11cc2ea8619140e2b042a08ac30bba10c478183db15921d8425887531e15354e2188b20940f0f7c5034d518a0a37e2691c04d066923b62e585cf11d932760608c9c9a43065c878464185ba190268ec441191519063208abe982b04bc6c7400f801e3052282c00f0a091a0e0078682940b003c502465b801e196a336c00f0cd9163e007858e8797003c1e540d9801e036268bc00f23a512f600784bc839f003c0e74d0d801e3e82014c00f0051008e00780229803003c6004d05801e4e1a66cc00f19b1340e00790829a03003c8ae42e5801e0b92023c00f008d0c7e007831e9483003c5204643801e190a67ec00f1e7533ee0078cfc99ef003c8dc4cf1801e44aa676c00f1f4533ae007900699c7003c8704ce1801e442a2b5c00f0ad5337e0078f289983003c81040c7801e031a019c00f006532c60078efc995f158411387910c5532b6238857d0fc202fa320cac50c82241c42f8abd06562b046ec86f90e5248c45638337195a4c145094cad957a2b246358ac313ff12144ff4cab865621d2654c7b321fd19065608ac5019e2af4566864124cd0a2e24292fb0516118a653c32b1239329679585089947158431585c70b8a118416986ac9943445c3d24c9f856a4bd264ec00f01864c248e941358b6a04d23a9c29b0ea5326e936911e9933077467b4c978d723d6264ac63f23621632649c00f021643bc9044c9181c205e23c8d0930f221ab2640c53f09761a947048f1906fe00c408947f386e21fca635c32b06e240cc94b87f298bb00b49554c51a4da47c252dc51124651f6e76b8ec7088e36d23ecc5cf03a91f4662e83948f9b2cf47438b5c8a5b11a424285cb0b8a117c29687a48f9711a42b0853f22261e923e4c5ed08d610fc3d747b3801e3ed23d7c00f090a463c28287a48f5b107495f47a78ada37823d2c4850c551e4626092ec8837121425242018ada471a0e1c18d02ce06e208dc2b304bd016e17e8c6a80b308047a34057838617ea010c0e92009005e67d813c801f457c3e8801700421e94007811b14f201643d3846f0f2206d420d84aa801f003c3ed879100b6003c3e887a50582015c52d87af18a21f2202bcce3001e480c02b8c810f5d1e9e00787a70fb610ac3ec47a7802e1f443d2805b004204843c882c12406015c67f8a5b036a1e9c67887cb0f5901663c887d10f4a016c1608021002e182c2f78c9302421ecc02c87cd02223242649c7a50f22182c2e39237024901663c887d10f4a016c160920300b2015c010801707d610ac0908cff14b606d46fe87a70f5a33c23c8c05b001e1f443d282c10042005c21f86090f221f6493787c90242044409791c4991f460c91d405b80b61f443d28021002e10fc3078c8f0b8e06d408d8d5c80b7003c02d8790991f015c050915e989b0c141964a5b8fa2015c05682ff19fd1e966608a5b191e1f4401080170592048462681b50f49296e23785d5191e0164164920314b649449ca4c8f85ae1f42637c4750a790a9e0f982a698a304bc63747ef8a8214da3e5c0590f96083c1098d0c8f97016468182111a09016e829800f0fb6016c02b8021002e048462680ad0222125c62847b38f661fbc64787ca992301646718d16991f1f4402c80570042005c0978d7319c635640da811a990711a43f0478788d61e1a640c14f0296083c6704c6f80b2015c9948d7898cb083c6b64c63873e0d0a630c44306fd317e04d806898bb125c9094c5199ce349c20e8d2c989f101455a4c4d80ae19d48af4c4b8bde183a52dc0591b11136e7068df509b6385239ac4af0e6912de23784a2896b12d425b41b18362296a624c22905a931160289290987f1504891912886470c8c9278ee28a3b14742c54c2b87160222611c1dd1c25308630a84a2983f150486a4c1d99a637b486b8d9288af115c1dd8df286930eb41a44c1b873a0e2c1e48fcd010d30662378410982b3bf42074267995e099c658838f1b39304e1d1858907992fde255819309451416252850509452fce02e83bd21fd2f9602581e697c709ac6914bdfa1fe214402e4bdd864e1c425c9c3d10b512dce202811e96a3089c81447c180f608fc3e04b3180ea3fb2595c41501ed01c61ce80db00e240da534c35f1b89133625781dd0999) (q (ReplayFast.packedGroup 6 0x220a3efc7df11513bce2ae853d01d23bca6a9c4410a791f163e284391aa53e9e2508de29ce338441098e709f4b0edc1e184a29f3339cc02681bc9e0f0f147834ee9811a483a3c9cee90b2e086205bc07f00f602ac05b87929af30bd46bc4d61915e0dc44464ca589763292649cd61232118a62a186270c52324a657c2271f3232ba7d1c1f923e915ce2ba8573018d295e1ec8a569b8f371c0a38d6a97772eec5b748eb91d60fe27d0d12f0afd336e66d864097ef0c944444b8388de2fdc25b47cd97061f327cfc3bd0c553e662e286ac9f2f1a6c0fb84aa9f2b496c25344c18a6e14e4260837e9f0739cc02481bc83f700ec0fd4f7d864a0ca44994d558bf2227c6aa4bf79b1a2fda26fc4af09bd2e762378125136e40c245bc8b717863f145ce4f7ba7260bda133c65d028a099a7bbc0c504193dc61938dec994f247c6538922995721dc655887c97ef2fdc0dc84aa9edf10bc74e4f6da1f24c1c6a74f6182c211b41f2837d08c93d7e06292449e9f3d7c2654583816202cc2c14ba39746152c5d24f4b9f7209025c1cf4b17360c941948b829e970c9c1948b74917322fc45c92e3116914ae29582d497332e647ad8bbe9e8f378c0a38d869dff0c9c1948a3c8eab1d5478f4cdb8a1a3c2a02bc5df00ad335e66b8cda9de70ed41e947758eea05340a38cf29a6b07cc40e46d9a45234dc1ad8d3e8cbb197436c8d349da73b4c1b383691d9937b66f681471b253b4e76983651de53b1e2398330932b20dc77f899499af0da41af8cd6850b096c1424e37914e22bc23b88c09997390c0a58d6e8f6b1ed476341318262198c0658cca9c0f38f41af8e40800b001429b4dfb9bf6083c1088e069bf738dc1098dfa9c4f389c1af8e209e770cc410c4e5b866219a272cc35b1cb1141e1b085069caf395c1af8e5a9e73152c45b4f3589de0a02796d1ad23213ca61da84a49e4703a48604f1f9d5a0d9474a46698cd2489c9234f0b9d5a0d7c7504f03a0e2451c6fc4eff825e2792763cec71d2126364c6812f13990a2e234828a9dfb0ca487291c09dcf12c495d4ed7a4463aaa763c35b1d393ade194929f2199227e21c842d113d300e2fa87a4897b441425e8cd886730e8419c441b88d2106a2dac5b507f104d609a8f9e950f10a464d498980fe01ec12248759c2a1742432c54b1965203e1b883968a4b12c49b442a18542149441e42a1854210e4218852514591f16443842d10e914963e28525101d1f161508439120e149615085250542175423987a110ca113a150c2a1150e0a842ef85fb0ebe1adc14787c505510a861508a85131212c40ee8c029d13145c6c34b878d322e1a150c2a10bbe17ec3b087251d123adc032844e9d6f475c4344e898bbe17ec3b087251d122682743d131121537be7eb867485430a842ef85fb0ec21c9474389108543177c2fd87610e4a0a846f74e898bbe3a1e258901f13321e344cb4def943a148c8c842a18a86177c1508869217237ba150c5430bf61d8437a8725232235240ee82a113364e3c4ce4def9bde2bc2571cad106e22b8a137c26f19c539ee09f90f925f24c0a6f7cdef15c9366618b84089827032c73d444f8bf2113a3e0c07f0f81037606e8c1296bf032c99041a781b6069a25fc3ff1b31016625f80588d3300bc34c47598c822d7a201c2bb0eb105c60b88403023d0ce606b83389467093c51941ab81a606aa682c07b1a0939ee021909e8e2f062438b4217829e085a003c185000d39ce2a0938294a710b452941a7830a069a1fac3f511f9219621c886491db171c47648a3887210b44514e639dae0d6c7754e519d9239e42c48ed49c2b173c16892fa910b0ca44424865885a2192530c1b508e229847354e0984b642ea68bc1610ff915e619b91c70af2345a2c6c5f30b1938060718d8a8a03173c2e491e30a0137fe01284629be30f648c44de7a4560e5a3b2c4690ec9362e6c582408ecb17143b24de581be090a6efc46f0f41371607183ee9b6b047c00147658b9612143b287a49b4b47b4854862a9b3b012c027817c8bff17fc3b086f50d5e47fc1514d9981fe2ad26c5c3ef048535e617980c69a2b0ba417580c698df184c2d64c51861a2f2a32dc4730b96196c2054c23828e36025f1c0c72692443a5b1c24117ca090a5abc617093616924dbd3430815226e30b84aa8fbf10e45a645038a0610a4218889a8f5f067c063458d88d21eba2bbc5790aee031a170c2e1018d113e3208d790ebe1adc2278a01051e20fc7ac8a2c889f26dc494858d089e19046bc89b70ebe3c1449385d90ffd16362278b57089e1f7c3208d79136e16344924b579bc22c9e2a386bc8b1b1d9c31f87610e4a15347d88be30b1926de22787df0bb22c9c4db84730baa18642a08b3796ca12c44dcd01f137129fe0478334936f29fc5ab8b37136d2d86086933a936f2c9c23985d514fe113c3ef861914ce145c4db82c9184608e43474b57964e11cc2ea844f0c8214343ea8b610af60b2475b4b278c8235e43b087df164e2cec68a8b3b070e1132593c641089e35e43af8f050fbe2c9c53f4b37a0fe28ea593ca67231a42846378425164e28ec59c8c5116512c9e59b8c51164d28ee2a082271bc228445b147df889e29fc3208d7916b61d7c78285d9124628c43ef87ff16b11f7e3ef8541044e284451d8b571b1337845b1c56f148128ee3af8f050ece) (ReplayFast.packedGroup 6 0xf4034936101a6373a614d0411f452f8e6148789042608446b140c181822f8a5f6cbed19fd320668b848c98cb42d46d24c298f12105c6328d6497c702bc144423984720a0a4dac2811a8e26d25ddc42f14312ec60a78369029633ba597c283230e03a45974ba1818a3ffa5ccc59b1a052e0682f9272868f37441a385a896ef34d44064b2f818a02a254ac0e505112a1e24c849f0a0929ce2f8860e94d3331c1ad8cc48d271a4c1a84a539b5e0d7c6d649fb9a4e0d6c69249d9a166347a4e9d071228e18aa4e5cfb71c1527161db8df8857f171c15f49bd9c7a0eac72249b5877e129a4bbcfa11bf125a66f28d8a92cb17c46e949519e9a3d6a103c20718ba074a4a3c53f1a91250e27391e492830774413469382661a4a3c0c5530f0124ee2398119188a4cea15fc5cb0b9e0afa12bc54b04ae187a481c427120524de1988322924f0f1c71c490387ae179c8cf48ff97762f6a25ec291097923ee1a08e228feb0ca41938ad08b0b0304061858480ff01fc3fa48f782ba0b52472c34d1e1e0efc6f448e381b23e7a139c27318f508de04f8237084a17e46a148df806243ca46eca11148108de031809f03b2223c300876103520434735823d217217e404f8063111e06d423882c91cbe08dc34748d7a082397a3e8c31f05a91dfe7f1877f02ed14ae3e881611ec2460408c8cfd0a5522de0cc8c9c912b089c508488f83c6018a445c2271ef5200611384528f033ec43c08722813f027c445809f100212ec47290ff0f4e151c35e893a911723ec2ef843703b23c3425889369003027c21b81d9250224d204fc88f013e10dc0ec88010bbe222c44a85fc9117222c21b480183b223fc2ee88012282240a400cb7f11bd027e21b81d9013e23dc2ef8800813f027c2ef82dd128e0cac867409f91fa0cac268872b0df6027c47f488f8bb210dc0ec888f1f862256786876109621c94493488f886e07649408fc30ec21c94268832711c624940b5844e91172dfc0f1443780c62444031890900c6243421b890691131774543443780c623841938a531f6a245421b890a90eb0cac1fc48258c822cba400c90b150e24323b2c5d507be1d9443a475591122254192887c8dff22146554557881626dc2ab840884fb084413e45b380fa2f8a2c8c55f19010fce23484aa870b036c5d8405b84b6016a13ec39f14d109ce1ad8c72845f12c48e8406385ba1bfc1c2827304fa08bc0318591139627644fd93810e561bec1f98433137916461c2827d045e018c0ee859116ee3d9c088888e8b2306d42388591174212c48c88f671e1a1c8c08685b10e16484c0bb8deb172d164619581350c8a13443b084250e5a17f42ae86b50b660f1415191af021a020c735438584fa08bc03188dd03ba25a42588f0d0bba254213ec0630dfe258413e82738baa11c43d0827284fb018c37f8961036a0e142c882d704fa2abc11d85df1cd645fc0868161116d164653983858bf22002117c6ff16fe08bc031873926ee251c4128f66845f018c37f873912c1087e2368b8680c7087c03186ff045e09ce8c685f921720b5c28b844f10020b24139823b1de639ac20282db0eaa492a117c21f00c63f0c3b087250dfe1ce44a0822f11ae07748c881a9111604445b8422f8bf2018c400826b0dfe11c40da8739170e250410f8fc30ece18fc3b08135045e08ec16b8e6b14c20b24086921b156a06a41c281dd136a16444ea422f8e7209f41178e6b021a06a40ee89d3192a27524a0c21f0dfe018c39c81b508e23f0c3b3863f0ec21bd42fc8977170e20041358a7305ae09f4164823b0b1e39ac5308425021a486c55a8b99070a26d42c848019c561a3a13ec4710c3209142e182d502da0be413e8c288e7328bc2e185bf170110de7398f991f06006c00f878717be173492e912880c7087c7e187610e4a1bfc03185d5100210dc39c88d703ba464449b48d79f861d7c78285d9138e1ffc4e247399f861d9c31f87610e7217644a0894325ce235a4a1c72503ba475c493c4d1064e249a4a0c5d911b243ec4b24437926617544008fc30ece18fc4ae895b10ca248a031c21f1f861d9c31f87610e4a1bfc2fc84371282232c0ee9191035204ac0318fc892831bfc10f84371f861d9c31f87610e4a17e409a8943119a018c8eb894080c7108411382d71ce60b2400e8fc700c6143c9ca41358e4a04d221bd1cf1f861d8437a881b127a10dc1fd8f7d124516ee0ee8a94843f1bfc36186a90bf2087c715922f035e338c1e785bb0d793416169917e9703150479e8421037a2fcc6824b7f8baa2002539c471036a08bc169817892f30b24180451d8a9614724bbcb7f14ce2e02400c54110010fce19583f319351bfe16b86fe91eb28c44bf806510911bfe37f88f5130e17e41648fc1118523d64c38fc30ec225fc392897712f204d619581348dff23d423886ff0bf229cc0ee82c90d1e30a49288e1291eb23d437fc6ff1dfd3f062c7868f084a3f027dbc35b1c191bfe2fc8fb70dfe0b243478fc19fee11d485c8de90b423c8a7dbc80b00ca238a77fcfc30ec23bfc7db4fb98656134277fc7251dfe3ee4514843323693bfe51581dd1dfe13427dcc32b03ba13427dbcfc30ec21bd45288a43146249ac52e4fb58866490a7d9c62b218e46f27d5d19b1fce129260dc0d118353ca679484aa915332cc388854725091f7e3ef8431085a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38cc65e8dc900e600dc1d68e49136223c45d580690f7237d44dc8a75171e369c2cb8ab11c7a46a440282330caa145c7178347049638fc1d2866095630eb472480e91c66038c65e89b111e21ee46778b8e952f101418690da951f33bc7234a7586ce0d8471d8e4703a238f24dcc18513723914721836706c238ec8618e3c946f40b46d44a2d8f3a36a24fbc2d31b5126e60c283ae9363039c48ecdc9015e258a31dc481029a4c7468743ad923a390c1d683af892a39121d6c0e71b9206140718cbd075e03a4719824f075a38ec7f4864b015e26b48d48f2b0c7638fa4d6cdc912d31b2c4b1c481112b053444a491d8192038c65e80e71b920eb471d803706ce44b432f48f18c9219540718b5f19791e4e1698e2e8e6b476471f43ad81d238cc12780e3197a00dc03980e71b9203248528e3d075a1e4c72183610cbe191c39a87208f27429471e83ad01d238cc12780e3197a01cc0738dc901921e4c33086551009235e2408895a636343a402cf790f5f0b9c687479381ce372439ac18103061aa66d48ee11add197660486188b7f058461f45b58c123a022b1c5ef0881001658a896305ba29d40028543100a144c0a485a7076e290444a8b94800b2f3416e82d914ea158c2a08227000a16fc3b589628ac72f6416e8bdb05ae2ac42f28bd70ffe1ddc39285628b330f6c95c4585899e1bec2da4563a3ae27da1f3c1b508e21aa46ce83e6896f178c2a588f0868f3c449b790590662372c8ed87ea8673034c82542ff91ae078a0efcf3b0c81000e25184710952077c21b8dad06720bfc1a384b70006158c69c8d4b071e247225bc4a308e212dc08f456383be17e425b80ce868f12dc1984339896e0ce217fc4b7094611c448f847123b9077e2518471096e0ce40ef8207a3ba247a0efc1df040e12a425b84a30c2e0ce42388907123a0d1c2d682ff0c210ce61988338868f16641988dcd11be078c4b48d771fc21e5432e43399da633bc3c94207896e081c3e681df03b2128c23484710f324a7c4a28e6912ad081e251847112bd077e2518471040e257c25b82070f9a0cc42518471096e161c08f87991a1234ec69b8d3903ba077c19c42078946185c25482070b5a182c30885f12031081e39a83cb0b32308425484a319de1cd47a884b708d211c430b87af0b0a158c10389b11191081e1a385f1040d161632085470b0a33744d681b91eca4bdc4d8cbe31bf526b613089ac8f5f063c09f8f65120d1cd667784b71e7507fe183838d03fe4b2404345db876a1eba2aac5db0e6a45e203bc0772119141e2838e5686eb15541ba4929957208dc555492180520f0c25348f3823232c2400cb1b14e11f960f1843711e5157e0cf8cf0870f0e1c2af8b6a8fbb11dc1e5438792522b2c23882d7152e0e1c5368a36870f2d6c5b284b10c822db42f2828f146e2d6c32087e507961f74212843f16760e1c94c47dd88e2157429e83b52612400452081610361157e2af8b5b0c822db451b85410bb217f43af8f05100226e22afc64116da176459b8b5a888b076403143cb968611143208b4d168a0f2c5a389b103ba1e021e5cac113620f2c5a584ff85ae08da1e5c1dd09fe2d2429f87dd20a228b40e6c53f044e09ec3618b5116c6373446f804b039a3cfc1e58bf3240113fe3208b4d088a2d142c384ff067e14440f99225151d11165168bb10ba62b044908445168e12ec2a087392416237c5ef444595822d0c3208b4d0abe2d244d8892116420774222854705ae3cb49758a8f06da0dc41c485e5051e2d0429283d503a92ec62af84ff1691157e3208b4d088a151c2af86bd1695157e5608641169a142c9128a8f0bca2d0c516814904f6174c222855f168e150c2b385470fba431430c8a41042a464a222c4451bc228b23a8c5b71ba918762a0935904be3292222c9b1168e11145a18641096207745a6908b1696142c5a18b47096207743208b4d21162d2c30e9225158118762228b431ac62d2c2858ac10b4e28b2222cb49168e2ec4547828f1686190425881dd23ae2d3439187290a9617944908f050ea2187479683d5088a11d488e8b4097630b5c56044ff8c822d345a58587089e145c35e85470a9a152c5a28b47097617dc27f8f2b21aa15045164b839c4e0da470f40b59bca142c6f580b51992409c21f85c70c1e0f8c1ef83eb1706199c3208fe71d960b0c1528bbb1762333c0a28d9706be3682667d2111a812eee6678d951776335c1b08cd49b2b36dc1b08dbc977736e41b08d95177634fa6dccda11776352a667c36906be335c6dc8d971a822eee667904f1f1d02d623980b5087e104205acde50a1602d45dd8e39974233b25ddcdeb07c22eec19a4deb87c2173c2e385d51a8e0d341df866697770ff4029832108e602d41ef85c707aa2eec11f82d302f52eee6f58a871b4a284c7138e391776209a71cc065107937ae50e8a2702f6148c0a984d10e461c2c50c92c1143537962e3932e816b02d4055846f1d7e06e26e9c2ad058d373e16185f1059901be069806e9b5b037c1f74c979b22325a6d2c523143935960ee89a4897b421c25e4d63846e0a824bac1dd12e932ce2af85128e970c9c659874b09a1350e19584fc89c312bc2704a9f998e2a7c6744d35a68e08f478a4d17a0b2444267fc38f1e420a1a677c4eb228d331e1ce83890edd32ae33886c9083a0eac9cb8782993b) (ReplayFast.packedGroup 6 0x1be7e99060801b110c00080c9000e32f40068dc900de03746b782bb263e072c6d442bb806e1a0432c808483970b4400040dd82063b92037c00b1c8a00040c4818b1b5235bc15d90f8801b001c65e82331c82002c72283a100020d1c06480af034206140068d6f00de38ec06e847d0e3e1a3424081a481bb002c72280b3083a0eb2037c38f25a24182003c001015e001c006c10326a5001e1198e410016391406f8dc901c238cc1a380c9016635bc24087970d121a14346864b19561bc464e80071c7a037471d8f1309d63922005c001068e002c6e4807100de38ec006803d24d101c60c184031add01be000800b1b92430c71e807101c238cc0378d6f030608cc720839f019201340e5864b03ea09c61678e2e839700041198e4103f602ae0e581e680df00040818fe6801b2474005c0010b9a17240578c39001602cc05880af19c632f41a3875c8017005c24b8cca800f0d1c365806f197a03845c84001892238ec1c28e430aa232f406f8dc902a208cc72080e11c66001c1a380c9015e02ac61c83751c7a0e7c1388e49049e162406e800d27621ba46b78001007200ec390813f1a1e37d40c080f9057a36a4188868308b2002a138c2330aa232f41c280df000e0fcc1384491870a390c2a88cbd01be37240a882331c82001c1a38491193a160e32886f1198e20122a8c3470eba0e147218ccb029e343c057931a89d32a3c724438589d20dd471e800700e2125c6e44071997a08cc720839f068e03240d08071070a1a243768f731c760f24066838b1b52495c71f44e986ea001c1a380c901be0e142488e3b09d201a401c87ae89d308cc72083751c7a0e7c1a380c90c8e194437883cd0d92001c1ba80df070a124471d80e11c6608cc7208e3d1872161c2c48e491c8e419c2698c0f1ffa0ff43718e3e8923038471982331c8238f41cf8347019200f471a806909a6194437884910b0e16248338e48892308cc720839f068e03241e643858c7637221bac007016630e47238f3520e1001e72287b91c7a0e1465e83751b92001c4d88e3e800f001c1198e4107420d1c064849107921bac32a8088892303947198073046639041d080c9016602bc1c7847f1c7638bc187824b070214642488f9b0d4219848ef81891ade32246d44491861e440481a8df488ff0e3c3ca830f1c750dd60648037092201c60d08347015e1542003c2331c820e841a380c91c9213a471980e51b92001c71f830907160f2403886ed0dd6160c36d8374800f39242748e3301ca37241a382331c8202bc003847f0eda1bb42a8c64b12d111fe2748e3301ca37240c282331c820e841a380c90166153c2a88cff1c76160c38c847f0886479a2c1c347015e3eb4325874f0d9622546b740079b9201cc1198e41068e02bc0038647135913a603982331c820e841a380c9049e037437487211662062c35443858f7238f472283470466390407080df1c6637242748e3f00f2160c724824f0b120e122c1ce3f0612037c6e480e11c6608cc7208e45068e151c31c85831c7518e61d0803d198e0e2481e86ed0dd601c410986c70db6092c1978c930dbd160e71f807901be37240c280e11c6608cc72083470e3638bc1258639070a134c2c386410b051c6e0268e3f01c208cc720871b1fbe07ee57081fb1be91c6e18482331c820e841a380c9016602bc0588c390c8e194436486f11ffa0d0c1e684d3083a161c2c1857f1ade1894297801689d3037c6e4818501c238cc1198e4107420d1c0648c3911ae0f3406e85871c8e39242748e2f03ea1d1c7d6871a89d31e546cd84e920bd1d1e18286771c751c6e1a382331c82038471980dd1c920e8406491d5079a161c06f8dc9030a02cc0578c3906861d1c20e84d31ade366c2c18e2f0c361d3438d847f088637cc1bf85d1005e17d40a048d781be37241198e4107420d1c06486ed0dd23eb456080e11c6608cc72080b31872093c1258e491c5e14c41c0830320be1d1c31284d317291ee672288f111ae38fc18a87b9197a03844dc47b99c8a1ee447849b9937238ca3dcc8d71c7e028c1a380c913ee38cc0728dc90f72343c0a6906b0d9527de18a89b9849e092c72487951c5d1ee61198e4107420d1c06480b31372194437887b893730d1c0578acb0d95235e1198e4107420d1c05789b90dda1bac32586db0caa27dc71980e101ca32f46e4838b1ed6235c3654acba63612024fbc2331c82092c71789f7159638ea4fbcce9088e27da565c0b321bd2ac65c786be93730d1c1198e4101920f241c58389197a38ec0708e33049e2ac2478c2331c8239141a388f1197a038406f8e33159603744dc8e491c8e38fc0e88cc71c752b2e6e482331c820e841a380c90dd22b065658b3115821202565c6ed0dd2192c003800100d126e61a382331c820374724913b1c8d23c61198e411c8a0e841a380c9016601cc4788d6f03161c8437487b987920e3c3dc48f18466390472283a1019202cc05880ab11e2372490c8e3313722cc4560cee11b512ac672481d11c8d29d60a78d0e937300dc1a382331c82032432386e900d60f2406e8b8f071e39240e88e3a936300dc1198e41068e306a478c0730466390472283a1000e0d1c1198e4101921ba41e4838b100b3cac71f43ada1be38f21a3c34701660eb43dcd0df1c750eb611983651c810d1e7038233819230e407480e301ce)) (q (ReplayFast.packedGroup 6 0x1b3c799870701ee10f46d4843701f635da020c0371c86001c005817f1c7a072c72086a3197a014471f8097008101460bf8e3d006e390c1b080370396390400386a3197a05fc71e80511c86002c36586470c9a19c4345870703ea0fac09180f901f635bc6d4841701ed07d601b8e43000e002c986843b1ade104c07c919b1c8a1e740fa41cb82fe072a0facda9019a37220e5ce3d014700dc0518e4282ff0144818416f801600dc721836917e904e67208e4700930ecc1a74037809200dc54b8e3a806f04e465e800b02fe390425084951b9239140c2816f1c7e344c01b838d0d0e195467c417f8092010c1ce880482df3cac02441398002001c6cf40499c7a01247208e07073e010c71d8405008638ec06b80070016000486e90db197a0c3c3658e3f0ca20e2c0bf4049809238ec0038b72809312846e484951c8a06140698e3d00160d6c01e92548087001c00581a726c23fbc3b740078016001c65e816f02da37246d48181008638ec0248e4101b60694052c6890c964d82024c0431c76001c65e816f1b9205b46d4818108e2002c0008c39007a034c0d286890c9601a472391a920b6450a021c007197a05bc6e4816d1b5206040248043206238f40058c3901a60694344868b0c9602946fa932b17560d847198e431db642fa052cce5187230441188d351c6638bc4de874c8087001c65e816f1b9205b46d481810016390406d81a50d12192c0008c3900864cac6fa8ff10ed5010e0038cbd02de010a003c0071c76014405282e71c8502960059031010f38f41b0875c808746f48618e06800f032c0438e43000e35bc021800b1ee639042508dc903061e3a003c0871c86002c07c8fe71c8a3dcc72084a11b9206140d286890c96001c3654087839635bc04380919b52002c1b386cb0c9a1a2c066919b1b91021e0e58d6f000206540438e3d06b202441c7838d1c8238fc68682e91f110246021800b0121021e0b38dc900fa010c005800103ea021c32986590d821a2c0d280a5030a39141df91d90cda337c71f91a70271072e021800b0396105c20a8e3d1c8a07ec0b38dc90f2e1a1c32a8087071a1cd20fdcda9008607d4591808683eb0e3440241cb808607d43678659039641840438e3d1c820e3471f92631e320ecc0008c3919060f4a0fac00b1e661a2c07b87971b52059c6e441cb860a0d64021800b25a61aec1a18e411c8a029424c878f1b91024636580cb213901b6005806d0d962e449ca809119790026000800919be39220d3c001071e06866cf8cbc826310548348e44825b002c2c1936081470d741e580978826105c722931d1add0226733889c809f3f9c722404186c24dcc365400b80163724027800b1b9201042508e4080830224096804100163724000849d1c86367c53a4089825a01040058dc9012e04c404d80a3187201040448e3d0c32410411d8e3315c21a5c0fd4131825a01040058dc9012e30e402080d7011238f41cf90410c3208d411d8e3315c23dd4717412d8082002c6e4816f1a1e053c72180d702d236a40b980891c7a0e7c0008c39092e391430c8189025a38ec0268ff121ea02540fd8e33046a192c0fa8e2e825b01040058dc902d236a40b78d0f029e390c24b8e45031205146b7818f007202241e28e0701e201d471e812d001637240208173187205bc0b48c2900b62b82096c30501ae0e7c0358663207a44543288249071243643788ce31c7e0f341de854f1c910226020800b1b92022434d8d0e8113022471d800b1b9205146b7818f1dc236a479590791c7e0efc7228447153d0226020800b1b9230e434d8d0f028a35bc0c7808881573cc472340418082002c6e48c3900b501060058dc90082013e7218ccb029e466c6874041809e38ec1e2800b1b9230e40968d6f031e010470380899c8e0c3406e8351027e0afc7984041997a00dc71980891bea2b840208fd318cd02260278e3b011238fc1879034811332f40278e3b006e38cc068838b073a44d405580890cae161c2c48b911f5a39240e885111c7a134c7fe412d809e38ec0a287ae823b03e462740ab81a24eac0434089806e319c324865501a2021a027c3650016372461c805b197a02243638cbd009e02261c786570111013e719838f008601cc0058dc91f5a192c35f8ab115c2084c0558d0f009e04c408e8e3d233635bc0968a3319de3922096c12d07950476687800b1b920c141cf8345189a1b4419785e707d612bc08e919b100e059c6b787311b52061c51984de8263343c01780ed01f203ec6b78da9030e28cc7248c3d1c7a0c141cf83450da20cbc2f384b51e9e137a055c00b1b9205146b78dcd1dc900367728d6e80170684240819b0342258a003c0f9189e38ec01b91a91e563b8471f81ff1b5100060008007197900060058e45000237241198e4107420d1c064800d07921bbc34581a6801b08cc720838f1c7600341198e4101660e2c05540018002195c05780b10166338c65e800d046639048308c2b1c7602ae8f38e3e800302ac68780af016202cc6718cbd00020d1c32586cb028a03746b740ab801a002c722800102ca36a40c481cb015602bc05880b319c632f4039803701ca38cc1198e41001639141d0834701922b8435f81310c92093c12586551c9238bc615808708fe38fa0e5c0e5015e02c40598ce3197a0d1c1198e41009e01445708e3b0d7e) (ReplayFast.packedGroup 6 0x19ec325804b007a38f401f8cbd009a01c46b781830012066451b40719c8a012c01f8cbd009a01ec1e5803d1c7a010471f83a50612002c0038d0f0072034c03486470d920d142f3864b084a01e40008c39033a00240c080711b52040487c8cdf057a392418884d5006606ec31680f301ea1c0c1ee400980f6010471f83a500f2000439082490012031c71983c31c9201dc033d1591c5d012e71d80411c7e002c24a8049806e390201ec007092a430c1df834d062e4b7401e40419e56010465e80871b9200fc03380488083021c6e4800b0122390406d80410776026a020c0d100160244720804b1c764d84326868b073e02940438dc901b602040008041018e092403a8da908b613d42468383003e0c742b990ff012901d603a8181067102960438dc90122390406d800b013739140c281a50016012c0528e3a8123021c6e4804918720ec4033831501fa3c62043c04909423904068800b009638ec9b0864b01ae021c65e8049013635bc772804f031e006c6d480750196062404840cb873e020400086cd0492031c1de8e4900ee093c71791591c65026e024800d0016012c71d93610c8e19c43c18091892e3912006c0071a1e03b4077800c810f012c06680730092001c687800b009e35bc07784971c8a062c043804704923cac71e89bd083a032c7ce40878092013c6b784971c8a001c68780ef009638ec0058e4101a20d5c1cf8783083a19e4369907c809719dc65e804b007d013e0808ee48097012479580f68093012c72281151b52021c65e8e4306da013c72080ff009238f2025c3bb000e343c08a8da901e2021c65e8e43001600040918e3b0096025400f9047042e0dfc335809b08864192025c0071a1e048c71d8045077604546d480f100ea021c65e8e4300160004048801f00960dfc9448df5088614641b383551b92036412482211c5e06fc10e869f0c9618cc9b083051c8203fc71e4091824638ec22b83bb000e343c08a8da901e2021c65e8e430016000461c8093208e19ac33d80911b9205cc09883830d324bbc2218157030e35bc839813a8123001c6878e43022a36a4078800b208e19bc048413198721f52091c087197a000461c89d108a21f548834115822a390472181231c8a0eec22d91e71c76001c687800b026235bc07790470cd61b249698f191c7904c60918e4507760204000812d8202345484a4123822a39041b6804f81ae013a08ac12308aa001c1ca8001010e32f41d88e431a1e04540498da30d460fbc00f8e3b086e0e041f88a6d1289045661c8001010e32f408a8e4506da05a46e480d3009d048e61c8001010e32f408a8e450762390c0038d0f0016479c78c837f1c7638f418183f106b208b208ac45b09ea11e400f80950a823c52043ce4300163cac04340ff98723c6418a83b901fb4dc491a90ae809f390c71f80071a1e00e4005804f1c820da41d080692762191c32686c90e0e03fc07e8e3b0d7604b471e40ff8e2a1b241d08e3f00160ee41de8e3d1c92104c1a484d90a9a318c21e854f0bfa11ec1858b311ea503f600380fd23cd013e003804f1e2203f61ca8330809f390c0038d0f0072002c71d836700d2191c36486bb009d03ee2378330807f001c68780fb007d03467958e3c807f03f472080d1000e343c01f800b01fe38fc89a86570cde04541f5833081ff002c7958e070eb903f6720800b1ee638ea07dc0ef01e21aa204bc4a1012e372207bc06709423722066c0071a1e36a4065800b1c763dcc10b8e4101471284721406781a6019c326868b012f002c24a81a5030a3912033c0d3000e343c01c83b100160004033806923520f4c1878e47206a168c5704091800e343c33f902c809f344471e4049800e343c07883ab0016104c38b84431e2238ec35d8f81208d00f6198803c80870e2c199804d19790106005819d032635bc3cb8dc8807b38ec0968e40806f4d847f78cc6800f001c01b80411c7600f46b780f9008639040d3804902de025a024c46f233612aa021c04f1c7a0ecc021804f069a38f2021c04f1c7a010401b8007062e04943df403d809e38f40208e3b006e390c003800b1872024401780fd01fe03ec6d480a3007a010c720804900da191c338813101ed010e048804f1c7a010471d8c3900860e8c27c8e48814703fc07e802f009e38f40208e3b006e390c61c8363027102460208e3b006e390c1b380911b52028c6e480411c7600dc721800700160144326868b019a40ac65e40a3808238ec00380010146391424c8e41034e05bc0d040a3812236a401b8e430016105459586791e661c24326843b07d6001c00586cb012f2f9c65e4091808200dc003809102ca1fdc08f40918122391401b8e43082a010471d800700163724028864d0e0e10ec1f5811e8123010401b80071d96049408f4051807a197a027c0411c7600dc721800700160d6402883eb08de102407f804f1ade105c98687050d9219c465592cd01ee39145168e3e809f01442378041006e102407f83eb1c760c147218359001608b40274051806e390c0208e3b000e002c0008d9f197a01446098e3e80a300040038d9f197a028c720833d006e390c00580911ade105c02889bd0932372404b93571b51025e3de80cc812300dc72180411c760d64003800b0d96191c36486bb1c8a4ab40484051800e00dc72180411c760d64005841720fa))) (q (q (ReplayFast.packedGroup 6 0x174c2f685d0816311a40588073090a011c012902503ee463c178802916a20b74064cca3007d02c6234848505ba01cc651852d1bf21e942e392fb05a61fbc01f4073808e11a4242933d004a409405887a5076e01cc14540b1a04a121423485c708be04cc9394073804a121401b87a5032e16cc2bf4047884600948128469090a4cf401b87a5076e011c22f92fb02b616cc7d987c306fa14a43b590511a92143486d864100db31fc1ad8c74808f05842e08025204a1e941db8037090a11a4231803d1f6614a43b5403d8f960a2a012d18f090a11a401280470366059c97d84630b8e00dc471803c808f11a424280730b8e117c97d806d09460bbc023406d88d2121403985c708be1f0c01282ed00da0b7425082c7023e295466d4073804a1d9408f406d8f92047a012c2ed231e1214234806d004a174c6a887c906963c0c25086411e9224da012c06d004a064416e806d0f960a848c7848508d215a4134856b19da0b1c52a8dff041600043cc8ee1019500963e5848508d21e942e3802508bd01b6069848508d2064406680b1016603240d980e701be25340a0806d0f923c0c32083310a220c8a036c2dd090a11a422182c701b21e942e385c508be4bec3e182d300e643fc1508ebb00d901ce16e803e80db01b43cc80731a52346c68f8ce71a5a349c69883a301ad036616e857f16a200fa06bc24b03161eb2066c19105ba463c24280cd00460ef472a81b8819b064406982dd090a11a43d285c70b8a117c97d82d3019a031406880d70fde08fc46f838081af121416e8df9007d03363d285c725f60b748c780cd018d034e16e918f1c7103460b4826e819b058466440cb9a3e339c1088994815707744f640a78ae632a2052d0cd240e26fa051c1dd254102769538fd1078a1094254409b85623f5a04bcd611175024617682a081130a3c4814003893e124c00185a8810f28244b840799282212203bc8011c2501d60b0854b049a112c10a836d00e31f6416a406d8f3236d2034c17903fa0116071804480cf067c1bc404988ba3c02021c1f30001010623685be807f36940f18517059a384a01ecce1006f09a43d2400d9ace051c6e1400b9a0e084c68f400999b2478a003c285060100060048dc9006e39040038001007d001e01b8e41007a38ec0048dc906ce028a000c0371c820034021834d003e001c6878039001237240058001187201043658cbd1d9e01147fd905d00d901061e580411c7e0e9c024803d1c760c1c00586470d820dcc23b80518c82220a024c0371c820034021834d003e00f471d80411c7e000461c838d009632f201bc0411c7e00f401b8e3a808700f471d800d008238fc00583b3009100f6006830d007a0d345e58a450012372461c804301ba356415f80aa808700341df8e45214a390406b8e490736134c0038d0f0072010471f8079001635bc0c58051008638cc1278f9315c20b4c02990aa80a3062c06b8e49008238fc03c80071a1e002c71791a700ee094c32591df0cc235a438e86db25fe156423b83c706ed010e00683bf0012372406282fd152a472493d8f5e807b019c01e8e41008238fc0068e4703a2002c0348051077e0c341c58043197a1a9c02680a7011101a601e8e4100160f2c03383c71149019e005888680a3437c006403da14a0036006803d001237240c780010b5e06e2006c0091b9200f40208e3f000e343c005803900a200340278da9092e12847228e411c0e062422380d725ad014672180091b9200f40c78007187204fc15f8a7325b6033a01ecd6f1c7a010471f80071a1e002c01c805100ce00f496640679c7a00246e48e0706c2028a028cd6f1c7a00246e4841d082e391424b8e42807f1264722403d8d9e1b4c799865118be3892004c009007a390406d80411c7e0e9c0c280790016412c0288e3b00ce01a46288e49049e00fc7194069807a381c325803d1c82036c0038d0f001635a2033c03d0012390406d818500161b5201fc03d007e32f40288e3b009a094c0334051807a39040208e3f006f002c01b404b876601143b58092808b02a4817403d80a200f461c80452352391c1d9835309d613bc724828104a609c2022c03d009602740038d0f1c76011400580690c9a1a2c04b404b9c76001c687800b1c860fc41b38c1910ed00f60048185000e343c005803d1ade012c0a186730d1201c404e81a280e3002401e8d6f0096001c68780ef008238fc1d3818500f2002c0698f9c80971074038403d807a36a40258051808238fc00483a7030a01e400583388097065403e80010492031c1db8e4904a61e4a01ec0d3000e343c0208e3f001206140058447256e19ec7c54009808238fc00483a51c7a0ea427440098012390c72280411c7e001c6878001033e00f41da8cf11c5e012c71d804507e20c1c1b380d300a2192432586c5065a0e3465e807b19be392403b8181030636a40968d6e809700f40048e4300960d84038d0a51c79012e06980071a1e00e4722803d0012390c32f86490caa012c0428cbc8097191c7df819f00020ed46788e2f008201ec66f85db234e092410d403d8012390c72280411c7e001c687800b0002390401f8cbd00f6337c7248039006e0da432f93b11c76191c2c4804d1f7e38cc8ac90991c5e37d40df81f08013391401e8009075e381a004ce45092a002c0038d0f1c8a00e406980690c8e) (ReplayFast.packedGroup 6 0x372c7eb80ad1039051e6258f65098a163c0aa81470c1e04342e3800103e618bc4664155828e312c7b28111007a048a0a3c10d0c1e171c3178f65028e163c47e41479eca044419888551eca051c2c788f8828f051c2c78900828f109c1948e908287373c99741418a963a5a09dd04100c504566aa81470282050c09d81150862177445e87730bf9045608a8af4828f05040a3843105ba2bd20a3c2dd10d905060a082ed1ac505060a081550bb21f7a0a0c141064e1f120a1c4c9028610943fb8321028200943ef85d902aa227a0a1c8a30283014421883ca82772ea421888ac8273064486541319bfa1dd4091412d82ce047a094c6f5089a3d0c4a4407182c201c2068c0d102d2332206ec327124d032e06590a08147250402888450146134419388408147014439586fb014621049358843107a037440540a385ba20f204ec09d014614fc42684b11282132c39586fb02522114420805124d6210c21f8b9d1ea20c5c1a84129813a028c29f884d09620144091894109961cac37d81e3108221149358843087e3d44425812911f5028e04e80a320a104a61a081290c123832094c5e706822e0c71085a306ce1e2426681ed0e461cbc27040a388e2202a001c49d000502762e98ddf0ba615f40918051013a0cc444285430ba6077405181291c3a3a5446f8dcf20a2182c5ab90bf17960c8a094c1dd06620144442850b0b4604a43048e0b0cd2237c1a8412980a20cc4442811f1d0e34dc1b48d38814701440ee809d0662221408f85430146142c0948d251a12182446f8d3906d20d8469b90b11a6504a604e8e86814716b470e8e951cfa34f46e28dcf0586182c15282110942307415b8e52813b0144094812303ba174c2a190af04f622143d08815103e204c40c91912066028c3958475084a1b9c37d8003013904a62e99177039a1f52028c0511102036427f885e80a3217c02882d710a50146028883f0bca217c14785d3025221fc2a088110e7242e490580d903b2237c43b86ff10f62f7c26883d9095a3dfa094c85f02520e1c091864101b2220c8eb854b0e463c1416b88530bca187a094c83f0a8604a42e9876b102104a6440864101b2220c258908b0227077409140f582222332042d1cf064e0ca4497406195c2048a02fc8cb01da10fc237812300be3d442ab88d311aa1a4c46783d507c20c9c2f38341095e10bc9b48ebd0676345c6a0829f1c41017e09688d10f46232c076843f08de048c07783c70aae234c46785c707c20f8c217932f0a22017c82c833b066a013403086671a963f9c0a28da080c3172c2e3843f08de429498485bd17da02d48138f65018a3e94089405f885e0c9c21f846f08223b247cb80f50eb608ac030805f19a2363c70d8ec5010a04a40ed836f1fe504b621f87eb0fee372c33e4123901211c4413882b106203b40919305271220bc41980ef09624ba416e8838824720ac41884ff106d045616b8d628207078c70641018df61d5a07fc5c111d903460c680d081fb168459740f78bba4d1204dc103013503d607c8faa81e7122c31440f1895e0cac9b440ef934e03c4079843f01de2752079c8d9106a1eec07789d501e61e6c06e40f38a7a3d9498381b517da03cc1ef853d0aba0ed40cf82dd091903ce53c8119022e163c302853d0aba0ed42e98471036a1024288806905a233ea077c9e311b211c407789f907ae0b5c4c989c713e60a3c2f5832b0962467c215883481df03bc078c9fd09fe27ca077ca6d130503b64168641079603b44c5828f01de325c4d740ef81be232406e899681db0b5c4cb40df932e036427f89ba81b328c406f8b5d124603642a18a7881bf036456287591f86248c06f85c301da11d46f482d905b6190a076c75f1e0a3da43ac40df8afa036206dc2270b86397444540d981b6036454940db8eb2036c07680df124618d406d40ed8fba2d3a06fcb35051e21f464b83ca81b7248c152844f16ba2b1432080db01bb10fc29e855d076a11c40da85d30c3201a40b081592001036e59a8471158a06d43ac8f5d0eee1abc38680db021a48ec0ec8a310e722d645928df1170e2d3a06dd21302ee44fc5a740d985ae2b1206bc4b32315034e31f86e50e5246ec19384ad115103363be9340819712bc2a687770ef21dec39287330c7e48c426e83570b1503266a683651a7902c6174918681232e84987407383ba13448ca82a280af34a43048d4a808f04446479220807b07cc2628000804b1214012820105ba024401e804705ba2462023c025146a16343e482dd006e18242758641066200f408f8e8713f500f60128337090a08044ff403780ae48ca012d18f090a00948128073016200dc2f6912f008e16542cd83d11802065c01e4047808e015e16e82ed0585011e52d803785da00dc97b80b0806f02c40129025006e165c28a4037804a106c24280370882065c6a7403785ba0b1c0588547004a40940398047083610948c78029006e031c22083d11eda19d45c88829106e20b441a8057105d00de0588047004a409420d848508d200dc2ba85c708be399496e84408163121460182dd0f4a171c97d82d30b8a37e405882c708d2117c3e184c51496001415087ef019102c623484850f4a171c22f8df9004a409403980470836143422087cb1d7501ce242846907620edc6504047808e01cc1ef811e80e701cc2968e150162)) (q (ReplayFast.packedGroup 6 0x2b9455f80d315ce2a042f485fd0ec21c943fa923081a7285c0798aeb15ca2afc0ca8aed1502177c56885fd0ece0a842a080d2832b285c0ca8aef1336009457287a715d203cc5758abf23ae1cac3738ad10fea2b8c388419595ca17bc2e9823315d2285c2a09305047a15c4857854101e6186c44582270b9e0a640ca80c124bd08f6572823315d2378450b423381e62bac55f84b10a964ba456841f18b9e1ff2079c99b11de2bb457280f326b62b9a079c23315da2b943e9899b03ba285c0798aef1f861d840b5872523222ba2079d1c901e60bcc0f842339ea210942e98ae5195a242a118cabf13360194431422d9cb2394a115c471120d045617686011f86140c7e185fd0bba29943008b7f0229089633a809684431224678421d865607740aa85b70b72133c9038874824f0824093421b8c1219a210bc2f50585081e16192c48403010c89c40298052340a0ffc5b51d0507ee21f804283ef010c95141f58c8206aa0f8c7a7054106ae5aa81ab17922f0c27f8b0483572c145e189ef116206ac02181dd112e10fc5cb41ab916210bc5d641a3862a0c7428440cd9666019444940bd829e048a04bc823007b223445a81f1012e009446080cd116a00f445d88a70bc6095c42780bd117d025e01e8871036a11c444688af012e06ac0bc8083072e1b8438588a703463be20d5c03d116a22ec0a981ab247e1c3a0d5c03d115e223445d8f0907b6229a066c0cd021a22d443881b508e2223401e88bb11320cac0d5808302f2054c0fa88af1cd23d548e541f590e206d423881ab010605840bc41ab819a486c86d88b5111a2264195810d10e206d40fa803d03ee1a6494d8121196a32ec01a81dd035507de446803d115e025c6f38e68819b22d4427887108e206d40bb81531cd6020c446803d1176484c457809703ee226431882dd019a22fa0fbc32b0a42472a0fac82303ea1c8c385888d03ee04340f18871007a22ec23881b51cd605dc909823d02a622bc85c91cb113107de0ec887103ea1cb435a82d7247621720fac8b5007a22ec0ec8d75111a07c61938880807b00f446082dd10e100f601e8541109d00f630d803d10e21e7c4278823044e1ce450881d91b1222e201ec84f024621c40b582d7000a2174164803c819b229c45d88c1111a22bc04b8e370199076e147863c83a344a414c82f1014d07369b891bc8397009487e41bf8a82089c46e41b981ea048a0d3c4ed176d06962e583df07c22f7a0d1c2dd1c6d06866038bff0b12302a0cec2df05c106566b98240831b2e0c1078506831724640c4c09f122106160188541098608940c24187806633f49a840998132079a0c2c53710a214ea0c1c20f1c310606159830082ff010c1644173838e2f920a3c41d1b1d017e76589b7247a102a021c04300be11bc0a382fb0949051e0c0805f08de12ac794817307a6051c2ab83df05ba36320b9c19f028e017c23785930aae0f7c800405f828e010c64f805f02e63d94198818302fe081c0b48085085e30520bfcf6502e6017c0c1818502fe03620c2c06500bd060e198811f00a2060c40a84271a7222145fb4183a39e077475b881483030bec021409ba52a026c2e8412784be3744120405f824e017c7b28173024e23340918dd90de61adc462828f1eb1049e0da84711e52049c7d78a40824f11c4794855d0a7a038c093817882e705cc4ee81731382048c0c189cd022206044f084b1138610d4076418182e6060c4e681230222174c076833112f606044c887d4830705cc0768183217227740b9818513c215044bd418582e6061407789c1064e0f1c27e82dd13cd06160c1847302e64e244bd418382e6233a0c0c435065234e20bfc1dd194e1344039872b0b720a3c37d83f9151905ce0a3816f8796019440b4169901a044447e41658726078a0aac1dd06560a8c35886b30e5216120a3c471036a14f42ae8f2920a201a4093c2dd00cd021e2038a451da501e61238d05047d010e04381470c1e171c0218d2b024a163c08f404380f20594077808702aa051c30785c718963d942c78125023e049c0218aa510b610ac550412784123744005407980f2049c0ee8087028e183c2e3858f024a000c08f81e31a0d055e6e69132824f021c30785c7189603b40918127086a10bc09289cc824f1ed4999914a80f303640438155028e183c2e38c4b0b1e0494001811f00f24ccc8a44087824e021c06c8c4b148a0554001807994ba078c1a08f6f00f23832093c08702ca3d94555816502aa312c7b2803d01dd021e0b28f65024e021c5068165024e3d9404387cf1e4a2aec0aa860f0b8a312c07781dd02ae1e0455940878006312c3088a451eca049c2e981e3010e13140b48ae1060203b45c1859d1e2d05a67b28611024e312c52281e3010e168c5c18a00824f051c190828f02aa12bc0b2860f0bae3c949b492310e461cb478286b70d6a48ec0ec81dd0552049c0b4928326ee3b1c9c441698b1e25b2093c12702aa183c2eb85c518963c9430f86210aa610640b487c112f6055c4f0416985fa0286050812282cb1844625906282b70d441a980311eed055e53681cd17e6412487f41558c1e171c0aa846f0b1e155a001c5d30f42150c917827b000505562c78147189624fc4a58925084e24d41928d2b22aa3a420a3c155028e312c2c78cc282ab051c307810d0b8e312c7b292db081a) (q (ReplayFast.packedGroup 6 0x1b40e481e700a6014407b80ef00de17540e2826118e107162698589038a31d461d8c7704fa13ac63641c589a6071432386490d921954143906117f22fec2758bf080df005462b8beb18a601bc0e241c7a6fa316a01dc5d301ee00ec051c517188d00ee02885d301ee071c07781ed0076134c03693651f1a191c3b882510a2e321c05181c5204631d20f6c4d301ee01b46128c2f04fa16246168c3109d630ca0e3c1c70426084461241c7802a309c1078c3680a303dc03680150ba6143c62d8c87188e0844077858900a2323207bc06d002a174c30981ed048e143c8b68c5b190e03dc6188241042620044c1898112fe16242aa40f7802a184c0e380f684a301b42e9851726f1091e2e9824700da145c1284247848e01b427984fb190e32342c480ef042631a47ed8c3084a34de40234247802a316c279801500da315c62a822b86be011a051cc31002a174c3098247014600fa036c06d03af00542e985d50a2e316c6188213273a098463a4143802a0d9c62940d997462e7a036c0d900d903de5b181e280db011c9be806d01db0ecc06dc8df0699036602985d52035005600a80d9028500560a180ed1e56174c2ea85170a26005435281e301b60cc407b8be91002018c6d240f7808e174c2ea8a3d1492290c52380f7147d03b602385d503ae03b41988c7c81db075c02385d30baa0d7c07641d781b2011c2e985d518fe0d8468e416b86ce31d20a1c5d30baa033c68e40db8ba6144c2ea80db185e050c2799023188231c410782608287011c2e985d518f203b61b084411909036e02385d30baa0d7c1b2836901b6110463d40db8ba617549cf40d98ba61e12051c88f100101c68dd804680a3321c0239379207e0d9463a404781b6028c0218051087e109403882d701da036447c891f194e011a038c0db00e229e206cc1dd01b1028e115807120a2036a001c27b0086174c001407181b2028c0388a1281bf050c233407181462b3c2a080a31592036c30b9389070e152c06f80a301da07746498f2d042a241c1b6837100e22b0a06fcabd0147036c02180df0146150459480d901da10fc59c816b00a1028e07680d901b6010c51480db087e028c515816b8222087206fc2d701b6185c06f8387271203640f1897502d6142c02881d71a16051497a8d6a83af075c06d416b81b6010c16b80df070e03b430b938903c603644ba816b0c120be42628dfc82d7384c262859f15c1037e06f80ed05ae036c02184250c82036454d81dd23ae1cb435a892d24760434412816b03ea4a8421f8b3e82d706d490940df81b2152c16b80ed01be07746498f2d042a0db45458371152201c447c40df81da17940ee92b481b705ac06f80db0a7e1504243844e81b705ac13780db022a1d7c78287610e4a0944142861b04a6037c742822701b2036c0e8c28b037a114c8d240db81be0944142861b02d6113c06d81d08517023404782911a2a44a45f9815d0f6509460b5825114250a16567826f84a205aa129c16b120e094627f80d881bf037c0b580d91ac604543b087250c822da4128919081bf03640b582530962176480f80de84a705ac06c8d6305ae2b220b5c16b159906fe3bc87fe82d724ac16b8a9905ba2dbc2f2816b070e1fa451c80ed01b20a9c0ee92b5000a28ec5b3416b82d60b5c566416b81b203b40ee8a99051e28e42a1864116de17940df8b531a922cf41ec8c99000a05ac5b38b2d09620f646b841bf94722b342a181bf24c224aa0dfc3cb0fd211d4012848316de03642f186210eee1c9407691d716ce06fc495425183ba037a0e8c0d90ed6027a0e0c0430ba609ec2a18003800618249c6415b852e3122078c2c51cc2333400082510382405a053c07b011a023c0e8815d02b2029a052c2ed014a03c40ad847104e21f5416e87a70bf2094a12fc4712339094e28693a082b709bc0ad82dd1432222450a415b85ba2872078c0a501120bb40858471004a09c42b0853f0c56130424582d319e206cc6488b9281a726cc0098812814b0bb404f82dd1221022604482dd01a600942fa85f30bae186c0528433085207d407983d902b628745418ad3051e03c20adc25304bd029612f825301120b7406985f50be6175c05282dd143a326c3228a3f1406131c96a40a58bfe28749b68a1e811317b401285f304be056c29f85c50ac214d43e185f50d5a3bec14284b9000a034c32087cd06620d047258f451d86135c379927f0112029454e415b850a17b42f9800501a617d43208f1d06821f341988f451d821be48a3815b0e523b64729923109ae0222142c5ed004a12e42f980050bea2a9c5d98c9913c9097e2fa82710c8217b42f9800504be009425c80d30bae1f34044828526d20a3c14f8eb7154d0226556808917650a160128271065223ac95486f324fe2162138c2dd054109be16e8a1681a700942f685f50be6034c00284b915462e6c64c89d681a717d416e80d284a71714129425f895e12cc5e742538c4a43fa10dc21b064501de0f18076849f047c077812301ea2762126cef11dee111c6e04249876e409a121c27905c906460c88a4e847b313c6f742338b5a3804121419599de16a2079caf313be2ebc07981dd032a2de2079cbb501e6010c212843f11422e341e581111dfa2eba0cac0f3008610942e98a5f0faa15044a5847324162e349508ba681e7001427f8bae81a7) (ReplayFast.packedGroup 6 0x48cc6778ed714a6111c751835f1d3103ae08f80470bda182408d82c31bfa0ab409180f504e64c6200bc43f016602bc0878d5b047e0094075849507a20b4c77480170c12073a00bc11f1bf201442f69233030a25dc2718139002e004a0c2cdf9047e17b495881850a5e096400b8ae10cea048a0e5c5310395073e08f823f2466046c64f81308273207c40d881518d6204a087c10f01e503fe02383370f3617b410c84eb09ca13cc07f82cf0341043e09c846f0c2e01fc24d82b9039e043a15cc0470bda274c127c3310435043e09c849b093a11c4237833706620bc408741f7808e007c0e0d069043504e60fb8047087e01fc2f681390382042c2a18331039e274c10d84950942038c7ca8d7914b104e603f81f705c210fc172813905d2129c2448331021f011c10d907905de011c10d8f030bda09cc087824f05720a12127c60909e62b8412742df8bda0ae452c410f823e17b416f84eb021e04c2174c2dd0f610b9624a80e3138a0f4a170c43f0bda0334046829306620b8424a84a107a644bc19b8fb285c317b409c82df066e0bbc06342df808e14444e9832283ef01fc6a8848b09120bbc671935d018d03ce17681f6813706ec19d407580ea28642a180ab121901d64868af101362bd42588af715a6267407991d70e921c8c39b82df15f6152c03a851d0fe6014216fc09b15ea2bc457b91d70e561b9c5698025008e01441b88bdc81372864982809b15f103ce39282df0cca03ca04dc5f9013e2bc404d8231112204543b0926d15a5026e57882e105422bd408a87610e4a026c8c842e1921a11cc14b8a1885bf0b7c57c81dd0e4a464457a8a19260a243216fc1dd0e4a464457a8a190f4e37845938afa858f0094028409b83ba267200ac0150135002600a80088097005402542bf802a0bfa15ec01509790aee00a8d46856f00544da42b1802a3192155c015057d0a7e00a8b8083a700540e94297802a1f52149c015145d07be00a81ee850f00547984285802a1402140c0152415016e00a805a802f005400b427d802a32b2139c015050109be00a87e084db005427b4253802a0a4a128c015262d092e00a9278848f00549a74241802a29ba11bc0150f4107d600a926483db005485f41e7802a478a0ebc0152169074600a908e8393005482041c7802a416a0ddc015062106ae00a8f16834300542e841958bd60aaa0c5d31b027a0f8c2074189a4fa29420b5c0471e3e3c3c925413b802a186206ec7a90a5648e204fc03900db011c036809f027628541938eb90bf61d8439280dc827710e441e409f802a00e404f806d145e0a8206ec52309a100e60368a1d002a03740368a85007211cc2fc857d15e239ec1658869025e3a22094c5610c55037603680470bf202941508ae503162874219804101ba01443b086f50a662b5a080c04100a103767b18bee80db223c00a806d08e217e406e8fc30ec21abc3d08129021a04ec5338101125104ee00a810d145e08dc0808aa88253005423881b50276434a080c44524750376036823705ba011c0668bd3170a0b7411b8aaf0bbe0f1c67a826b1fb21a3a066c0150af901b611b82dd12c201b40238015046e256c7e187610ece18fc066846f126621943d0895c819b24f42198f7d025101b600a823705ba011c2a08b7f215e01444b085d9127a1da44994051819a00540368043084a014406e8047087e040442b8893113a0a3c2f583d7108e28bc4568ee7115504060368043087e011c0808065139d040600a806d00a2010c21280dd008e04045178143131e276c4f58a57051e17ac77389e8828701940234101808e01944be40f78cd2011a06ec2d70199033e1a88a451b3103364cf804700ca219a051c3d702023762037c541044e0742036c06d0146286a036c01500da01bc05180cd054204543b08725019e186c0fa8afd15fe1e3456a40cf81462c0403781ab0bb2028c06682a1022a1d8c0df8afe819b033400a85410ed60142066c03f014701bc27f80a2815700543b540a3802a01bc16e81ab00a211c40518a2f177a299c3d08bbe8147223c037cbc101562c0c5be8bc1008e0c9c535806f178e0f1c06e874b235e09ac0418b51178a152c16e81aa80df0054535806d8afa0142035c329008d014e1e3804680a301444ab890f10322344021804712a607742128897087e0332028c95309fe243a01cc2a503110056035805300a2005401c806d092a3162036c05300da00e601c80150c260654637406d80a2014c24a806e80a7011c02885d5066201b4029836506b6125463c4053808e1754198806d00a2125402940518baa011c9bd8051066201b6139836706c231b2028c06d26f60144035806f8baa0cc4639804700de40343fd8c4280df05ac645406da6f6011c00a85d518b20cc40a1406b8ba61754067405180a200e400a86130b5231bc67780470ba6175422086dc80a731b41af8c7080a31854892403b86d2011a01cc0150ba601bc2e980a300a6014407b806d007600e428b8c868073005460b861303c62d8c0dd801d1b9a03bc26986150baa071c0e4806b007204845fe865d034209f42758c048393191c3278f8d0d564d8c136824b1869071e2e9851726cd028e07b85d3014600540e3406f8a2e316a029c06d002a075c0e481e700a601bc62b8c53038b0d94023406f80de03dc2e980a38422028a037c1d71fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x1be0378115014a13fc042876315b22b6c048809d8bb206fa037c1150ec21c9404e81d909fe02947dc81150ec21c948c8875f1e0a00dc4848091232e01bc56c40a589fe08c204ec037019a10da048c0a504622b7c042c115026a1d8203fd173016d01e6140805080cb117c0284037911e00da025cd4f00a100de2fc88e108e2012c01b8d628097238402580a5144e176450b81150ec21c9403280bf144212c48df919107da1d4a032c8e108e217e401b404b813e011c4708a19085a02fc06e805105da289c7e18773143100f61928046806b2e7c5ba80d9045d004e2388035007a004c11d9050802700f402181b508e2011c0fd83310026125415f803500ca0b0473d86070c12023c0468293231a414411b804b046a073410f831f05aa05b4098912718ba091a01ec471006a01940468047231a06d4164807903021dfc0ce8f29046e072428b80631bfa04c401e802d13920b9c7b84079806a08ec055406588e21a3c11d813a806b11c48c681b514c205e41f388b7006a04f416b809f03f6145c1648f47007900d67358a610242007401a82d7224d00d601a826108e239ac90d88e5036a011c19882bf00ca272c107800080cb00d4130847100ca010c0da82bf0c120be46fe4035a31a0f9c23881b502f222dc5308065008604f4735921b11ca011c1988013092a048401a82bf00fe0be403c407f9bae29a4749924d2491019623881b5057e018c19883e702f200f428b87cd1bda0b5c87c4061884e011a01bc26f007d00b64af8b0d006e29c2007c02d001d00de2388293046e2f445e782dd17aa152c01b8aad0bca1ffc3bd863f2356281a01bc2d7161900ae9098050802f005c0ee8047064e1344394876700560d843008065006e3874198843f012d00de00b81dd008e0c9c26887290ece00ac1b0860100ca00dc7058609012d00de1988017087e005c1988401038e145a00cc4e709e2068200bc04700560d840ee8327002e006471480311bf6384482c8f908057011c0ee832709a21cac36b8017078a385c711836b084a00c40158e048063168c04880430a2d00ae82c8e0d04d63e443c44017a666429470e8fbb09e6380c1088df68027086c00b8012803f3a4c74684471b55005e30186071e3d004e7958013094e185c8de843f0022005c1a88bcb21aa007c304850b023e45243f18fc9010a0504095401f8026129c30b91bd087e00442d2811f01921f8c7e480850256152c76c40179e56004c2538617237a10fc00887bf062e0c640eb88e9059e094400b8f1f01921f8c0b48fc9239e02142f282571d0e32dc09540178f7e007c30488df22923d2c47340138022123c00b80131e3e0c8c3038f2b20d20efc18b82b7033e0b447d440179fce00bc0e040138c1210fc009821b20d21efc33a91490246237c8e781dd1c160d947074013891e10fc008821b1e5641a41df831703aa486c1468176802303cc0238013013a086c00b80f3006e125c244848b087e004483490790062007c18b921b005648cc2f681e1048e04c2015c0f3087e00dc834921b003e00c4245848920f241c400b849700221824279867503ca018200bc09d006e004c07980470436005c0159068802f096c01b848b0912031c070809d01e6125c0098047087e004410d9069005e486c00b817500fe03cc21f8037013a004c023821b20d2486c008860911ce452204ec0f3087e0cc203fc11f11ce032201bc0f3087e0cc40798df90026011c01b860919de19a2009c07f004a004c079843f24363c9c08f84951bf20edc2f6849b0942004453c806905a206842938544802703cc24a8df9002602742ca80aa813b03cc250801305ca434a009c013006d01fe07984951bf2126c2ca9050802703cc24a8df9087e00443048cef0026011c47389fa802703cc24a84a10c1210fc008809d03d20ccc0798609092a37e4250843f003a006c03f8db1002502766fc85ed006206ec97884030cea01fe05d81a700c100a60c680468033385c1b08e1a802f00940cb93490fe10046079843f002e0064250849b0392397c08f8025092a37e41db805106620044304859707a603a41768b5125ea19d409c40118032005c9198fdb093603b40e4807f087e473c3c5811f092a48cc64f84a1008e08b43ba8e63013a4c2404280291b263b046698e7d0422004203fc43f023e005c00c80ed008e34f41ad8d448033005c00c8f03066e036a00cc43f049e011a00bc07f087e005c00c80e101d2039413c80b3015e17b40758f0321be3cac139834d20f2486c06984711819034e023843f01ea182406940f5804a014406482df010a15b46f6813881d701fc0238017003210fc074824e80ff005c00c80e101d20394059889b048a01fc78190df01fd01fe255846f03bd006600b825b0bda00640218f250f363e1c14482171ea2042c675887913a6016e10c80468033005c2f6801900b6042c16e8ba080b7185c4c4825b05e2031a00cc0190172122402d4019808e10fc03f801900560d34199821b092a0f4c2cd8df880ff096c0638ced0486432c5cc80c080b744bc6fc813b00b6031c01180a92195016e6fc80c300b6248200bc5ed00fe043c11f8d5b002e03ac2828df9008e10fc07a83b70782093a07ac10f047e005c1788cf081d7122c110401781e6011c21f80b3021e08fc0128051002e0b742508497036637e416981cb01d6) (ReplayFast.packedGroup 6 0x13141238265050a172c15b917082ff39ac2ae80e308e206d4794918d033a05fc2c7408ba31a022c1e883cf1481022e0868e6b036a062c0d78301231a157421281cf0116337c7ab827d0059073e0868e6b002606d42388177031602540598199004a0de20d7c277036a11c40bb8cc10aba109413f80131cd6274404a827d03ee00b20c5c1b508e2129c1e783d1231a2902056c10d03f602b40168097031606d4138842504f9062e05681fb006e1f92056c46f04c602b4253810d04f20a340fd809f022a4c2408c818b01b209643f2418b815a043413c81fb05c604fc0e740ad83f6025c0868279051a045423781af015a30640c5827a815b06bc0fd8097021a09e4146811504860b8c09f80ad04f7128414d424384c606bc0fd8097021a09e4146809f04860454237828b0816128414c827b00963b8414dc0d500a6046214cc1fb012e485c755813f027a08ac14a804f1d3e0a1c28a428b807e0ff413d8eae84c7043414581fb04f20a3404f80d9022a098c3f24007860204ec070823b000d0a360fd846f036a05dc77081ce851709e40fd810d05c6025c98380ad092e19d2140c1210a9603aa13dc09f08ee036213cc1fb1c5509c623784ab094a4c545f64263823209660fd8b7f00da11bc55b8053007e103c016832109f9045e75584471b5d003e08b800e82db05b40098114828b077401640df807e083420540db83f6037a027c04f01b63ac412790a51d41036e0a28fa6809f3ab401d822b1d623a84522804f092a430c06d404f84ae013c0a28f2b1bc63a84250822b1d59013e0278de304ae05162338405012e0534697404f9d6a3a9c24e825708ce0ff4202809700ca34bc22381451b66013c6c342578882158c30642519d4a05440a58ddb233635fa023c35b008d093e1b0804684970d9c0234245886a011a121c42f008d08ce1a08046845f110c246422d88860fa2114c443070501462308050844b118c028422188ca014210fc37b00a1086e241805082c7058c028416182c2014210cc3e500a1085e2368050841b11ac02841e988d20142001c003006d079603d828a83230bf40c841d3a71200da004c00903a501a630b806883ab128454341a59e520f44520409d88422fcc04e4129826e15ec2868eec8197032c0234087810e011a038c1f3010900960088025028200440ea40258022009416e8128804b07940448011005a0094028806d09620dc40d281e90c5611d4224870f0e4e01c20f4c011004a01440368371005a151c2b2844b000a1cec39389bf008d07960088d490a86078616e810a825307842b0802505da251c04481290f220bbc16782290b220834158800503c6073416284da83c3009465741df853223da0eac543015600dc0c241499cb6011a01bcd6d0662069c0a480130a86011c13d80370b52075436185131b9a13ac6bb818d0db1075613d85430b52151c0a4802d042a4b1c659806c806f45dc1e783d1033a09ec2a1801307a2362c1e782c9006d05262a1801322ee09ec0a485a704660f3c1e8826305b6031a01bccf7245d00d601b8034805b00dc0164077806e01da0e7c0370449025e01b8096800b00dc00241cd806e20020e5c03711fd070601b8aec837f00dc3eb41a7806e1f320d2c0370971063601b8798826f00dc09b4185806e24620c0c0370fd905d601b8bb882db00dc58e415f806e2dd20adc0371539050601b8a48827300dc5bd4135806e2b72090c0371711046e01b88da823300dc49c4115806e25aa087c03714f5042e01b8a2481ff00dc53e40f5806e1f1a079c037163d03b601b8be081d700dc5c540e9806e2e92072c037141d037601b8ab881b300dc4b740d3806e298a064c037130902ee01b89a8813f00dc4a74085806e2412037c037128901b601b896708e201bc11b806c80df00dc53b406d806e02ac58c80130a89018e75989210b0101060af8050807f0f7c02840398522068201bc063010a00dc036809f05ae421c03785410082089c1458b51019a3c6c5d084c0806f00dc01f8038816f41fc25d88df17be089c02e8bf30a8202745b1815b08aa04ea04ec279148100fe148809d016e17e4447803e816f0274036853f03c602ac21b409d80da12ec2fb81a117e601746f9805d044e092a036c06d010b00dc04f82d7122101b603682d7013d01b60368037161e176404282a1022a1d7c782803716121ffc585408588e208dc037c037111e2872036c2ed04e1018e176809e806f01b408a87610e4a021405b81d900c601b408a806f013a00dc0d2875f07aa02ec2588d6481770a6c03a85dd0c6d027604f80c9022a1d84392806f017610dc06c80d30232045c06e91f3064246fc918809c81bb17e406480bb086e01bc06982cd022e046401b8085189e0af4066850d008e0c9c74a40d381b2034c03780bb086e032408a87610e4a4cec19091bf1ac9036e785804681b300dc05d8437158e01ba069c1150ec21c94268832100de464406481a916c22452064c0630177021408a87610e4a076405bc4d1014b0c9c023409d857a2c42042c4ff010902463c38050810b021404882a1022a1d8c052809d05da2b7a052cad9012300dc2a08d4900dd021603780371ada13fc56d406f80da01bc0528085006e150408a875f1e0a1d8438687250522089c89481530d7a114c2a3853906da43a40288041234a10da042c4ff0121)) (q (ReplayFast.packedGroup 6 0x1dec095401d81c2032401b81e900ee0a5c00785c70b9600748fd804924c64d5416a401d807e032403181e9052e001c01b801d1e5e4c9c66f83b7044a129c16982fb025a024e005869c803b00dc03b801d018e06dc4bc401d8b96171c0f4800f0166086c11282d3047e024c00e82051f79018e064803703d201dc14b8d0104360b5c0c884a700c60ecc1d88517083e0192070c2910b92173c064803703d201dc14b81e705a2035c11091fb0345035e110928900a1032e00780d88193003c0c240bf806e022205dc33b0811029e6df8ef5088e3bba04bcd8102963aa2047ce8f008e3a6a044c0350fc901ee0408220809f1294794822e808315140554035801e042c012c02d001e009408782d7019205040728007059203840f181cd051e01cc3478cb9035209ac1c791b2804b11c40da800f01ea09bc01680bf084a06942ae401f8216003e00782ed001e007c17782dd004a12240df8ce0804b003c16e82ef05e2007c1659307012e12242388627005a3ebc063808d181a05e4168809b0081007e00f800f08e20bc416e8025005a025c165813f006a0224047807b0942013a03dc07b0af1023e016850d1b0e3a54052815b025e04e203dc07b010226cc0c040898812171c2e78d5f0a09013e1658097008349340528134806b0b2c04b8471006a013c43c8dcb03d6075411e8504806b009443c8579148a336a00fc00f01560b1c17882ef05ba00b400f851904be0224315854702d20b2c01a81b319c207542bb83c1000a04d406b873b0e4e01041909230808326cc0478691046a1f4201ac00f05ba0b2c04b80890c5611c405584a7076e069c198806921f24932011c15b0b3204e200fc00f004a01b42a087a705da089c05381270a1e0b74078400f803e003c0b0815300263cdc079401f802601d2007c01f017600b42388013187e01b425880cd08ea0104742800f07aa173c16a82150446062c658873f006a1c4c6f88134801f007c05d802d08e2004c61f806d0962033423a80411d0a008c0ef800f042a062c04b873b0e7a1bdc3bd80cb0b620f6431080e8819700d40888875026902ee0cf80131d0a11c404781f903fa31140af81b3092e12643fe8d15077e016a011c01308e2007c61f806d033e11d402080cd005a08bc0628f5f077e05b415e8129042a04dc31181ca803f01040098e85019a00b40bf8187004624ec04b800f017601b400f80a501d6048409880cb057a001205dce85044e32a41349088803f03340bf802300263a1449d800f012e061c0208519017605ec1488dd31ebe04c4114837104a2313c00f417b8a3200b416a87fd042a0af409b92c682bf0a441678a4f047d02ee009818708e205ec09d81c9046a08ec16a90891ba6099457080ba801f11c400740238026008c0e08013005a0cac09a402380820334016802305220b54894821500da12c4920818a8047004c0af81b3030e010474287fd1ebe0b2c2e682cf00461fbc1148331003d057e0c380131d0a11c40fe817902ee04340d3815f243628120afc08300820334016829103ca0b5403682150962062c39d873f0dee1b9c734880f02bd062e28f91850501061e23880af018606b4175819b1a42010400980cd005a0f4c04b82cb095204c417380a5249905fe02085cf2252004c742817f05aa088c2388187046a04ea0c3c471002605ec47984bf034e0b3400f417f86363e12020c471030e05ec0bf80ff0082012c0288ab52266171c2e781bd053e498c220805a82ff11c40c38179036605fa0c3c47100263a140478187011a05fa0c3c04100a208640c3417f802611c461f821b0abe03cc036821702c20b542e785c90b9a0a44110805106da498c0b68edf12b20994284800482db0b540cf90f682d30ef41144117822e3a8a07fc161042e089203bc07700260464016807701fe00140b48b7f00da05fc1b881dd1e5a15240b6417f96fe004c2878007058e04dc2bd8d57028a1d6c7164169805a01dc07f8013000e087403740ff8026046a03bc50f000a01dc0168005039a3ec406487230e5e146c16b80e480ef03fc17182c900ed03fe087854d01fd003616b82db012e001c16481e3039a341c7c48d6702d206d40064169812e0214097809e8263056c07581db027104ae0b6928b01b102b60098084813b091401e83fa812b360c1278d7c81171bfc3aa4067808e349a003c007015a019c47380ad000e0634021849d00221f8c0e98a6d02560cc48e78fc9012a13f402982d702d24bd42f2828f04ba468429284191261019e033808b0007150c001409580d60294497408b800e02b44734067815a001c4738007015a063416b8169037204ac00887e300ce0a9c6614067815a001c0c680110fc60b5c0b485e5025606e43c585ef239e019c82881e901163f2430e84bb00ba02742b788df18c1022e64a877b0ffd019e0c680110fc6185c2a08fc90a9612c46ea87230e4a3c143a4928b1e0e162a003c10d0116019c00981b508e205dc0cb8e6b094e038c29e8007012a4d1c00e801b02fe0b04304813d1e46449c098417f80ce02b46a940e1836a11c4164800680cf04340da847102ee05fc05980e10022019a070c1b5021a39ac0bf80e11c560c020bfc10d036a11c40bb808b02fe3b8404b8e2b0ce905fe0da8e6b08e2001c238817f036a05dc770918d19be004c73582f90582182430390970262) (q (ReplayFast.packedGroup 6 0x5ee055811e82c739340bd821102c639da0bfc3bf0b9e09ca076c0ed011105ee0c18e4c81db01ac01e80ec82eb0904899401f83ba035a001c003003d01fe001807e800b000c103800481b7036c0024171800642da0b7c00322e905b60ff800482d74b1400240d180060342058c003016102d60028003016905a60018dce81fb000c07e4163800608e20afc0031741030600180c082b725940024155a42a00120a8ca730009053e0018f5e829b000c743414b8006287a0a2c0031991004600880048283000c0e1413f80061eda09ec003226104e63338004826f18bc00241358006461a099cf25000904c60018e84825b000c718412b80061f9a094c00500062962093c0031415048692c8004823b3d44002411b8c22001208cc60b0009045e3028004822b17c4002410f8bde0012085c003122503e6001891a81eb000c4d040f380062b62078c00315b503b60018ad681d7000c48840e98006245a072c00316150386001828881bb000c17b40d98006218206bc00310d10356001886e81a7000c43640cf800621ca065c003134903260018914818f000c43540c380062c1a05fc003162502ee2858004816f000c54240ad80060a0a053c0031345029630480048147183c002409f8006288a04cc0031429025e0018a888127000c58b409180062662047c003118d01d6001807480af00146a68057011e093c69f408f800a3534047804b0c12024423790c309450246198808f800a353402b824b1a6d0226001823080f7000c238807902c2129c02881ad03e101e60018f5f0fce11c40cf84970abe01e40ef8a4c80f3000c7af8c8080ef11bc01f80bb01bd019600189728097012c7548065049e3a6a032c06500963aa41258a451d1d01960028c4b009701c4025806480e310fc002404b80e2035404b804b1e560b9c047404b800a012c6ee807101aa025c0b8843f092e04b408b822480e300140258ddd031e3b848cd813d1a5204140a78ea9087e012c6ee8497093a014408b8f2b1e82023a025c151029a308c7548d29023a03e407b8fe71e563b8498d81170186012c90d834c80db000c41e4065866201da021c003135500d623780ce805b000c4704013800633240c9822e801b000c161400784020012001c0050006010c3048035000e0cc40068013023e00b41308d3c805b00140018035001a004c08f8331000e010c3048d3d002b050c045400d800a00d41988007001a000c021860903c600b400a808b1c3900b601a8188801b001c0064015800a010c0018609058200d4685811f25f206d46e3400d805a004c0028043084a0194016800d0ff21be439480030582005414788c50046240200ac00500861094032802d001a1fe437e86b50de61adc1518005000600d408f80430c120b04303806d00e22314051812f095a00546794071800a000c1608043084a46dc480820f032900362dc83d7001a01b60028043084a233c8db8948801b0f641ea8217001a01e42a0816105b60b640d8822101ae087c0634065805a048c01a801300da206a016c0050086000c1608425005a048c41d828f236e2122016c0050086000c00882c10c0e00d40a188c312f625c44c381b508e2028c03284ad02c205dc120929c8007001c03d800300e200d408f802d0112349c11988d4811329149998d25038a34a2001c00300e205ba03dc071005a050c16b84c516ee0002001c07100f603bc00188c280f701c401a81b9023e00b42c385111a5d00b600292c5005a01ec077402d805a001c0448071006a047c048806b06623492048c12300e200d408f82d7000e4bd44c68ce6811300b403888d2805b022416b81dd00e200d449e8901129200b440d40898112001400391a305ba01c401a811f1a0e078c3d5801d09d6050c6f08d311e7222ca044c005000e0b5c0388043084a00d4044872b0e5a1bec35a923b054616e41fa4089800a001c0388043084a00d48eb802309a2029408f8d0703c602dc5b840859c1a011c705407b80e2050c4104071836a004c01a8331060201c47918e7f1c1203dc1a6921b21a501de0458e8e80e3001401a8331258a06d41808faf04b609fc038847103a237a2038d0710bb603da037c22b1a4d01b640a821d1025018e4748004806f00dc76680471dc501763ed81c5014d00de0e2822b1d8100d60fd8004805b17ac097828f1b221ae415440238ea246da00fc0fd03d9003e002801109564c240274005800a007a006c07d00f50016031806f000a11bc006803700260b5c28b800f012204cc164816a801f01bc01f887920b20264007400580de02245bf806d002600dc038800505ae00b425880d90046048401a870f00b9008e25b8ab700461de2038c0d30026027a01ac0ed02ea1d0406e40259d22011c74e400580c602240658005006a009416b811b005a0514038833e80df01dc00f8007006a01bc042811b051e04640aa802c80ef0b5c00f4067807a3d0a012c0bf0049019621589510d29009600f80250229017695e870100da0db425d805c803f007c0c2406383c20b740644049838a08ac745401d80ce3492007c0c905b6032416c80c905ae038403181e901920074007822100ca0b4c10d823f19c625e2007c0c903d2001c007836d00920b5411f81630f3a1d1425382fb0d36024a024c0c903d20a5c036802d006e003c10a82d321d6014439e8475015a) (ReplayFast.packedGroup 6 0x8bc01f8125000e006c2ad80e3217205848bf400f88de003a00fc20d007e004c204830f00ed00760058035000e000a00dc46f00e212aa000c2b30001006608b800080270294000400d802604e2003c3ff08de002c4aa855702ce08840038499035600342ce8510801b09341278048800f00040058087022e0ffc19d831303420a44003400b8002002c00c833b097e07d4006401980020084005905910f2029400d846f0816007c6ae400b80020084052801b08de002c204805b07c2006200dc0010016008405d80a50662016c27980ed0036009c00e8025007639da013c03b1c99007600d800b0076084405e8014803700040768021014a002c198805b09e602ec00d8e4f004e00741088e78804f008405d802582de057c67640198002002c01080a520d2128a005c00100420094052846f01ce02ec24c9143204e092498480b9001a04fc129865b0242006447980b50822002c4e840258002008405d80a501ce450c018833102da03b481383b1049212641e28027011200040068011017602940158025005e091403680cf0526035427e80d2805f000410882b31c9d0096000800d054a048c1228ebd1d8a3b5415982b51c9e009412a402b8002004405d80a511ea0a4c072802b13ea048c4f882450a963b52015c14301ad009e01080bb028a409a012c0611d7a051c768402182d212840008169021e125c24e80251e56036c0138331005603447708153004204a40088425052208dc09d81d704e62f2c059814502be01640a0815d02c200cc116805500c6015c0ec84ad006e00bc04440378086048c79b8267138100be68c8cbf012e058c7e891630df20e2c39484cf04e9009e013810f004a04a414881d704e62f2c0a2812d0b560102013c169021e0094795849d092e04a406d84bb066200ac08382910072075c139822d01fe0512012c0db0662000a010c07d010200aa00fc04d0169007619880ef04c2394200dc4eb0492000a005c13718320f8453f80b48013003400040038002016c05280368003007c01281550002000c02280f70b3a07b2001c01f000205ac08a800a80030024000810d012a007c0aa8511003a36c4017802102be006c0138002805f250c00f402180420bac00f4021803a007c0aa80950a220004086927b004e0084001c01f02b6009419880f700d212840014021803e056c0b780210291009e012801f02b61eac0b980f7094219d4045805c803b007c0aa80930a21006e03d801e80170a440f740098002025400f829502b605542888dcd1e82002403c8ae1050e096c09a80f68013007c0ad80251e8237340aa8511003600bc013810d022a080c27384f3001203dc0428105094204d402880038cea022a000c01f02b60254050807f0002055c00f815b012a028403f800124360554288800309e60d340af8ae08007009404a80a100fe000417380f7010a000c02380508003007c0aa851102b6007400f8d0702aa002c107815f01820004279802100de012a050c095028601b204bc1110115025607a801f02b60224047807508e20f5c012806b0246109408883f70df21ca48df8065052e032a049c4f309ca01ee03180798556007a034c0510109017600f82a51af6349466290d71bad011e02382131cdd01461098e6c80933b7477584471b7500ae02e8224803f4bd401280710056047c02480510246007400f8d06803b237c198801d1a4a3c3c0e2804a80a30094038802b023e0124673805111fa0114692806b016d0146097807480930094038814d005700ac022c02500e20cc2015c01102620144022804b01ee01240158011029e0094038834d06a6095c46f84f319da2b82015c471002246f40158177077e06641174045815601440128071002203f40a78045025602a49498743224e2b82022c011029e009425080ab08e205dc0be815901c6037402283d304ca36742ce939480930094038921b00d201241a8834d021e05ac12b84f3018a02cc07084e502ea2b82034c2e7004901460088043004a048c0388079029e04ac028804b00f646f467b81df00d2485c23b807480d30094038921b156a0d340244051802202ac095814f004a01c403c8123008612840548d8500d2058423b897a804b025c0c3933302a2009408d80ad00a2126498380a1012a060c049841700e9024e04b80510932046c0a89307014200940568187266639bc109810280a300940c3805100ea08cc0a5405180ea025c0c393331d3e3a7405185c702a2024c20a818108ee35f424f90f900a102b62d180ac812f061c0c24025830e05ec0259333004a025c07d8236812f061c288811a804b04240124093830e04cc04981330086025c13281890266010c04bc00103e6054404b418982a2082a0c3c10f014506160bd804a8307369c1048e70830311d423b81e9094905ee0bd822b148a00ec74e417b807607147484109849e092c74541078212041c0d04029805201920b6c17b049605b20bfc2451c3505b6023816c82f739d41278e7882d3043c08c4019855e006202bc2af04d900560b4805705ce012c0b480a500e205ec00a8ecc82f705a4038826102d2012c0528ecc82d3015c0bd804b02d205fc01a805b030200320bfd10900b6047c90d84712152128a0bdc04b021e05ec09c800d02fe0606148809a82ff11bc02d817f081105ee884805b02f6185c251921b20d1)))) (q (q (ReplayFast.packedGroup 4 0x774332872b0e5a1bec35a82a30b7201ac1fc401b8246091408884af13860242004c013023a002200cc49b046d003e2c384d3001b1444003400980ca002400080110086048c077800d03b202240488111013a014c37c80150c7e02c4210916901950036032800d0022010a006c007011e0a4c006800b024600042388013057e003c198826102fd003605380f50f02032a003c001000e022406b80d902263ee439586fb00ea049c03340078002001c0888088800f001c07780e50002022410e80f0800f000400481150232022403a842b001a376437c86f30e521b94782870b0032001c0a180648033023c01180ea800f01d400082930bc6022400387ff01e5001e2388053007a00541cc84a1010604ec8bf81532586001a007c0010111003600881430085001e0b0821702f1000606d80130022003c000800701ce007406f81b30019001e0078001000e004c0078001015e0044237804f01bd003e00482910026006401a82bb0016006a000c01308de007c85c80010042009400184090b3a003c01f402580120a4400c809a80430024148801308de0064208817d0376348a000c01f21720024009846f001600040b28511046e071c014401f82e20084008801308de04fc027805f007e007c110402185d60022003c011002611bc05780b32662) (ReplayFast.packedGroup 3 0x2ac0644005801a000e000801b0112003c0018007017e03c4009800900160874074810d08e212ac794817d07a6023404f40038002000c002802d003a04740a680190029001600d827d00020224007800480070004044800f000600162128245023a031a001c001078a0cc400d827d005a150c00e810f017600142d282910ace09cc001401d801e042a00dc0d7001e030c00d80070286002200dc8f5019a03aa007c01b003a007c00780cd01c900362c3800c803f006c075401d91ea006e00080890022006c00e8111019d006e00e811100da007c00e801b03ba1784088829d0f02200c06983d90201007e09e801d8036)) (q (ReplayFast.packedGroup 2 0x2e000801b00060224008806b0b0e001c002800903ba134439586e700a60e441b691af0106087408685bb0e92002c2c58547183e003430b817d0192350c07c400d8002001400d8003011200440358587000e00240ee84d10e561b9c029839106da16ec3a4858b0a8e307c09d800d1a864a9c10b80f8801b) (q (ReplayFast.packedGroup 1 0x1400481dd0016078c04c8053002e3862005c0010036000c2c38007011201ac002800903ba134439586fb0016003493a8072801b0004044811101b1) (ReplayFast.packedGroup 0 0x400d80890006161c003806b0662)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31053 : (runProg 6 (evenMask 217) (s31053,get4 s31053 0) p31053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h68 h76 h84 h90 h93 h95 h100 h102 h107 h112 h114 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31053 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4699,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,(R (R Z5210 u22 22) u100 100),Z958,Z958⟩,⟨Z2173,(R Z6130 u28 28),Z2173,Z2173⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7512 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4847 u76 76) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5433 u32 32),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2427,Z6650,Z2427,Z2427⟩,⟨Z3446,Z7714,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4960 u14 14) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5629 u32 32),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2661,(R Z7080 u52 52),Z2661,Z2661⟩,Z3719⟩,⟨⟨(R u7 Z707 7),(R (R Z5068 u22 22) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1920 u102 102),(R (R Z5740 u102 102) u114 114),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2875,(R Z7252 u28 28),Z2875,Z2875⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4748 u14 14) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,(R (R Z5243 u22 22) u32 32),Z1053,Z1053⟩,⟨Z2210,Z6318,Z2210,Z2210⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z7548,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4871 u76 76) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),Z5470,(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u112 Z2498 112),Z6894,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3524,(R (R Z7752 u28 28) u52 52),Z3524,Z3524⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4993 u14 14) u100 100) u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1712,(R (R (R Z5654 u100 100) u102 102) u107 107),Z1712,Z1712⟩,⟨(R (R Z2743 u54 54) u61 61),Z7120,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3763⟩,⟨⟨Z758,(R (R (R Z5121 u32 32) u84 84) u114 114),Z758,Z758⟩,⟨(R u7 Z1986 7),Z5785,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2920,Z7283,Z2920,Z2920⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4773 u22 22) u76 76) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1124 u94 94),(R (R Z5260 u22 22) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6430,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3337,(R Z7592 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z330 71),(R Z4903 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1427,(R (R (R Z5589 u32 32) u100 100) u107 107),Z1427,Z1427⟩,⟨(R u121 Z2550 121),Z6978,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,(R Z7801 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R Z545 u107 107),(R Z5017 u14 14),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1773,(R (R Z5672 u100 100) u107 107),Z1773,Z1773⟩,⟨(R u126 Z2807 126),Z7154,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3818⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2022 71),(R Z5826 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),(R Z7393 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4220 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u4 Z159 4),(R (R (R Z4827 u32 32) u76 76) u102 102),(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5281 u22 22) u107 107),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R Z2344 u125 125),(R Z6546 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,(R (R Z7650 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u95 Z1585 95),(R (R Z5608 u32 32) u107 107),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R Z2637 u52 52),Z7039,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3671,Z7824,Z3671,Z3671⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z5046 u14 14) u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u4 Z1827 4),(R Z5698 u100 100),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2853,(R Z7200 u52 52),Z2853,Z2853⟩,Z3859⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5161 u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),Z5872,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),(R Z7450 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4495 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R (R Z5216 u22 22) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2183,(R Z6162 u52 52),Z2183,Z2183⟩,⟨Z3117,(R Z7520 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4853 u76 76) u102 102) u114 114),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1233 u84 84),(R Z5442 u32 32),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u112 Z2435 112),Z6686,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3471,Z7729,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4980 u14 14) u32 32) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),(R (R Z5639 u32 32) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,Z7087,Z2665,Z2665⟩,Z3732⟩,⟨⟨(R u7 Z720 7),(R (R Z5089 u32 32) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1925,(R Z5750 u102 102),Z1925,Z1925⟩,⟨Z2888,Z7265,Z2888,Z2888⟩,(R (R Z3974 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4753 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1067 93),(R (R (R Z5247 u22 22) u100 100) u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2245,(R Z6362 u28 28),Z2245,Z2245⟩,⟨(R u95 Z3257 95),(R Z7562 u52 52),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4875 u76 76) u107 107),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5495 u114 114),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R u112 Z2505 112) u128 128),Z6898,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,⟨Z3547,(R Z7759 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z497,(R (R Z4999 u14 14) u100 100),Z497,Z497⟩,⟨Z1726,(R (R Z5659 u100 100) u102 102),Z1726,Z1726⟩,⟨Z2748,(R Z7132 u28 28),Z2748,Z2748⟩,Z3780⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z5125 u32 32) u84 84),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u7 Z1993 7),(R Z5792 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2928 u128 128),(R Z7322 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4084 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4778 u22 22) u76 76) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R (R Z5266 u22 22) u102 102),Z1129,Z1129⟩,⟨(R (R Z2316 u46 46) u61 61),Z6446,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,(R Z7596 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z334,(R (R (R Z4909 u14 14) u84 84) u100 100),Z334,Z334⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5594 u32 32) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6995 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3642,Z7808,Z3642,Z3642⟩⟩,⟨⟨Z553,(R (R (R Z5023 u14 14) u107 107) u114 114),Z553,Z553⟩,⟨(R Z1790 u3 3),(R (R Z5677 u100 100) u107 107),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2826,Z7159,Z2826,Z2826⟩,Z3827⟩,⟨⟨(R u65 Z843 65),(R (R Z5146 u84 84) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2052 u48 48),Z5837,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2957 121),(R Z7413 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R (R Z4832 u32 32) u76 76) u114 114),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5288 u22 22),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R (R Z6562 u28 28) u52 52),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3390,Z7674,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4928 u14 14) u22 22) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u95 (R u93 Z1590 93) 95),(R Z5613 u32 32),(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨Z2644,Z7045,Z2644,Z2644⟩,⟨Z3689,(R Z7828 u52 52),Z3689,Z3689⟩⟩,⟨⟨Z680,(R Z5053 u14 14),Z680,Z680⟩,⟨(R u4 Z1836 4),(R Z5704 u100 100),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2859,Z7211,Z2859,Z2859⟩,Z3863⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5166 u84 84) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z2131 u107 107),Z6046,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3033 57),Z7464,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4739 u14 14) u76 76) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z976 4),(R Z5221 u22 22),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2188,(R Z6194 u28 28),Z2188,Z2188⟩,⟨(R Z3123 u128 128),(R Z7527 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z294,(R (R Z4859 u76 76) u107 107),Z294,Z294⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5446 u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u112 Z2482 112),Z6885,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3500,(R Z7744 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4985 u14 14) u32 32) u114 114),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u65 Z1694 65),(R Z5643 u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z7099,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,Z3738⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5098 u84 84),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5759 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7269,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4762 u76 76) u84 84) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R (R (R Z5252 u22 22) u100 100) u114 114),Z1108,Z1108⟩,⟨Z2252,(R Z6394 u52 52),Z2252,Z2252⟩,⟨Z3319,Z7574,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z321 71),(R Z4882 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1370,Z5501,Z1370,Z1370⟩,⟨(R u57 Z2512 57),Z6911,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R (R Z7764 u28 28) u52 52),Z3568,Z3568⟩⟩,⟨⟨Z506,(R (R (R Z5003 u14 14) u102 102) u107 107),Z506,Z506⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5663 u100 100) u107 107),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2761,(R Z7136 u28 28),Z2761,Z2761⟩,Z3786⟩,⟨⟨Z798,(R (R (R Z5129 u84 84) u100 100) u107 107),Z798,Z798⟩,⟨(R u71 Z2007 71),(R (R Z5803 u107 107) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),(R Z7358 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4783 u22 22) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R (R Z5271 u22 22) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2323,Z6490,Z2323,Z2323⟩,⟨Z3359,Z7609,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4913 u14 14) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u95 (R u93 Z1485 93) 95),(R (R Z5598 u32 32) u102 102),(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7012,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3649,Z7812,Z3649,Z3649⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5028 u14 14) u107 107),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5682 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2834,(R Z7168 u52 52),Z2834,Z2834⟩,Z3833⟩,⟨⟨(R u65 Z851 65),(R (R Z5151 u84 84) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u112 Z2076 112),(R Z5860 u114 114),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7427,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4422 u32 32) u100 100)⟩⟩,⟨⟨⟨Z194,(R (R Z4836 u32 32) u76 76),Z194,Z194⟩,⟨(R Z1207 u32 32),(R (R Z5301 u22 22) u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6610,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3422,(R Z7693 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4933 u14 14) u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 (R u93 Z1595 93) 95),(R (R (R Z5619 u32 32) u107 107) u114 114),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨Z2648,Z7049,Z2648,Z2648⟩,⟨Z3696,(R Z7838 u52 52),Z3696,Z3696⟩⟩,⟨⟨Z691,(R (R Z5058 u22 22) u84 84),Z691,Z691⟩,⟨Z1879,(R Z5713 u102 102),Z1879,Z1879⟩,⟨Z2864,Z7220,Z2864,Z2864⟩,Z3875⟩,⟨⟨Z924,(R (R Z5179 u84 84) u114 114),Z924,Z924⟩,⟨Z2151,Z6074,Z2151,Z2151⟩,⟨(R u121 Z3048 121),Z7470,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4743 u14 14) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z5238 u22 22) u32 32) u107 107),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2202,Z6230,Z2202,Z2202⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7541,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4866 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5452 u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u112 Z2489 112),Z6889,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3506,(R Z7748 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z484,(R (R Z4989 u14 14) u32 32),Z484,Z484⟩,⟨(R u65 Z1701 65),(R Z5648 u32 32),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,(R Z7105 u52 52),Z2719,Z2719⟩,Z3753⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5116 u32 32) u84 84) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5776 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2911,Z7275,Z2911,Z2911⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4767 u76 76) u84 84),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1115,(R (R Z5256 u22 22) u100 100),Z1115,Z1115⟩,⟨Z2262,(R Z6410 u28 28),Z2262,Z2262⟩,⟨Z3326,(R Z7586 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z326 71),(R Z4896 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u95 Z1378 95),Z5506,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u57 Z2525 57),(R Z6949 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3574,Z7797,Z3574,Z3574⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z5010 u14 14) u102 102),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5668 u100 100),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R Z2769 u125 125),Z7148,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3803⟩,⟨⟨(R Z805 u76 76),(R (R Z5135 u84 84) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u71 Z2016 71),(R Z5814 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z7379,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4809 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5276 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2334,Z6518,Z2334,Z2334⟩,⟨Z3376,(R Z7616 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4918 u14 14) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 (R u93 Z1581 93) 95),(R (R Z5604 u32 32) u102 102),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨Z2630,Z7023,Z2630,Z2630⟩,⟨Z3661,(R Z7817 u52 52),Z3661,Z3661⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z5042 u14 14) u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1820,(R (R Z5694 u100 100) u114 114),Z1820,Z1820⟩,⟨Z2848,Z7189,Z2848,Z2848⟩,Z3840⟩,⟨⟨Z864,(R Z5156 u84 84),Z864,Z864⟩,⟨(R u57 Z2089 57),Z5866,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),(R Z7446 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,(R Z5309 u22 22),Z1222,Z1222⟩,⟨Z2417,Z6634,Z2417,Z2417⟩,⟨Z3430,Z7708,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4954 u14 14) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1637 95),(R (R Z5623 u32 32) u107 107),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2656,Z7074,Z2656,Z2656⟩,Z3712⟩,⟨⟨(R Z702 u94 94),(R (R Z5063 u22 22) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1897,(R (R Z5720 u102 102) u107 107),Z1897,Z1897⟩,⟨Z2869,Z7244,Z2869,Z2869⟩,Z3883⟩,⟨⟨(R Z940 u3 3),(R Z5187 u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6094 u52 52),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3071,Z7494,Z3071,Z3071⟩,(R Z4627 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4703,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,(R (R Z5211 u22 22) u102 102),Z961,Z961⟩,⟨Z2175,Z6138,Z2175,Z2175⟩,⟨Z3105,Z7514,Z3105,Z3105⟩⟩,⟨⟨Z247,(R (R Z4848 u76 76) u100 100),Z247,Z247⟩,⟨(R Z1230 u84 84),(R (R Z5434 u32 32) u107 107),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u112 Z2429 112),Z6654,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3449,(R Z7716 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z427 65),(R Z4962 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1659,(R Z5630 u32 32),Z1659,Z1659⟩,⟨Z2662,Z7082,Z2662,Z2662⟩,Z3722⟩,⟨⟨(R u7 Z710 7),(R (R Z5070 u22 22) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1921 u102 102),(R (R Z5741 u102 102) u114 114),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2876,(R Z7253 u28 28),Z2876,Z2876⟩,(R Z3931 u102 102)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4749 u14 14) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1054 93),(R (R Z5244 u22 22) u32 32),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2212,Z6322,Z2212,Z2212⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z7550 u52 52),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4872 u76 76) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5471,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R u112 Z2501 112) u128 128),Z6895,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3525,(R Z7754 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4996 u14 14) u100 100) u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1714,(R (R Z5655 u100 100) u102 102),Z1714,Z1714⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7126 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3775⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5122 u32 32) u84 84),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u7 Z1987 7),Z5786,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2923,(R Z7288 u52 52),Z2923,Z2923⟩,(R (R Z4051 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4774 u22 22) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u94 94),(R (R (R Z5262 u22 22) u102 102) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2295,Z6434,Z2295,Z2295⟩,⟨Z3339,(R Z7593 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5590 u32 32) u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2551 121),(R Z6990 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3632,Z7802,Z3632,Z3632⟩⟩,⟨⟨Z547,(R Z5018 u14 14),Z547,Z547⟩,⟨(R Z1787 u3 3),(R (R (R Z5674 u100 100) u107 107) u114 114),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u126 Z2813 126),Z7155,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3823⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5142 u84 84) u102 102) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2023 71),(R Z5827 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),(R Z7401 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4235 u22 22)⟩⟩,⟨⟨⟨(R u4 Z160 4),(R (R Z4828 u32 32) u76 76),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u71 Z1171 71),(R (R Z5283 u22 22) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2345 u125 125),(R Z6550 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,Z7660,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4925 u14 14) u22 22) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u95 Z1586 95),(R Z5609 u32 32),(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨Z2640,Z7040,Z2640,Z2640⟩,⟨Z3672,(R Z7825 u52 52),Z3672,Z3672⟩⟩,⟨⟨(R u93 Z644 93),(R Z5049 u14 14),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1829,(R Z5701 u100 100),Z1829,Z1829⟩,⟨Z2855,Z7202,Z2855,Z2855⟩,Z3860⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5162 u84 84) u107 107),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u121 Z2119 121),Z6030,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),(R (R Z7451 u28 28) u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4500 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4734 u14 14) u22 22) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R Z5218 u22 22),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2185,Z6166,Z2185,Z2185⟩,⟨(R Z3118 u128 128),(R Z7523 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z284,(R (R Z4855 u76 76) u102 102),Z284,Z284⟩,⟨(R Z1234 u84 84),(R (R Z5443 u100 100) u102 102),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u112 Z2437 112),(R Z6694 u52 52),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3472,(R Z7741 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z436,(R (R Z4981 u14 14) u32 32),Z436,Z436⟩,⟨(R u1 Z1674 1),(R (R Z5640 u32 32) u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2697,(R Z7093 u52 52),Z2697,Z2697⟩,Z3733⟩,⟨⟨(R u7 Z723 7),(R (R Z5090 u84 84) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1928,(R Z5752 u102 102),Z1928,Z1928⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7266,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z3976 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4755 u32 32) u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1072,(R (R Z5248 u22 22) u100 100),Z1072,Z1072⟩,⟨Z2246,Z6370,Z2246,Z2246⟩,⟨(R (R Z3258 u125 125) u128 128),Z7563,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4877 u76 76) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1365 u28 28),(R Z5496 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u112 Z2506 112) u128 128),(R Z6899 u52 52),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3550,(R Z7760 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z499,(R (R Z5000 u14 14) u100 100),Z499,Z499⟩,⟨Z1729,(R (R Z5660 u100 100) u102 102),Z1729,Z1729⟩,⟨Z2755,(R Z7133 u28 28),Z2755,Z2755⟩,Z3782⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z5126 u32 32) u84 84),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u7 Z1995 7),(R Z5794 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2929 u128 128),(R Z7354 u28 28),(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4779 u22 22) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R (R Z5267 u22 22) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6454 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,Z7605,Z3353,Z3353⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z4910 u14 14) u84 84) u102 102),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5595 u32 32) u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6996 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3644,Z7809,Z3644,Z3644⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5024 u14 14) u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1791 u3 3),(R (R Z5678 u100 100) u107 107),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2827,Z7163,Z2827,Z2827⟩,Z3828⟩,⟨⟨(R u65 Z845 65),(R (R Z5147 u84 84) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2053,(R Z5853 u114 114),Z2053,Z2053⟩,⟨(R u121 Z2961 121),Z7415,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4330⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4833 u32 32) u76 76),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1182,(R Z5290 u22 22),Z1182,Z1182⟩,⟨(R u126 Z2380 126),(R Z6566 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,Z7684,Z3412,Z3412⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4929 u14 14) u22 22),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u95 (R u93 Z1591 93) 95),(R Z5614 u32 32),(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨Z2645,Z7046,Z2645,Z2645⟩,⟨Z3690,(R Z7830 u52 52),Z3690,Z3690⟩⟩,⟨⟨Z682,(R Z5054 u14 14),Z682,Z682⟩,⟨(R Z1839 u52 52),(R Z5705 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2860,(R Z7213 u52 52),Z2860,Z2860⟩,Z3864⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5168 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2136,Z6058,Z2136,Z2136⟩,⟨(R u57 Z3034 57),Z7465,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4535 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4740 u14 14) u76 76) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),(R (R (R Z5235 u22 22) u32 32) u100 100),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2194,Z6202,Z2194,Z2194⟩,⟨(R u126 Z3204 126),(R (R Z7529 u28 28) u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4860 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u121 Z1276 121),(R (R Z5448 u100 100) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2484 112),Z6886,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3501,(R Z7745 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4986 u14 14) u32 32),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u65 Z1695 65),(R Z5644 u32 32),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z7100,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,Z3739⟩,⟨⟨(R u71 Z740 71),(R Z5099 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1946 u46 46),(R Z5760 u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2905,(R Z7270 u52 52),Z2905,Z2905⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4764 u76 76) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1109,(R (R Z5253 u22 22) u100 100),Z1109,Z1109⟩,⟨Z2256,Z6398,Z2256,Z2256⟩,⟨Z3321,(R Z7578 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4890 u76 76) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u95 Z1372 95),Z5503,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u57 Z2518 57),Z6912,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,(R Z7765 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R Z514 u3 3),(R (R (R Z5006 u14 14) u102 102) u114 114),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5664 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2764,Z7145,Z2764,Z2764⟩,Z3787⟩,⟨⟨(R u112 Z799 112),(R (R Z5130 u84 84) u100 100),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u71 Z2010 71),(R (R Z5805 u107 107) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),(R (R Z7360 u28 28) u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4801 u76 76) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),(R Z5272 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2325,Z6502,Z2325,Z2325⟩,⟨Z3372,(R Z7610 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R (R Z4915 u14 14) u84 84) u114 114),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u95 (R u93 Z1487 93) 95),(R (R (R Z5599 u32 32) u102 102) u107 107),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨Z2613,(R Z7014 u52 52),Z2613,Z2613⟩,⟨Z3651,(R Z7813 u52 52),Z3651,Z3651⟩⟩,⟨⟨Z599,(R (R Z5030 u14 14) u114 114),Z599,Z599⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5685 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2836,Z7169,Z2836,Z2836⟩,Z3835⟩,⟨⟨(R u65 Z853 65),(R Z5153 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5861 u114 114),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7436,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4432 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4837 u32 32) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1210,(R (R Z5302 u22 22) u114 114),Z1210,Z1210⟩,⟨(R u126 Z2393 126),Z6614,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3425,(R (R Z7695 u28 28) u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4935 u14 14) u22 22),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u95 Z1597 95),(R (R Z5620 u32 32) u107 107),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨Z2649,(R Z7051 u52 52),Z2649,Z2649⟩,⟨Z3707,(R Z7844 u52 52),Z3707,Z3707⟩⟩,⟨⟨Z693,(R (R (R Z5060 u22 22) u32 32) u84 84),Z693,Z693⟩,⟨Z1893,(R Z5714 u102 102),Z1893,Z1893⟩,⟨Z2865,Z7223,Z2865,Z2865⟩,Z3880⟩,⟨⟨Z926,(R (R Z5180 u84 84) u114 114),Z926,Z926⟩,⟨(R (R Z2157 u46 46) u58 58),Z6078,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),(R Z7472 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4745 u14 14) u76 76) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z5239 u22 22) u32 32),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2204,(R Z6254 u28 28),Z2204,Z2204⟩,⟨Z3211,Z7542,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z304 7),(R Z4867 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5453 u100 100),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u112 Z2491 112),Z6890,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3517,(R Z7749 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4990 u14 14) u32 32),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R Z5649 u32 32),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,(R Z7108 u28 28),Z2735,Z2735⟩,Z3754⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z5117 u32 32) u84 84),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1977,(R Z5777 u114 114),Z1977,Z1977⟩,⟨Z2914,(R Z7276 u52 52),Z2914,Z2914⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4769 u22 22) u76 76),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1118,(R (R Z5257 u22 22) u100 100),Z1118,Z1118⟩,⟨(R Z2264 u48 48),Z6418,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3328,(R Z7589 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z327 71),(R Z4899 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u95 Z1379 95),Z5507,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u121 Z2544 121),Z6951,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3575,Z7798,Z3575,Z3575⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5011 u14 14) u102 102),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z5669 u100 100),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R Z2770 u125 125),Z7149,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3805⟩,⟨⟨Z811,(R (R Z5136 u84 84) u100 100),Z811,Z811⟩,⟨(R u71 Z2018 71),(R Z5816 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7381 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4810 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5277 u22 22) u107 107),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2336,(R Z6526 u52 52),Z2336,Z2336⟩,⟨Z3378,Z7623,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4919 u14 14) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 (R u93 Z1582 93) 95),(R (R Z5605 u32 32) u102 102),(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨Z2632,Z7027,Z2632,Z2632⟩,⟨Z3663,Z7818,Z3663,Z3663⟩⟩,⟨⟨Z629,(R (R Z5043 u14 14) u114 114),Z629,Z629⟩,⟨(R u4 Z1822 4),(R (R Z5695 u100 100) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2850,(R Z7192 u28 28),Z2850,Z2850⟩,Z3841⟩,⟨⟨(R u26 Z873 26),(R (R Z5157 u84 84) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u57 Z2095 57),Z5868,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z7447 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4841 u76 76) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1223,(R Z5310 u22 22),Z1223,Z1223⟩,⟨(R Z2422 u48 48),Z6638,(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3441,Z7709,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4955 u14 14) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1638 95),(R (R Z5624 u32 32) u107 107),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2658,Z7075,Z2658,Z2658⟩,Z3713⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5064 u22 22) u84 84) u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1908,(R (R Z5723 u102 102) u107 107),Z1908,Z1908⟩,⟨Z2872,(R Z7249 u28 28),Z2872,Z2872⟩,Z3884⟩,⟨⟨(R Z941 u3 3),(R Z5189 u84 84),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6098,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7497,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4631⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4704,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z5212 u22 22),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2177,Z6142,Z2177,Z2177⟩,⟨Z3106,Z7515,Z3106,Z3106⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4849 u76 76) u102 102),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1231 u84 84),(R (R Z5437 u32 32) u114 114),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u112 Z2430 112),Z6674,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3469,Z7719,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z428 65),(R Z4964 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1663 1),(R Z5631 u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z7084,Z2663,Z2663⟩,Z3725⟩,⟨⟨(R u7 Z714 7),(R (R Z5071 u22 22) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1922 u102 102),(R (R Z5742 u102 102) u114 114),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2877,(R Z7254 u28 28),Z2877,Z2877⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4750 u14 14) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1056,(R (R Z5245 u22 22) u32 32),Z1056,Z1056⟩,⟨Z2242,Z6350,Z2242,Z2242⟩,⟨(R u95 Z3255 95),Z7553,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4873 u76 76) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,(R Z5478 u107 107),Z1341,Z1341⟩,⟨(R (R u112 Z2503 112) u128 128),Z6896,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3545,(R Z7755 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4997 u14 14) u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1723,(R (R (R Z5657 u100 100) u102 102) u114 114),Z1723,Z1723⟩,⟨(R Z2745 u61 61),(R Z7129 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3776⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z5123 u32 32) u84 84),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u7 Z1990 7),Z5788,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2925 u128 128),Z7289,(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R (R Z4074 u14 14) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4775 u22 22) u76 76) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1127 u94 94),(R (R Z5263 u22 22) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2306,Z6438,Z2306,Z2306⟩,⟨Z3341,(R Z7594 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4906 u14 14) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5592 u32 32) u100 100) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2556 u114 114),(R Z6993 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3633,Z7804,Z3633,Z3633⟩⟩,⟨⟨(R u4 Z548 4),(R Z5019 u14 14),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1788 u3 3),(R (R Z5675 u100 100) u107 107),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R Z2821 u102 102) u114 114),(R Z7156 u52 52),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,Z3824⟩,⟨⟨(R u1 Z827 1),(R (R Z5144 u84 84) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2030,Z5833,Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z7404,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4246 u22 22)⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (R (R Z4829 u32 32) u76 76) u107 107),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5284 u22 22) u107 107),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2346 u125 125),(R Z6554 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,Z7668,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4926 u14 14) u22 22) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u95 Z1588 95),(R (R Z5611 u32 32) u114 114),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2642,Z7041,Z2642,Z2642⟩,⟨Z3675,Z7826,Z3675,Z3675⟩⟩,⟨⟨Z647,(R Z5051 u14 14),Z647,Z647⟩,⟨(R u4 Z1831 4),(R Z5702 u100 100),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2856,Z7204,Z2856,Z2856⟩,Z3861⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5163 u84 84) u107 107),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u121 Z2126 121),Z6038,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3031 57),Z7461,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4504 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4736 u14 14) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,(R Z5219 u22 22),Z969,Z969⟩,⟨Z2186,Z6182,Z2186,Z2186⟩,⟨(R Z3119 u128 128),(R Z7524 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z287,(R (R Z4857 u76 76) u102 102),Z287,Z287⟩,⟨Z1235,(R Z5444 u100 100),Z1235,Z1235⟩,⟨(R Z2453 u107 107),(R Z6710 u52 52),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3475,(R Z7742 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z440,(R (R (R Z4982 u14 14) u32 32) u107 107),Z440,Z440⟩,⟨(R u65 Z1689 65),(R (R Z5641 u32 32) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7096,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3735⟩,⟨⟨(R u71 Z733 71),(R Z5092 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1931,(R Z5756 u107 107),Z1931,Z1931⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7267,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,(R (R (R Z5249 u22 22) u100 100) u107 107),Z1103,Z1103⟩,⟨Z2250,Z6374,Z2250,Z2250⟩,⟨Z3317,(R Z7566 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z319 71),(R Z4879 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u95 Z1368 95),(R Z5497 u114 114),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2507,Z6900,Z2507,Z2507⟩,⟨Z3563,(R (R Z7761 u28 28) u52 52),Z3563,Z3563⟩⟩,⟨⟨Z500,(R (R Z5001 u14 14) u100 100),Z500,Z500⟩,⟨Z1734,(R (R Z5661 u100 100) u102 102),Z1734,Z1734⟩,⟨Z2757,(R Z7134 u28 28),Z2757,Z2757⟩,Z3783⟩,⟨⟨(R u112 Z788 112),(R (R (R Z5127 u84 84) u100 100) u102 102),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u7 Z1996 7),(R Z5795 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2930 u128 128),(R Z7355 u28 28),(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4780 u22 22) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R (R Z5268 u22 22) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6462,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,Z7607,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4911 u14 14) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5596 u32 32) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6999 u28 28) u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3645,(R Z7810 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5025 u14 14) u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5679 u100 100) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2830,(R Z7165 u52 52),Z2830,Z2830⟩,Z3829⟩,⟨⟨(R u65 Z847 65),(R (R Z5148 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2055 u48 48),(R Z5855 u114 114),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2962 121),Z7416,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R (R Z4834 u32 32) u76 76),(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5291 u22 22),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u126 Z2384 126),Z6602,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,(R Z7689 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z387,(R (R (R Z4931 u14 14) u22 22) u114 114),Z387,Z387⟩,⟨(R u95 (R u93 Z1592 93) 95),(R Z5615 u32 32),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨Z2646,Z7047,Z2646,Z2646⟩,⟨Z3691,(R Z7832 u52 52),Z3691,Z3691⟩⟩,⟨⟨Z683,(R Z5055 u14 14),Z683,Z683⟩,⟨Z1871,(R Z5706 u100 100),Z1871,Z1871⟩,⟨Z2862,Z7216,Z2862,Z2862⟩,Z3866⟩,⟨⟨Z917,(R Z5170 u84 84),Z917,Z917⟩,⟨Z2138,(R Z6062 u28 28),Z2138,Z2138⟩,⟨(R u121 Z3045 121),(R Z7466 u52 52),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4548 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4741 u14 14) u76 76),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1023,(R (R (R Z5236 u22 22) u32 32) u102 102),Z1023,Z1023⟩,⟨Z2196,Z6206,Z2196,Z2196⟩,⟨(R u126 Z3205 126),(R Z7530 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4862 u76 76) u114 114),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u121 Z1277 121),(R Z5450 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2485 112),Z6887,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3503,(R (R Z7746 u28 28) u52 52),Z3503,Z3503⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4987 u14 14) u32 32),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1698 65),(R Z5645 u32 32),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7102,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3750⟩,⟨⟨(R u71 Z742 71),(R Z5100 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1947 u54 54),Z5766,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2907,Z7273,Z2907,Z2907⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4765 u76 76) u84 84),Z35,Z35⟩,⟨Z1112,(R (R Z5254 u22 22) u100 100),Z1112,Z1112⟩,⟨Z2257,Z6402,Z2257,Z2257⟩,⟨Z3322,Z7581,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4892 u76 76) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u95 Z1373 95),Z5504,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u57 Z2521 57),Z6938,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3570,(R (R Z7766 u28 28) u52 52),Z3570,Z3570⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z5007 u14 14) u102 102),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z5666 u100 100) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R Z2766 u125 125),Z7146,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3789⟩,⟨⟨(R u112 Z800 112),(R (R (R Z5132 u84 84) u100 100) u114 114),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u71 Z2012 71),(R Z5807 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),(R Z7375 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4804 u76 76) u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u7 Z1148 7),(R Z5273 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2330,Z6506,Z2330,Z2330⟩,⟨Z3373,Z7613,Z3373,Z3373⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4916 u14 14) u84 84),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5600 u32 32) u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2625,Z7017,Z2625,Z2625⟩,⟨Z3656,Z7814,Z3656,Z3656⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5032 u14 14),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1817 u107 107),(R Z5686 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2838,(R Z7170 u52 52),Z2838,Z2838⟩,Z3837⟩,⟨⟨(R u65 Z856 65),(R Z5154 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2083,(R Z5862 u114 114),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7437,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4451 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1212,(R Z5305 u22 22),Z1212,Z1212⟩,⟨Z2401,(R Z6622 u52 52),Z2401,Z2401⟩,⟨Z3427,Z7705,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4936 u14 14) u22 22),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u95 Z1598 95),(R (R Z5621 u32 32) u107 107),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨Z2651,Z7052,Z2651,Z2651⟩,⟨Z3708,(R Z7846 u52 52),Z3708,Z3708⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5061 u22 22) u84 84) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1894,(R Z5715 u102 102),Z1894,Z1894⟩,⟨Z2866,Z7234,Z2866,Z2866⟩,Z3881⟩,⟨⟨Z935,(R (R Z5182 u84 84) u114 114),Z935,Z935⟩,⟨(R (R Z2159 u46 46) u58 58),Z6082,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3057 121),(R Z7491 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4746 u14 14) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1049 u29 29),(R (R (R Z5241 u22 22) u32 32) u114 114),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2207,Z6294,Z2207,Z2207⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7544 u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4868 u76 76) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5462 u102 102),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R u112 Z2493 112),(R Z6891 u28 28),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3519,(R Z7750 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4991 u14 14) u100 100) u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1704 65),(R Z5650 u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7114,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3756⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5118 u32 32) u84 84) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1981 7),(R Z5778 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2916,Z7278,Z2916,Z2916⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1121,(R (R Z5258 u22 22) u102 102),Z1121,Z1121⟩,⟨(R Z2267 u48 48),Z6422,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3333,(R Z7590 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z328 71),(R Z4900 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u95 Z1386 95),(R (R (R Z5587 u32 32) u100 100) u102 102),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u121 Z2547 121),(R Z6961 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,Z7799,Z3579,Z3579⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5015 u14 14) u114 114),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1765,(R Z5670 u100 100),Z1765,Z1765⟩,⟨(R Z2771 u125 125),(R Z7150 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3806⟩,⟨⟨(R u1 Z814 1),(R (R Z5137 u84 84) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2019 71),(R Z5824 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),Z7388,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4206 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4811 u76 76),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u71 Z1165 71),(R (R (R Z5279 u22 22) u107 107) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2339,(R Z6538 u28 28),Z2339,Z2339⟩,⟨Z3380,Z7629,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4920 u14 14) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u95 (R u93 Z1583 93) 95),(R (R Z5606 u32 32) u102 102),(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R Z2634 u52 52),Z7033,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3668,(R Z7821 u52 52),Z3668,Z3668⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z5044 u14 14) u114 114),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1823,(R (R Z5696 u100 100) u114 114),Z1823,Z1823⟩,⟨Z2851,Z7195,Z2851,Z2851⟩,Z3854⟩,⟨⟨(R u26 Z879 26),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u57 Z2099 57),Z5869,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3021 57),(R Z7448 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4480 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1224,(R Z5312 u22 22),Z1224,Z1224⟩,⟨(R Z2423 u48 48),Z6642,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3443,(R Z7710 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z421 65),(R Z4956 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1640 95),(R (R Z5626 u32 32) u114 114),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2659,Z7077,Z2659,Z2659⟩,Z3715⟩,⟨⟨(R Z704 u94 94),(R (R Z5065 u22 22) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1914,(R Z5730 u102 102),Z1914,Z1914⟩,⟨Z2873,(R Z7250 u28 28),Z2873,Z2873⟩,Z3885⟩,⟨⟨(R Z942 u3 3),(R Z5190 u84 84),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z2164,Z6118,Z2164,Z2164⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7499 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4675 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4707,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z5214 u22 22),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2180,Z6150,Z2180,Z2180⟩,⟨Z3107,Z7518,Z3107,Z3107⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4850 u76 76) u102 102) u107 107),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1232,(R Z5439 u32 32),Z1232,Z1232⟩,⟨(R u112 Z2431 112),(R Z6682 u52 52),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3470,Z7723,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4979 u14 14) u32 32) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1666 1),(R (R Z5638 u32 32) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2664,(R Z7085 u28 28),Z2664,Z2664⟩,Z3729⟩,⟨⟨(R u7 Z716 7),(R (R Z5072 u22 22) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1923,(R Z5748 u102 102),Z1923,Z1923⟩,⟨Z2878,(R (R Z7255 u28 28) u52 52),Z2878,Z2878⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1058 93),(R (R Z5246 u22 22) u32 32),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2244,Z6358,Z2244,Z2244⟩,⟨(R u95 Z3256 95),Z7557,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4874 u76 76) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5479 u107 107),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R u112 Z2504 112) u128 128),Z6897,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,⟨Z3546,(R (R Z7757 u28 28) u52 52),Z3546,Z3546⟩⟩,⟨⟨Z493,(R (R Z4998 u14 14) u100 100),Z493,Z493⟩,⟨Z1724,(R (R Z5658 u100 100) u102 102),Z1724,Z1724⟩,⟨Z2746,(R Z7130 u28 28),Z2746,Z2746⟩,Z3778⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R (R Z5124 u32 32) u84 84),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R u7 Z1992 7),(R Z5791 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2926 u128 128),Z7316,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R Z4082 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4776 u22 22) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1128 u94 94),(R (R Z5264 u22 22) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2310,(R Z6442 u52 52),Z2310,Z2310⟩,⟨Z3351,(R (R Z7595 u28 28) u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5593 u32 32) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2570,(R Z6994 u28 28),Z2570,Z2570⟩,⟨Z3635,(R Z7806 u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u4 Z551 4),(R Z5020 u14 14),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1789 u3 3),(R (R Z5676 u100 100) u107 107),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2825,Z7158,Z2825,Z2825⟩,Z3825⟩,⟨⟨(R u65 Z840 65),(R (R Z5145 u84 84) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2042,Z5835,Z2042,Z2042⟩,⟨(R u121 Z2956 121),(R Z7409 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R Z4830 u32 32) u76 76),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u71 Z1174 71),(R (R Z5286 u22 22) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2347 u125 125),(R Z6558 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,(R Z7671 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4927 u14 14) u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u95 Z1589 95),(R Z5612 u32 32),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2643,(R Z7043 u28 28),Z2643,Z2643⟩,⟨Z3677,Z7827,Z3677,Z3677⟩⟩,⟨⟨Z679,(R Z5052 u14 14),Z679,Z679⟩,⟨(R u4 Z1833 4),(R Z5703 u100 100),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2857,(R Z7205 u28 28),Z2857,Z2857⟩,Z3862⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5164 u84 84) u107 107),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u121 Z2128 121),Z6042,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),Z7463,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4738 u14 14) u32 32) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R Z5220 u22 22),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2187,Z6190,Z2187,Z2187⟩,⟨(R Z3120 u128 128),(R Z7526 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z290,(R (R Z4858 u76 76) u102 102),Z290,Z290⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5445 u100 100) u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u112 Z2481 112),Z6884,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3498,(R Z7743 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4983 u14 14) u32 32),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u65 Z1692 65),(R (R Z5642 u32 32) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2714 u84 84) u114 114),(R Z7097 u28 28),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,Z3737⟩,⟨⟨(R u71 Z736 71),(R Z5094 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1937,(R Z5757 u107 107),Z1937,Z1937⟩,⟨(R (R Z2901 u52 52) u54 54),Z7268,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩,(R (R Z3998 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R (R Z5250 u22 22) u100 100),Z1105,Z1105⟩,⟨Z2251,Z6382,Z2251,Z2251⟩,⟨Z3318,(R Z7568 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z320 71),(R Z4881 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,(R Z5498 u114 114),Z1369,Z1369⟩,⟨(R u57 Z2509 57),Z6909,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z7763 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z503,(R (R Z5002 u14 14) u102 102),Z503,Z503⟩,⟨Z1735,(R (R Z5662 u100 100) u102 102),Z1735,Z1735⟩,⟨Z2758,(R (R Z7135 u28 28) u52 52),Z2758,Z2758⟩,Z3784⟩,⟨⟨(R u112 Z794 112),(R (R Z5128 u84 84) u100 100),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u7 Z1997 7),(R (R Z5802 u107 107) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R Z7357 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4782 u22 22) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R Z5269 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6474,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,Z7608,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u95 (R u93 Z1484 93) 95),(R (R Z5597 u32 32) u100 100),(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7009,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3647,Z7811,Z3647,Z3647⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5027 u14 14) u107 107),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1814 u100 100),(R (R Z5681 u100 100) u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2832,Z7166,Z2832,Z2832⟩,Z3830⟩,⟨⟨(R u65 Z849 65),(R Z5149 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u112 Z2064 112),(R Z5858 u114 114),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2963 121),Z7418,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4360⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R (R Z4835 u32 32) u76 76),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R Z1205 u22 22),(R (R Z5298 u22 22) u114 114),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6606,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3415,(R Z7690 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4932 u14 14) u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 (R u93 Z1594 93) 95),(R Z5616 u32 32),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨Z2647,Z7048,Z2647,Z2647⟩,⟨Z3692,(R Z7835 u52 52),Z3692,Z3692⟩⟩,⟨⟨Z689,(R Z5056 u14 14),Z689,Z689⟩,⟨Z1876,(R Z5707 u100 100),Z1876,Z1876⟩,⟨Z2863,(R Z7217 u28 28),Z2863,Z2863⟩,Z3868⟩,⟨⟨Z919,(R Z5171 u84 84),Z919,Z919⟩,⟨Z2145,Z6070,Z2145,Z2145⟩,⟨(R u121 Z3046 121),Z7469,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4742 u14 14) u76 76) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5237 u22 22) u32 32),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2198,Z6214,Z2198,Z2198⟩,⟨(R u126 Z3207 126),Z7539,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4864 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5451 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u112 Z2487 112),Z6888,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3505,(R Z7747 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z473,(R (R Z4988 u14 14) u32 32),Z473,Z473⟩,⟨(R u65 Z1700 65),(R Z5646 u32 32),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z7103,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,Z3752⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R (R Z5115 u32 32) u84 84) u100 100),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5767,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2910,Z7274,Z2910,Z2910⟩,(R (R Z4026 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4766 u76 76) u84 84),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1114,(R (R Z5255 u22 22) u100 100),Z1114,Z1114⟩,⟨Z2258,Z6406,Z2258,Z2258⟩,⟨Z3323,Z7584,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4893 u76 76) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1375,Z5505,Z1375,Z1375⟩,⟨(R u57 Z2522 57),Z6939,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3572,(R (R Z7768 u28 28) u52 52),Z3572,Z3572⟩⟩,⟨⟨(R Z518 u3 3),(R (R Z5008 u14 14) u102 102),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5667 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2767 u125 125),Z7147,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3801⟩,⟨⟨(R u112 Z804 112),(R (R Z5134 u84 84) u100 100),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u71 Z2013 71),(R Z5812 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),Z7378,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4805 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5275 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2332,Z6514,Z2332,Z2332⟩,⟨Z3375,Z7614,Z3375,Z3375⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4917 u14 14) u84 84),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u95 (R u93 Z1580 93) 95),(R (R (R Z5602 u32 32) u102 102) u114 114),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨Z2626,Z7018,Z2626,Z2626⟩,⟨Z3658,(R Z7815 u52 52),Z3658,Z3658⟩⟩,⟨⟨(R Z625 u29 29),(R Z5034 u14 14),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1819,(R (R Z5693 u100 100) u114 114),Z1819,Z1819⟩,⟨Z2847,(R Z7172 u52 52),Z2847,Z2847⟩,Z3839⟩,⟨⟨Z859,(R Z5155 u84 84),Z859,Z859⟩,⟨(R u57 Z2086 57),Z5864,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,(R Z7445 u28 28),Z3018,Z3018⟩,(R Z4464 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4839 u76 76) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1217,(R Z5308 u22 22),Z1217,Z1217⟩,⟨Z2413,Z6626,Z2413,Z2413⟩,⟨Z3428,Z7707,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4953 u14 14) u32 32),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1604 95),(R (R Z5622 u32 32) u107 107),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨Z2655,(R Z7072 u28 28),Z2655,Z2655⟩,⟨Z3710,(R Z7849 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5062 u22 22) u84 84) u102 102),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1895,(R Z5716 u102 102),Z1895,Z1895⟩,⟨Z2868,Z7241,Z2868,Z2868⟩,Z3882⟩,⟨⟨(R Z938 u3 3),(R Z5185 u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R Z2160 u58 58),Z6090,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3059 121),Z7493,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4747 u14 14) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1051 93),(R (R Z5242 u22 22) u32 32),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2209,(R Z6310 u28 28),Z2209,Z2209⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7547,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4870 u76 76) u107 107) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u26 Z1296 26),Z5469,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u112 Z2495 112),Z6893,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3521,(R Z7751 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4992 u14 14) u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1706,(R Z5652 u32 32),Z1706,Z1706⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7118 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3757⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z5119 u32 32) u84 84),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u7 Z1984 7),Z5784,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2917,Z7279,Z2917,Z2917⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4772 u22 22) u76 76) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1123 u94 94),(R (R (R Z5259 u22 22) u102 102) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u112 Z2280 112),Z6426,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3335,(R Z7591 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z329 71),(R Z4901 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1391,(R (R Z5588 u32 32) u100 100),Z1391,Z1391⟩,⟨(R u121 Z2548 121),(R Z6969 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,Z7800,Z3613,Z3613⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5016 u14 14),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1770,(R Z5671 u100 100),Z1770,Z1770⟩,⟨(R u126 Z2800 126),Z7153,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3808⟩,⟨⟨(R u1 Z817 1),(R (R Z5138 u84 84) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2021 71),(R Z5825 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2951 121),(R Z7390 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4208 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4826 u32 32) u76 76) u100 100),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u71 Z1167 71),(R (R Z5280 u22 22) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2342 u125 125),(R Z6542 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,(R Z7648 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4922 u14 14) u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u95 Z1584 95),(R (R Z5607 u32 32) u102 102),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R Z2635 u52 52),Z7038,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3670,Z7823,Z3670,Z3670⟩⟩,⟨⟨Z632,(R (R Z5045 u14 14) u114 114),Z632,Z632⟩,⟨(R u4 Z1825 4),(R (R Z5697 u100 100) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2852,Z7198,Z2852,Z2852⟩,Z3858⟩,⟨⟨(R u26 Z884 26),(R (R Z5160 u84 84) u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u121 Z2115 121),Z5871,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),(R Z7449 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4492 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4845 u76 76) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1228,(R (R Z5431 u32 32) u100 100),Z1228,Z1228⟩,⟨(R Z2425 u48 48),(R Z6646 u52 52),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3445,Z7713,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4957 u14 14) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1649,(R Z5628 u32 32),Z1649,Z1649⟩,⟨Z2660,Z7078,Z2660,Z2660⟩,Z3716⟩,⟨⟨Z705,(R (R (R Z5067 u22 22) u84 84) u114 114),Z705,Z705⟩,⟨(R Z1919 u102 102),(R (R Z5739 u102 102) u114 114),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2874,(R Z7251 u28 28),Z2874,Z2874⟩,(R Z3895 u76 76)⟩,⟨⟨(R Z943 u3 3),(R (R Z5209 u22 22) u32 32),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2171,Z6126,Z2171,Z2171⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7508,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4695⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31053 ok31053)
