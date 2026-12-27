import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s21743 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 138001058463756) (lf 548869) (lf 548869)) (node (lf 12819226791) (lf 999876089398607884) (lf 12819226791) (lf 12819226791)) (lf 5973401685) (lf 3473755)) (node (node (lf 139273) (lf 1130507970812559392) (lf 139273) (lf 139273)) (node (lf 106115691372703) (lf 7969930269934786052116) (lf 106115691372703) (lf 106115691372703)) (lf 6913040483) (lf 105563585773596)) (node (node (lf 15944730714125) (lf 1130514569895690302) (lf 15944730714125) (lf 15944730714125)) (node (lf 1712327) (lf 8191264183819008819232) (lf 1712327) (lf 1712327)) (lf 132507124990160) (lf 125358687682646)) (node (node (lf 6778363941) (lf 972852292208476168) (lf 6778363941) (lf 6778363941)) (lf 8781650092566125297862) (lf 3178765) (lf 123159530176596))) (node (node (node (lf 2483134469) (lf 1130494775867523092) (lf 2483134469) (lf 2483134469)) (node (lf 12282388627) (lf 7969759128750899150860) (lf 12282388627) (lf 12282388627)) (lf 16711885013) (lf 3457383)) (node (node (lf 10403094675) (lf 1130511269615927332) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 101166210138134) (lf 4765294659) (lf 4765294659)) (lf 15906676901) (lf 7084387488397454164012)) (node (node (lf 1302559) (lf 1103500669249847366) (lf 1302559) (lf 1302559)) (node (lf 647243) (lf 891813892429758502) (lf 647243) (lf 647243)) (lf 2056403) (lf 2031736)) (node (node (lf 319525) (lf 7305649318299359805448) (lf 319525) (lf 319525)) (lf 14027432081) (lf 3522841) (lf 131956697071716))) (node (node (node (lf 9664798852) (lf 137999849668630) (lf 9664798852) (lf 9664798852)) (node (lf 12886417590) (lf 6125012668180596998164) (lf 12886417590) (lf 12886417590)) (lf 6510338079) (lf 3252619)) (node (node (lf 5838659603) (lf 1103490771497566246) (lf 5838659603) (lf 5838659603)) (node (lf 55531042086981) (lf 999906875724562454) (lf 55531042086981) (lf 55531042086981)) (lf 1974503) (lf 1490998)) (node (node (lf 14966841503) (lf 1130534363252768862) (lf 14966841503) (lf 14966841503)) (node (lf 112713566560397) (lf 936856486981271620) (lf 112713566560397) (lf 112713566560397)) (lf 16712130775) (lf 8486367067296275890234)) (node (node (lf 1417261) (lf 7674728314962298044424) (lf 1417261) (lf 1417261)) (lf 963886882651390098) (lf 3211583) (lf 1130494775062216712))) (node (node (node (lf 918828892453732493) (lf 1130491477735243802) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 532539) (lf 828753600833699860) (lf 532539) (lf 532539)) (lf 1585320401457315920) (lf 100066027552796)) (node (node (lf 1269787) (lf 1130522265135022122) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 7231862355198526914592) (lf 125907840311429) (lf 125907840311429)) (lf 15906480301) (lf 1572928)) (node (node (lf 1008911880453062800) (lf 828743704423596040) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5302214727) (lf 8781560015069509140550) (lf 5302214727) (lf 5302214727)) (lf 2056413) (lf 123158187999296)) (node (node (lf 1062944631225090188) (lf 7010429357724455305228) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 52232775721031) (lf 3178833) (lf 1130522262853320712)))) (node (node (node (node (lf 1204357) (lf 1130514566540247052) (lf 1204357) (lf 1204357)) (node (lf 385069) (lf 7969687071156861091852) (lf 385069) (lf 385069)) (lf 66526963769429) (lf 3408225)) (node (node (lf 663569) (lf 1130522264463933472) (lf 663569) (lf 663569)) (node (lf 864796144299327646) (lf 855768595756695574) (lf 864796144299327646) (lf 864796144299327646)) (lf 6913024035) (lf 131951865233436)) (node (node (lf 88521223397525) (lf 1130522266477199422) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630345) (lf 7969741127546529169444) (lf 1630345) (lf 1630345)) (lf 679987) (lf 1753174)) (node (node (lf 125355869642914) (lf 7305604282303086018568) (lf 125355869642914) (lf 125355869642914)) (lf 62128917192721) (lf 3326221) (lf 136353669906516))) (node (node (node (lf 9463472261) (lf 1130507970007253012) (lf 9463472261) (lf 9463472261)) (node (lf 34638307581975) (lf 8191246158425383026700) (lf 34638307581975) (lf 34638307581975)) (lf 190221820510282) (lf 3457387)) (node (node (lf 945853788618653843) (lf 1103496268921569316) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 13624713411) (lf 972868784883023894) (lf 13624713411) (lf 13624713411)) (lf 61029808136231) (lf 8265006130714777223212)) (node (node (lf 6375612447) (lf 1130517869235929162) (lf 6375612447) (lf 6375612447)) (node (lf 113263389532354) (lf 999900283486847014) (lf 113263389532354) (lf 113263389532354)) (lf 1728691) (lf 105565330604086)) (node (node (lf 162730271342600) (lf 8191093033839028895752) (lf 162730271342600) (lf 162730271342600)) (lf 16175079633) (lf 3244321) (lf 1103458883646619656))) (node (node (node (lf 9887797121270329483268) (lf 134702925594646) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 136352328261814) (lf 7969687075554907602964) (lf 136352328261814) (lf 136352328261814)) (lf 123710025162911) (lf 3449251)) (node (node (lf 2214780949) (lf 1130517866820010022) (lf 2214780949) (lf 2214780949)) (node (lf 15369543875) (lf 999917870841004054) (lf 15369543875) (lf 15369543875)) (lf 2040049) (lf 117660227125306)) (node (node (lf 87046201075363972919820304) (lf 6272523563778688778248) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 130306155323533) (lf 972891881070067792) (lf 130306155323533) (lf 130306155323533)) (lf 16577650871) (lf 123157785346106)) (node (node (lf 3020251173) (lf 7969903241739952013320) (lf 3020251173) (lf 3020251173)) (lf 1531272257522515988) (lf 3547567) (lf 138001058430984))) (node (node (node (lf 1433745) (lf 138001058578458) (lf 1433745) (lf 1433745)) (node (lf 532509) (lf 7969741118750436147220) (lf 532509) (lf 532509)) (lf 123710025212065) (lf 116558702215196)) (node (node (lf 10404224882845128286226) (lf 134703329247300) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1468220762757849154) (lf 7231871362397781671968) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 7584211023) (lf 125358016593996)) (node (node (lf 2886000675) (lf 7969660047360073564168) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 8191327260602071187536) (lf 7449731143) (lf 7449731143)) (lf 137455329968348) (lf 136352327729216)) (node (node (lf 385063) (lf 7674512144379207122956) (lf 385063) (lf 385063)) (lf 103367511432038939215151126) (lf 3375445) (lf 1130534357481406472)))) (node (node (node (node (lf 1597587) (lf 1130534357749841932) (lf 1597587) (lf 1597587)) (node (lf 925761) (lf 7453205258689818394636) (lf 925761) (lf 925761)) (lf 123709622509781) (lf 3375461)) (node (node (lf 10805715081) (lf 1130494776941264932) (lf 10805715081) (lf 10805715081)) (node (lf 1581121) (lf 101165807435798) (lf 1581121) (lf 1581121)) (lf 15504007363) (lf 112161729380396)) (node (node (lf 121506572230805) (lf 1130512371275055172) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613961) (lf 7969876235535350530084) (lf 1613961) (lf 1613961)) (lf 2007267) (lf 1835104)) (node (node (lf 6912663591) (lf 828750301493461000) (lf 6912663591) (lf 6912663591)) (lf 12396716473473078771728) (lf 3260687) (lf 126458199326806))) (node (node (node (lf 10000375941) (lf 1103500665894404116) (lf 10000375941) (lf 10000375941)) (node (lf 135802102669479) (lf 738671705165316116) (lf 135802102669479) (lf 135802102669479)) (lf 15101305045) (lf 3285391)) (node (node (lf 117108525670547) (lf 1130525563267301412) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161600707) (lf 111063023042582) (lf 14161600707) (lf 14161600707)) (lf 15504007335) (lf 117659287601196)) (node (node (lf 4228112407) (lf 1130534361910591562) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 8191264187117543702566) (lf 1679437) (lf 1679437)) (lf 2007253) (lf 117659958689846)) (node (node (lf 102816082665643) (lf 8781397851398063046664) (lf 102816082665643) (lf 102816082665643)) (lf 5839167571) (lf 3408169) (lf 134699301388296))) (node (node (node (lf 112711552868493) (lf 138002265882646) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228341787) (lf 7674566191972782178324) (lf 4228341787) (lf 4228341787)) (lf 123160269275294) (lf 3219847)) (node (node (lf 5972959255) (lf 1130525563401519142) (lf 5972959255) (lf 5972959255)) (node (lf 14295867589) (lf 7674566195271317061658) (lf 14295867589) (lf 14295867589)) (lf 199018987405354) (lf 136351925076026)) (node (node (lf 106113677893777) (lf 7969624018563054534664) (lf 106113677893777) (lf 106113677893777)) (node (lf 8707854109071898132620) (lf 8191246185913173721150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 25233924214) (lf 131953878499386)) (node (node (lf 3020201997) (lf 8781623031379431981064) (lf 3020201997) (lf 3020201997)) (lf 117112149942421) (lf 3342661) (lf 1130511267736879112))) (node (node (node (lf 1695919) (lf 1130514567479771162) (lf 1695919) (lf 1695919)) (node (lf 96111964126363120197550110) (lf 936849887495585812) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123709890961569) (lf 126454307012636)) (node (node (lf 837756402579759250) (lf 134704134553680) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14430036163) (lf 8191120068630932701216) (lf 14430036163) (lf 14430036163)) (lf 131957436235950) (lf 117661971955796)) (node (node (lf 15235063971) (lf 738665108095549448) (lf 15235063971) (lf 15235063971)) (lf 14966989007) (lf 3227907) (lf 136353133035596)) (node (node (lf 4228243499) (lf 720652908340887564) (lf 4228243499) (lf 4228243499)) (lf 999917878962176198) (lf 3490133) (lf 1130488178260787212)))) (node (node (node (node (lf 872488965) (lf 1130491477332590612) (lf 872488965) (lf 872488965)) (node (lf 3691405347) (lf 7969732107153134878732) (lf 3691405347) (lf 3691405347)) (lf 136904298930391) (lf 3506533)) (node (node (lf 1204243) (lf 138001058660388) (lf 1204243) (lf 1204243)) (node (lf 12953567416) (lf 747687700647411734) (lf 12953567416) (lf 12953567416)) (lf 195719848542276) (lf 126455380754476)) (node (node (lf 990879889489084564) (lf 1130534361507938372) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1777801) (lf 8781623046772594769956) (lf 1777801) (lf 1777801)) (lf 2023651) (lf 1867876)) (node (node (lf 126455515504802) (lf 6125057697579801018376) (lf 126455515504802) (lf 126455515504802)) (lf 15101206735) (lf 3227927) (lf 125359358771296))) (node (node (node (lf 13221666949) (lf 137999446966294) (lf 13221666949) (lf 13221666949)) (node (lf 1107986675685277862) (lf 855765297221779476) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 14832803997) (lf 3457393)) (node (node (lf 116558702747794) (lf 138001058676774) (lf 116558702747794) (lf 116558702747794)) (node (lf 8338874188302428700867) (lf 972881979022753814) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143297191) (lf 112162400469046)) (node (node (lf 12819112095) (lf 1103503968992739416) (lf 12819112095) (lf 12819112095)) (node (lf 44535388872717) (lf 8781623047872106397734) (lf 44535388872717) (lf 44535388872717)) (lf 7986798679) (lf 126456051843126)) (node (node (lf 95669055742114) (lf 972878683709308936) (lf 95669055742114) (lf 95669055742114)) (lf 14295916739) (lf 3244337) (lf 1130491476527284232))) (node (node (node (lf 112711552966797) (lf 138003205521430) (lf 112711552966797) (lf 112711552966797)) (node (lf 1126004372998078634) (lf 7231862348601457147924) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 53332690018385) (lf 6862963500321660567580)) (node (node (lf 5972860937) (lf 1130511270018580522) (lf 5972860937) (lf 5972860937)) (node (lf 14295801989) (lf 828753601236353050) (lf 14295801989) (lf 14295801989)) (lf 16175177933) (lf 123158187999296)) (node (node (lf 864779649745649808) (lf 5903624711100845686792) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5436465227) (lf 8191291225207982391364) (lf 5436465227) (lf 5436465227)) (lf 16711884985) (lf 9150539929242110165056)) (node (node (lf 130303739076749) (lf 6051198665889813790732) (lf 130303739076749) (lf 130303739076749)) (lf 9002984002601856041108) (lf 3260743) (lf 1130514566271811592))) (node (node (node (lf 2214731789) (lf 1130493677161185312) (lf 2214731789) (lf 2214731789)) (node (lf 106115691405495) (lf 7453367392674450538516) (lf 106115691405495) (lf 106115691405495)) (lf 1013431976714764448) (lf 7527091322972686172188)) (node (node (lf 102265185853586) (lf 138003608961118) (lf 102265185853586) (lf 102265185853586)) (node (lf 14027382981) (lf 7674728328156437577760) (lf 14027382981) (lf 14027382981)) (lf 1974385) (lf 131955623329876)) (node (node (lf 12013887651) (lf 855758700152012808) (lf 12013887651) (lf 12013887651)) (lf 16040714443) (lf 3350935) (lf 117661971955796)) (node (node (lf 7449600047) (lf 882782497342144524) (lf 7449600047) (lf 7449600047)) (lf 1108007568553951430) (lf 3424599) (lf 1103473177566429196))))) (node (node (node (node (node (lf 548883) (lf 1130507969470382092) (lf 548883) (lf 548883)) (node (lf 16040452263) (lf 7231817308207136849932) (lf 16040452263) (lf 16040452263)) (lf 66526963769431) (lf 3490139)) (node (node (lf 5435957257) (lf 1130512368859136032) (lf 5435957257) (lf 5435957257)) (node (lf 105015911309487) (lf 8191291198819703324692) (lf 105015911309487) (lf 105015911309487)) (lf 827491) (lf 8486421093999130017820)) (node (node (lf 1946378261) (lf 1103496270666399806) (lf 1946378261) (lf 1946378261)) (node (lf 14027382921) (lf 8191327234213792120864) (lf 14027382921) (lf 14027382921)) (lf 974947) (lf 126458199326806)) (node (node (lf 125905692565667) (lf 1071931485487022088) (lf 125905692565667) (lf 125905692565667)) (lf 1712209) (lf 3195149) (lf 126458065109076))) (node (node (node (lf 4630618117) (lf 1130496974890811412) (lf 4630618117) (lf 4630618117)) (node (lf 12550824099) (lf 882806691430170636) (lf 12550824099) (lf 12550824099)) (lf 16711950553) (lf 3359083)) (node (node (lf 12013707411) (lf 1103490771363348516) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 882796790993436694) (lf 5033730115) (lf 5033730115)) (lf 15369543845) (lf 7527109346167288709164)) (node (node (lf 2214846491) (lf 1130525565549002822) (lf 2214846491) (lf 2214846491)) (node (lf 614467) (lf 909828290939273254) (lf 614467) (lf 614467)) (lf 2056371) (lf 7084387493895012302902)) (node (node (lf 2617548809) (lf 7453223270889304653832) (lf 2617548809) (lf 2617548809)) (lf 132506252353741) (lf 3195163) (lf 136354743648356))) (node (node (node (lf 1155085) (lf 138000118136854) (lf 1155085) (lf 1155085)) (node (lf 136352328261814) (lf 7231817312605183361044) (lf 136352328261814) (lf 136352328261814)) (lf 53332690001951) (lf 3375481)) (node (node (lf 5838725143) (lf 1130512369261789222) (lf 5838725143) (lf 5838725143)) (node (lf 11953868503918561476612) (lf 936859778536783894) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 2040039) (lf 105565599039546)) (node (node (lf 1318945) (lf 5460866824533992112136) (lf 1318945) (lf 1318945)) (node (lf 121509793849485) (lf 972886383511928902) (lf 121509793849485) (lf 121509793849485)) (lf 16712130743) (lf 8855301948771138011194)) (node (node (lf 3020251173) (lf 8191237149027105013768) (lf 3020251173) (lf 3020251173)) (lf 1744981) (lf 3277119) (lf 1103475376321282056))) (node (node (node (lf 647185) (lf 1130493676758532122) (lf 647185) (lf 647185)) (node (lf 483373) (lf 7231871355800711905300) (lf 483373) (lf 483373)) (lf 1585320401457315872) (lf 102265050841116)) (node (node (lf 1946378259) (lf 1130525563669954602) (lf 1946378259) (lf 1946378259)) (node (lf 125908377182341) (lf 7674584212968361459744) (lf 125908377182341) (lf 125908377182341)) (lf 1080994217999302828) (lf 116561923440716)) (node (node (lf 1335331) (lf 7010429355525432049672) (lf 1335331) (lf 1335331)) (node (lf 6375989323) (lf 7969930297422576746566) (lf 6375989323) (lf 6375989323)) (lf 2007277) (lf 125357211287616)) (node (node (lf 129753983254668) (lf 7231790286609372577804) (lf 129753983254668) (lf 129753983254668)) (lf 52232775720983) (lf 3211601) (lf 1103503963624030216)))) (node (node (node (node (lf 1335429) (lf 1130517865075179532) (lf 1335429) (lf 1335429)) (node (lf 925743) (lf 6125039685380314759180) (lf 925743) (lf 925743)) (lf 6510288981) (lf 3440993)) (node (node (lf 9731940489) (lf 1130525562998865952) (lf 9731940489) (lf 9731940489)) (node (lf 864796144299262110) (lf 999883785980035094) (lf 864796144299262110) (lf 864796144299262110)) (lf 15504023779) (lf 100067101294636)) (node (node (lf 88521223397517) (lf 1130525565012131902) (lf 88521223397517) (lf 88521223397517)) (node (lf 1712325) (lf 7969759141945038684196) (lf 1712325) (lf 1712325)) (lf 1666396739890462770) (lf 125359358771296)) (node (node (lf 1026915284114751620) (lf 7969687068957837836296) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12396644407632502292496) (lf 3162383) (lf 9150593984532266614870))) (node (node (node (lf 10000343173) (lf 1130512368053829652) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503578646) (lf 7969903243938975268876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 190221820510234) (lf 3506539)) (node (node (lf 1220629) (lf 1130517866685792292) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 1071947978161569814) (lf 14161584323) (lf 14161584323)) (lf 13208400242012121219142) (lf 105564659515436)) (node (node (lf 2080595991) (lf 1103500669518282826) (lf 2080595991) (lf 2080595991)) (node (lf 13826097355) (lf 1071957877524906022) (lf 13826097355) (lf 13826097355)) (lf 9224480056518695862450) (lf 112162400469046)) (node (node (lf 1400875) (lf 828753600028393480) (lf 1400875) (lf 1400875)) (lf 15101206673) (lf 3277089) (lf 1130480481410842632))) (node (node (node (lf 9887797121271134814221) (lf 138001460477974) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 16644571321) (lf 828750302298767380) (lf 16644571321) (lf 16644571321)) (lf 123160269340878) (lf 3473785)) (node (node (lf 1543675913) (lf 1103500667102363686) (lf 1543675913) (lf 1543675913)) (node (lf 117111747289283) (lf 1071975465952673814) (lf 117111747289283) (lf 117111747289283)) (lf 136355549855972) (lf 125356808634426)) (node (node (lf 106113677910173) (lf 7231754255613330292744) (lf 106113677910173) (lf 106113677910173)) (node (lf 8707854109071898132676) (lf 999917876880851032) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1117028512710705334) (lf 125356808634426)) (node (node (lf 24741897609229) (lf 7969930263337716285448) (lf 24741897609229) (lf 24741897609229)) (lf 1531270608053633044) (lf 3178821) (lf 1103486371437723656))) (node (node (node (lf 1695889) (lf 1130507970409906202) (lf 1695889) (lf 1695889)) (node (lf 368669) (lf 8781397857995132813332) (lf 368669) (lf 368669)) (lf 123710025179345) (lf 117658213859356)) (node (node (lf 102815008792731) (lf 134703463465030) (lf 102815008792731) (lf 102815008792731)) (node (lf 1468229558850871362) (lf 7453232291282698944544) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 7584210991) (lf 126457528238156)) (node (node (lf 11208532131) (lf 8781316786604770230280) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 8781650092559614853200) (lf 7449862223) (lf 7449862223)) (lf 3162371) (lf 9150539935839179931724)) (node (node (lf 516143) (lf 7969660049559096819724) (lf 516143) (lf 516143)) (lf 122610110881991) (lf 3391829) (lf 1103463281961631756)))) (node (node (node (node (lf 1597603) (lf 134700106694676) (lf 1597603) (lf 1597603)) (node (lf 11216124835161132335120) (lf 7674566187574735667212) (lf 11216124835161132335120) (lf 11216124835161132335120)) (lf 14564384981) (lf 3391845)) (node (node (lf 14026940553) (lf 1103475378200330276) (lf 14026940553) (lf 14026940553)) (node (lf 532543) (lf 882793492458504214) (lf 532543) (lf 532543)) (lf 15504007331) (lf 116559775957036)) (node (node (lf 88521223348365) (lf 1103496271069052996) (lf 88521223348365) (lf 88521223348365)) (node (lf 1777873) (lf 7969885242734605287460) (lf 1777873) (lf 1777873)) (lf 2007251) (lf 126459138850916)) (node (node (lf 10847144912193109418018) (lf 7231844327605877866504) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 14027448525) (lf 3293455) (lf 9150666042126304673878))) (node (node (node (lf 11074117765) (lf 1130534358286712852) (lf 11074117765) (lf 11074117765)) (node (lf 855785096552530086) (lf 747678904554274836) (lf 855785096552530086) (lf 855785096552530086)) (lf 15101305037) (lf 3309935)) (node (node (lf 117108525670533) (lf 1103512761596231716) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235342531) (lf 118759604551702) (lf 15235342531) (lf 15235342531)) (lf 16040911047) (lf 126455380754476)) (node (node (lf 6375596055) (lf 1130525566220091472) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921925) (lf 7969930279830390702118) (lf 44535388921925) (lf 44535388921925)) (lf 8121147495) (lf 123157516910646)) (node (node (lf 102815948431523) (lf 7969759126551875895304) (lf 102815948431523) (lf 102815948431523)) (lf 696403) (lf 3195179) (lf 137997836271624))) (node (node (node (lf 95118293049477) (lf 134704133701654) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959775259) (lf 7969714097152671875092) (lf 3959775259) (lf 3959775259)) (lf 1008928926440472734) (lf 3416479)) (node (node (lf 5972877321) (lf 1130534359494672422) (lf 5972877321) (lf 5972877321)) (node (lf 15369609413) (lf 7969714100451206758426) (lf 15369609413) (lf 15369609413)) (lf 199018987208746) (lf 1523770)) (node (node (lf 123705863938193) (lf 8190984947447971807240) (lf 123705863938193) (lf 123705863938193)) (node (lf 8707854107422429315212) (lf 8191327250706466537534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 206716307161176) (lf 136351925076026)) (node (node (lf 95119232770189) (lf 666609712141336588) (lf 95119232770189) (lf 95119232770189)) (lf 119311307415701) (lf 3162439) (lf 1103490769484300296))) (node (node (node (lf 113261375897744) (lf 1130517866014703642) (lf 113261375897744) (lf 113261375897744)) (node (lf 11732417495893935505438) (lf 972878684514615316) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 123709890896033) (lf 131951865233436)) (node (node (lf 86871888846994) (lf 138002669437008) (lf 86871888846994) (lf 86871888846994)) (node (lf 14430101703) (lf 909828290536620064) (lf 14430101703) (lf 14430101703)) (lf 131957436039342) (lf 123159530176596)) (node (node (lf 11476983971) (lf 747672307484508168) (lf 11476983971) (lf 11476983971)) (lf 16040730831) (lf 3252619) (lf 8265105231896812109908)) (node (node (lf 7449468971) (lf 738667307118805004) (lf 7449468971) (lf 7449468971)) (lf 1108007568621101266) (lf 3539285) (lf 1130491476795719692)))) (node (node (node (node (lf 2483101701) (lf 1103472078591655956) (lf 2483101701) (lf 2483101701)) (node (lf 3691405331) (lf 828753600296828940) (lf 3691405331) (lf 3691405331)) (lf 16711885015) (lf 3359079)) (node (node (lf 1543675923) (lf 1103486373316771876) (lf 1543675923) (lf 1543675923)) (node (lf 12953567392) (lf 765702099425329174) (lf 12953567392) (lf 12953567392)) (lf 195719848542244) (lf 131952938975276)) (node (node (lf 990879889489084556) (lf 1130514570432561222) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 972891882010476680) (lf 828755801064947750) (lf 972891882010476680) (lf 972891882010476680)) (lf 2023635) (lf 131956831289446)) (node (node (lf 126456052375714) (lf 6272631650169745866760) (lf 126456052375714) (lf 126456052375714)) (lf 132506252353743) (lf 3277079) (lf 126458870415456))) (node (node (node (lf 13221798021) (lf 134701180551190) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974287311014) (lf 909808493555531796) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 14832738461) (lf 3482023)) (node (node (lf 116558232961156) (lf 1103486373450989606) (lf 116558232961156) (lf 116558232961156)) (node (lf 1613893) (lf 999903577189629974) (lf 1613893) (lf 1613893)) (lf 9076870067985174806694) (lf 116560447045686)) (node (node (lf 14966595743) (lf 1130525566756962392) (lf 14966595743) (lf 14966595743)) (node (lf 1495237412451287052) (lf 8191291210914331230250) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7986798647) (lf 131953610063926)) (node (node (lf 102266259734699) (lf 999900281473581064) (lf 102266259734699) (lf 102266259734699)) (lf 14295916691) (lf 3309873) (lf 1103472077786349576))) (node (node (node (lf 774704907479523460) (lf 134705073340438) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1126004372998078618) (lf 7305649324896429572116) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 53332690018337) (lf 7084324429206577840156)) (node (node (lf 5972959241) (lf 1130512369530224682) (lf 5972959241) (lf 5972959241)) (node (lf 15369543813) (lf 7969741122048971030554) (lf 15369543813) (lf 15369543813)) (lf 16175177901) (lf 125357211287616)) (node (node (lf 1008894837821505680) (lf 6051198663690790535176) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436465223) (lf 8191327254005001420868) (lf 5436465223) (lf 5436465223)) (lf 1121531563521802424) (lf 8265105220901695832128)) (node (node (lf 95119165653132) (lf 6124985642184786214924) (lf 95119165653132) (lf 95119165653132)) (lf 9003002017000365523092) (lf 3342663) (lf 1103496267042521096))) (node (node (node (lf 139277) (lf 1130494776672829472) (lf 139277) (lf 139277)) (node (lf 106115691405487) (lf 7674728321559367811092) (lf 106115691405487) (lf 106115691405487)) (lf 1013431976714698912) (lf 7084387479601361141788)) (node (node (lf 1286173) (lf 138004682702958) (lf 1286173) (lf 1286173)) (node (lf 14564253893) (lf 7969876233336327274528) (lf 14564253893) (lf 14564253893)) (lf 7584211025) (lf 136353669906516)) (node (node (lf 15235113123) (lf 882780298318888968) (lf 15235113123) (lf 15235113123)) (lf 14966972615) (lf 3482023) (lf 8486511196778003169364)) (node (node (lf 11745452199) (lf 909804095509020684) (lf 11745452199) (lf 11745452199)) (lf 1777753) (lf 3359067) (lf 1130494775330652172))))) (node (node (node (node (node (lf 548899) (lf 1103490769752735756) (lf 548899) (lf 548899)) (node (lf 16040583343) (lf 7305604284502109274124) (lf 16040583343) (lf 16040583343)) (lf 6510288983) (lf 3277151)) (node (node (lf 270353) (lf 1130514567882424352) (lf 270353) (lf 270353)) (node (lf 105015911309471) (lf 8191327227616722354196) (lf 105015911309471) (lf 105015911309471)) (lf 843875) (lf 8486466129995403804700)) (node (node (lf 18143888187405) (lf 1130517868430622782) (lf 18143888187405) (lf 18143888187405)) (node (lf 1777863) (lf 828753601907441700) (lf 1777863) (lf 1777863)) (lf 974931) (lf 131955757547606)) (node (node (lf 125905692565637) (lf 5903651732698609958920) (lf 125905692565637) (lf 125905692565637)) (lf 62128917192783) (lf 3244301) (lf 9150666041026793046100))) (node (node (node (lf 4630683653) (lf 134702523645972) (lf 4630683653) (lf 4630683653)) (node (lf 12550824083) (lf 909828289194442764) (lf 12550824083) (lf 12550824083)) (lf 1117015867454570708) (lf 3391851)) (node (node (lf 14161191059) (lf 1103492970386636836) (lf 14161191059) (lf 14161191059)) (node (lf 5033746499) (lf 891803990382395414) (lf 5033746499) (lf 5033746499)) (lf 9003074083391570215076) (lf 8855274919476792344620)) (node (node (lf 2214846487) (lf 1103512763877933126) (lf 2214846487) (lf 2214846487)) (node (lf 113263389532354) (lf 936849888703545382) (lf 113263389532354) (lf 113263389532354)) (lf 1859795) (lf 7527109351664846848054)) (node (node (lf 319497) (lf 7674584199774221926408) (lf 319497) (lf 319497)) (lf 123709085556881) (lf 3244315) (lf 136354877866086))) (node (node (node (lf 9887652997286160605188) (lf 16443179030) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 136352328261814) (lf 7305604288900155785236) (lf 136352328261814) (lf 136352328261814)) (lf 12913153249393488019486) (lf 3408249)) (node (node (lf 5838921751) (lf 1130514568285077542) (lf 5838921751) (lf 5838921751)) (node (lf 11953940561512599404548) (lf 972888576092618774) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1974501) (lf 112162668904506)) (node (node (lf 6509830173) (lf 5903588682303826657288) (lf 6509830173) (lf 6509830173)) (node (lf 130306155323589) (lf 999907981276201030) (lf 130306155323589) (lf 130306155323589)) (lf 16577781975) (lf 105565599039546)) (node (node (lf 368683) (lf 7969885227341442498568) (lf 368683) (lf 368683)) (lf 48933972254741) (lf 3309887) (lf 1130496974085505032))) (node (node (node (lf 1216014783430770704) (lf 1130494776270176282) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 483357) (lf 7305658332095684329492) (lf 483357) (lf 483357)) (lf 1585320401054597152) (lf 105563585773596)) (node (node (lf 3959660571) (lf 1130534359763107882) (lf 3959660571) (lf 3959660571)) (node (lf 8412670172895966150788) (lf 7969732118148251156512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1957999) (lf 117661435084876)) (node (node (lf 2617548835) (lf 7231790284410349322248) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 8191291228506517274698) (lf 7449731147) (lf 7449731147)) (lf 2007261) (lf 126456722931776)) (node (node (lf 1433647) (lf 7305577262904345001996) (lf 1433647) (lf 1433647)) (lf 48934106488855) (lf 3244369) (lf 1130525561388253192)))) (node (node (node (node (lf 1597573) (lf 1130525561656688652) (lf 1597573) (lf 1597573)) (node (lf 925741) (lf 7231844329804901122060) (lf 925741) (lf 925741)) (lf 8120901717) (lf 3490145)) (node (node (lf 10805715085) (lf 1130534359092019232) (lf 10805715085) (lf 10805715085)) (node (lf 864796144030826654) (lf 738678302235164694) (lf 864796144030826654) (lf 864796144030826654)) (lf 15369789635) (lf 102266124582956)) (node (node (lf 121506840682651) (lf 1130534361105285182) (lf 121506840682651) (lf 121506840682651)) (node (lf 14027366537) (lf 972878685588357156) (lf 14027366537) (lf 14027366537)) (lf 2023669) (lf 131956428636256)) (node (node (lf 125355399856260) (lf 6051252706886319079432) (lf 125355399856260) (lf 125355399856260)) (lf 12396716465226540220432) (lf 3211535) (lf 125358687682646))) (node (node (node (lf 11074084997) (lf 1130514567077117972) (lf 11074084997) (lf 11074084997)) (node (lf 101717107957927) (lf 8191327223218675843084) (lf 101717107957927) (lf 101717107957927)) (lf 190221820444698) (lf 3162479)) (node (node (lf 46731190509587) (lf 1103500666968145956) (lf 46731190509587) (lf 46731190509587)) (node (lf 15235326147) (lf 972870983906312214) (lf 15235326147) (lf 15235326147)) (lf 13208400242012121219110) (lf 9150539918246993887276)) (node (node (lf 4228112411) (lf 1130522267282505802) (lf 4228112411) (lf 4228112411)) (node (lf 13691871426) (lf 7969876236634862157862) (lf 13691871426) (lf 13691871426)) (lf 2040053) (lf 8486466144289054965814)) (node (node (lf 3959791659) (lf 7305658325498614562824) (lf 3959791659) (lf 3959791659)) (lf 8855446076609906966672) (lf 3227943) (lf 1103463281693196296))) (node (node (node (lf 95118293082253) (lf 134703462531094) (lf 95118293082253) (lf 95118293082253)) (node (lf 1531963) (lf 7231844334202947633172) (lf 1531963) (lf 1531963)) (lf 1008928926440472734) (lf 3506553)) (node (node (lf 5972877333) (lf 1130522264866586662) (lf 5972877333) (lf 5972877333)) (node (lf 125907840311491) (lf 7231844337501482516506) (lf 125907840311491) (lf 125907840311491)) (lf 7449698347) (lf 126456320278586)) (node (node (lf 123705863954589) (lf 7453115184498247565320) (lf 123705863954589) (lf 123705863954589)) (node (lf 8117504253868195217548) (lf 1071975470918910040) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2039929) (lf 8855473085556978401338)) (node (node (lf 368677) (lf 8191291192222633558024) (lf 368677) (lf 368677)) (lf 1531272257522401300) (lf 3195205) (lf 1130507969201946632))) (node (node (node (lf 1433759) (lf 1130511268944838682) (lf 1433759) (lf 1433759)) (node (lf 1564735) (lf 7969759133148945661972) (lf 1564735) (lf 1564735)) (lf 123710025179297) (lf 123155772080156)) (node (node (lf 102814874558611) (lf 138001998348358) (lf 102814874558611) (lf 102814874558611)) (node (lf 1468229559387799623) (lf 7969741125347505913888) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 13503521126143398363182) (lf 131955086458956)) (node (node (lf 11476967587) (lf 693629111150755848) (lf 11476967587) (lf 11476967587)) (lf 14027448523) (lf 3187075) (lf 8486466156383682871372)) (node (node (lf 909359) (lf 8191020978444014092300) (lf 909359) (lf 909359)) (lf 122609976631495) (lf 3424597) (lf 1130484879725854732)))) (node (node (node (node (lf 106663500726404) (lf 137998641578004) (lf 106663500726404) (lf 106663500726404)) (node (lf 1466419) (lf 7969714092754625363980) (lf 1466419) (lf 1466419)) (lf 136903762043093) (lf 3424613)) (node (node (lf 14027071633) (lf 1130496975964553252) (lf 14027071633) (lf 14027071633)) (node (lf 4362592289) (lf 891800691847462934) (lf 4362592289) (lf 4362592289)) (lf 1035953273856082082) (lf 117659287601196)) (node (node (lf 121506840682637) (lf 1103500669115629636) (lf 121506840682637) (lf 121506840682637)) (node (lf 14564335753) (lf 7969930278730879074340) (lf 14564335753) (lf 14564335753)) (lf 2007219) (lf 131956697071716)) (node (node (lf 127005875298467) (lf 7453205256490795139080) (lf 127005875298467) (lf 127005875298467)) (lf 123709085573325) (lf 3326223) (lf 131955757547606))) (node (node (node (lf 13221601413) (lf 137999044263958) (lf 13221601413) (lf 13221601413)) (node (lf 9076653869361651925158) (lf 765693303332192276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101304989) (lf 3342703)) (node (node (lf 85771907383428) (lf 1130534359360454692) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161633475) (lf 122058139484182) (lf 14161633475) (lf 14161633475)) (lf 16040911015) (lf 131952938975276)) (node (node (lf 6375858207) (lf 1103512764549021776) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921869) (lf 8191291208715307974694) (lf 44535388921869) (lf 44535388921869)) (lf 8121147479) (lf 125356540198966)) (node (node (lf 102816082649251) (lf 8191120055436793167880) (lf 102816082649251) (lf 102816082649251)) (lf 712787) (lf 3309867) (lf 1130488177992351752))) (node (node (node (lf 112710479093893) (lf 138002668584982) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638576050203) (lf 8191075026037589147668) (lf 34638576050203) (lf 34638576050203)) (lf 122609909481630) (lf 3383707)) (node (node (lf 2214764553) (lf 138001058709546) (lf 2214764553) (lf 2214764553)) (node (lf 13758931077) (lf 6125057707475405668378) (lf 13758931077) (lf 13758931077)) (lf 199018181902378) (lf 116561118134336)) (node (node (lf 123708011454621) (lf 666607513118081032) (lf 123708011454621) (lf 123708011454621)) (node (lf 8707854109071898083468) (lf 8191246189211708604484) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 25233924184) (lf 8265060184905422045248)) (node (node (lf 130303739125925) (lf 5682263784414951669772) (lf 130303739125925) (lf 130303739125925)) (lf 9003002018649834406084) (lf 3211591) (lf 1130512367248523272))) (node (node (node (lf 1187857) (lf 1130525562596212762) (lf 1187857) (lf 1187857)) (node (lf 11732417495893667069982) (lf 7969849205141493235732) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 123709622460577) (lf 136349911810076)) (node (node (lf 102265185861787) (lf 134704671424600) (lf 102265185861787) (lf 102265185861787)) (node (lf 15503909063) (lf 972878685319921696) (lf 15503909063) (lf 15503909063)) (lf 1080995317645164718) (lf 125358553464916)) (node (node (lf 12013854883) (lf 765686706262425608) (lf 12013854883) (lf 12013854883)) (lf 13893198023) (lf 3318163) (lf 8855401042256591503444)) (node (node (lf 4228243495) (lf 747674506507763724) (lf 4228243495) (lf 4228243495)) (lf 1108004270019068102) (lf 3359063) (lf 1103472078054785036)))) (node (node (node (node (lf 4630585349) (lf 1130493676355878932) (lf 4630585349) (lf 4630585349)) (node (lf 12550856883) (lf 7969741114352389636108) (lf 12550856883) (lf 12550856883)) (lf 15101272277) (lf 3408231)) (node (node (lf 1812111379) (lf 1130507971080994852) (lf 1812111379) (lf 1812111379)) (node (lf 12953518240) (lf 972867685371379734) (lf 12953518240) (lf 12953518240)) (lf 1603336999258325028) (lf 136350985551916)) (node (node (lf 990878240020267148) (lf 1103496271203270726) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 855785095410728998) (lf 1663051) (lf 1663051)) (lf 2023603) (lf 1884262)) (node (node (lf 126456052433063) (lf 828752500516749320) (lf 126456052433063) (lf 126456052433063)) (lf 15101206733) (lf 3326231) (lf 131956428636256))) (node (node (node (lf 1122313) (lf 137999715434518) (lf 1122313) (lf 1122313)) (node (lf 1107989974220161190) (lf 972858889278242836) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1826911) (lf 3391859)) (node (node (lf 954848892909928580) (lf 1130507971215212582) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55530505150531) (lf 909834881834975254) (lf 55530505150531) (lf 55530505150531)) (lf 16175128805) (lf 125356540198966)) (node (node (lf 12819095707) (lf 1103512765085892696) (lf 12819095707) (lf 12819095707)) (node (lf 121510062301387) (lf 972881985465417790) (lf 121510062301387) (lf 121510062301387)) (lf 7986667575) (lf 136351656640566)) (node (node (lf 102266125508770) (lf 7969849198544423469064) (lf 102266125508770) (lf 102266125508770)) (lf 14430134467) (lf 3359031) (lf 1130493675550572552))) (node (node (node (lf 918820095555379332) (lf 138003608223766) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1126004372998013082) (lf 7674584206371291693076) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 53332689952801) (lf 7527046286976412385308)) (node (node (lf 1261056276323024916) (lf 1130514568553513002) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 125908377247941) (lf 8191210137324945391642) (lf 125908377247941) (lf 125908377247941)) (lf 15906676941) (lf 131954281152576)) (node (node (lf 1008911880453079196) (lf 6124985639985762959368) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6376005711) (lf 7674755370644922777670) (lf 6376005711) (lf 6376005711)) (lf 2056379) (lf 117660629778496)) (node (node (lf 129753983303844) (lf 6272559594774731063308) (lf 129753983303844) (lf 129753983303844)) (lf 9003002018649834291348) (lf 3375437) (lf 1130517864806744072))) (node (node (node (lf 5435957261) (lf 1130496975696117792) (lf 5435957261) (lf 5435957261)) (node (lf 106115691405471) (lf 7674755343157132083220) (lf 106115691405471) (lf 106115691405471)) (lf 1013431976446263456) (lf 7527109337371195686940)) (node (node (lf 18143888236565) (lf 1103490773108179006) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630405) (lf 8191237162221244547104) (lf 1630405) (lf 1630405)) (lf 202317723713616) (lf 1736788)) (node (node (lf 8338730055520019054755) (lf 891787497707847688) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16040714439) (lf 3514795) (lf 8855446078252865290324)) (node (node (lf 12819226795) (lf 936825693675896844) (lf 12819226795) (lf 12819226795)) (lf 53332287348821) (lf 3391835) (lf 1130496974353940492))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1130512367516958732) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1071961176664260774) (lf 7674539165976971395084) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 8120901719) (lf 3318163)) (node (node (lf 5436088337) (lf 1130517866417356832) (lf 5436088337) (lf 5436088337)) (node (lf 864796144299327662) (lf 8781623037976501747732) (lf 864796144299327662) (lf 864796144299327662)) (lf 6913024067) (lf 126454307012636)) (node (node (lf 2214830101) (lf 1103500668712976446) (lf 2214830101) (lf 2214830101)) (node (lf 14564253833) (lf 7305658340891777351716) (lf 14564253833) (lf 14564253833)) (lf 811091) (lf 136353804124246)) (node (node (lf 94569074278532) (lf 6051225685288554807304) (lf 94569074278532) (lf 94569074278532)) (lf 62128917192781) (lf 3293453) (lf 131955623329876))) (node (node (node (lf 4630814725) (lf 138001058529300) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 972878683977744396) (lf 1499191) (lf 1499191)) (lf 6375956507) (lf 3441003)) (node (node (lf 14161240211) (lf 1130514568150859812) (lf 14161240211) (lf 14161240211)) (node (lf 6644359235) (lf 936839987327189014) (lf 6644359235) (lf 6644359235)) (lf 1892455) (lf 102266124582956)) (node (node (lf 4228128799) (lf 1130534361642156102) (lf 4228128799) (lf 4228128799)) (node (lf 113263389532354) (lf 972878685722574886) (lf 113263389532354) (lf 113263389532354)) (lf 1859763) (lf 102266795671606)) (node (node (lf 303113) (lf 7969732104954111623176) (lf 303113) (lf 303113)) (lf 132505178579089) (lf 3178785) (lf 136355548954736))) (node (node (node (lf 9887797112474236461060) (lf 16845832214) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16644513974) (lf 7674539170375017906196) (lf 16644513974) (lf 16644513974)) (lf 123710025162959) (lf 3424633)) (node (node (lf 10256777044239291965458) (lf 1103496269055787046) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 14295802051) (lf 972891874627551254) (lf 14295802051) (lf 14295802051)) (lf 2040037) (lf 116560715481146)) (node (node (lf 6510092321) (lf 6051162634893771505672) (lf 6510092321) (lf 6510092321)) (node (lf 121510062301325) (lf 972888582535184458) (lf 121510062301325) (lf 121510062301325)) (lf 16577781943) (lf 117660227125306)) (node (node (lf 3020251149) (lf 7674755336560062316552) (lf 3020251149) (lf 3020251149)) (lf 1531272257522516036) (lf 3350935) (lf 134702523547656))) (node (node (node (lf 1302673) (lf 1130496975293464602) (lf 1302673) (lf 1302673)) (node (lf 532525) (lf 7674593213570546450452) (lf 532525) (lf 532525)) (lf 123710025212113) (lf 112160655638556)) (node (node (lf 3959676955) (lf 138001461477438) (lf 3959676955) (lf 3959676955)) (node (lf 1630279) (lf 828753601639006240) (lf 1630279) (lf 1630279)) (lf 7584211047) (lf 123158993305676)) (node (node (lf 2885984291) (lf 7674512142180183867400) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 8191327257303536304202) (lf 6375989319) (lf 6375989319)) (lf 1941725) (lf 131954281152576)) (node (node (lf 385067) (lf 7453151215494289850380) (lf 385067) (lf 385067)) (lf 52232641372183) (lf 3342673) (lf 1103512759717183496)))) (node (node (node (node (lf 1335443) (lf 1103512759985618956) (lf 1335443) (lf 1335443)) (node (lf 7583834157) (lf 7305631306099873546252) (lf 7583834157) (lf 7583834157)) (lf 8120967257) (lf 3514795)) (node (node (lf 14026940557) (lf 1103473179177041956) (lf 14026940557) (lf 14026940557)) (node (lf 860289795624386718) (lf 747685501624123414) (lf 860289795624386718) (lf 860289795624386718)) (lf 15369789603) (lf 105564659515436)) (node (node (lf 86322065875085) (lf 1103490773510832196) (lf 86322065875085) (lf 86322065875085)) (node (lf 1777861) (lf 999900283352629284) (lf 1777861) (lf 1777861)) (lf 2056437) (lf 136354475212896)) (node (node (lf 125355869642884) (lf 6125039683181291503624) (lf 125355869642884) (lf 125355869642884)) (lf 101553901350691461298487312) (lf 3244303) (lf 9150621006130030886998))) (node (node (node (lf 13221568645) (lf 1130517865612050452) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091751) (lf 720657306387398676) (lf 105015777091751) (lf 105015777091751)) (lf 190221015138330) (lf 3244399)) (node (node (lf 5704491029) (lf 1103503965503078436) (lf 5704491029) (lf 5704491029)) (node (lf 13624729795) (lf 104465953177622) (lf 13624729795) (lf 13624729795)) (lf 15504007367) (lf 8265105209906579554348)) (node (node (lf 6375596059) (lf 1130525565817438282) (lf 6375596059) (lf 6375596059)) (node (lf 13826089154) (lf 8191237165519779430438) (lf 13826089154) (lf 13826089154)) (lf 2007269) (lf 9150548930943806783542)) (node (node (lf 10994520702001000833058) (lf 7969741112153366380552) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1728595) (lf 3326247) (lf 1130484879457419272))) (node (node (node (lf 112710479126669) (lf 138001997414422) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228341803) (lf 7305631310497920057364) (lf 4228341803) (lf 4228341803)) (lf 123160269340830) (lf 3187075)) (node (node (lf 2214780937) (lf 1103503965637296166) (lf 2214780937) (lf 2214780937)) (node (lf 125908377182403) (lf 7305631313796454940698) (lf 125908377182403) (lf 125908377182403)) (lf 199018987405386) (lf 131953878499386)) (node (node (lf 123708011454623) (lf 7674476113383164837896) (lf 123708011454623) (lf 123708011454623)) (node (lf 8707800064226900869260) (lf 7969885257028256448574) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 206716307161176) (lf 126456320278586)) (node (node (lf 3020201997) (lf 8191327221019652587528) (lf 3020201997) (lf 3020201997)) (lf 119311307530389) (lf 3227973) (lf 1103489669972656136))) (node (node (node (lf 1695903) (lf 1130512368456482842) (lf 1695903) (lf 1695903)) (node (lf 35738356244535) (lf 891813891221798932) (lf 35738356244535) (lf 35738356244535)) (lf 123710025113761) (lf 125354795368476)) (node (node (lf 102815008776339) (lf 138002266783818) (lf 102815008776339) (lf 102815008776339)) (node (lf 12027736550504854511682) (lf 8781397864592202580000) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 131957436235982) (lf 1671244)) (node (node (lf 12013838499) (lf 720650709317632008) (lf 12013838499) (lf 12013838499)) (lf 14027448519) (lf 3195139) (lf 9150666036628746534988)) (node (node (lf 3154468903) (lf 8781316788803793485836) (lf 3154468903) (lf 3154468903)) (lf 9076798002144061571270) (lf 3473749) (lf 137998104707084)))) (node (node (node (node (lf 1089541) (lf 1130488178797658132) (lf 1089541) (lf 1089541)) (node (lf 3959873587) (lf 8191075021639542636556) (lf 3959873587) (lf 3959873587)) (lf 15101272279) (lf 3457381)) (node (node (lf 936836693155217544) (lf 134702523777060) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 106115691389089) (lf 972865486348091414) (lf 106115691389089) (lf 106115691389089)) (lf 1876069) (lf 125355869110316)) (node (node (lf 720662262378037388) (lf 1103512763743715396) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1712265) (lf 8191327236412815376420) (lf 1712265) (lf 1712265)) (lf 2056439) (lf 136354743648356)) (node (node (lf 100067236438178) (lf 7969714090555602108424) (lf 100067236438178) (lf 100067236438178)) (lf 132505178595533) (lf 3162391) (lf 136353804124246))) (node (node (node (lf 11074183301) (lf 134700912082966) (lf 11074183301) (lf 11074183301)) (node (lf 1107989974287311026) (lf 101165002047508) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 14832804045) (lf 3441009)) (node (node (lf 954848892909928580) (lf 1130496976098770982) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235375299) (lf 891817184522125334) (lf 15235375299) (lf 15235375299)) (lf 15503777959) (lf 136350985551916)) (node (node (lf 10805829787) (lf 1130534362313244752) (lf 10805829787) (lf 10805829787)) (node (lf 42336231399437) (lf 8191327237512327004198) (lf 42336231399437) (lf 42336231399437)) (lf 8121147447) (lf 9150620988537844842550)) (node (node (lf 837765199746654370) (lf 855785093397463048) (lf 837765199746654370) (lf 837765199746654370)) (lf 14430150867) (lf 3178801) (lf 1103469878763061256))) (node (node (node (lf 112711552835717) (lf 134704670638102) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015911211163) (lf 6125057704176870785044) (lf 105015911211163) (lf 105015911211163)) (lf 1843297) (lf 94568469331996)) (node (node (lf 5972959253) (lf 1130507971483648042) (lf 5972959253) (lf 5972959253)) (node (lf 15369674949) (lf 7969732114849716273178) (lf 15369674949) (lf 15369674949)) (lf 16175177957) (lf 117660629778496)) (node (node (lf 123708011454609) (lf 5682263782215928414216) (lf 123708011454609) (lf 123708011454609)) (node (lf 1695823) (lf 7969930296323065118788) (lf 1695823) (lf 1695823)) (lf 16712130745) (lf 8265096213702441074752)) (node (node (lf 130303739125901) (lf 5903624713299868942348) (lf 130303739125901) (lf 130303739125901)) (lf 9003002018649834406036) (lf 3227975) (lf 1103492968507588616))) (node (node (node (lf 1140957193) (lf 1130534358689366042) (lf 1140957193) (lf 1140957193)) (node (lf 11732412989545260630046) (lf 8781505944386189901844) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1013431976714764496) (lf 1277980)) (node (node (lf 102265051635858) (lf 138003206307928) (lf 102265051635858) (lf 102265051635858)) (node (lf 1035945575865442498) (lf 999900283084193824) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 131407076245678) (lf 126458065109076)) (node (node (lf 15235080355) (lf 101164196741128) (lf 15235080355) (lf 15235080355)) (lf 14966972619) (lf 3326211) (lf 9150548947436481200212)) (node (node (lf 7449468967) (lf 765688905285681164) (lf 7449468967) (lf 7449468967)) (lf 1108007568621101254) (lf 3408215) (lf 1130493675819008012)))) (node (node (node (node (lf 1409392645) (lf 1103473178103300116) (lf 1409392645) (lf 1409392645)) (node (lf 12282388643) (lf 8191102043237306908684) (lf 12282388643) (lf 12282388643)) (lf 136904298930389) (lf 3424615)) (node (node (lf 1812127763) (lf 1103489671851704356) (lf 1812127763) (lf 1812127763)) (node (lf 1597507) (lf 999889283538255894) (lf 1597507) (lf 1597507)) (lf 195719848296484) (lf 1409068)) (node (node (lf 990879889489035404) (lf 1130517868967493702) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 630859) (lf 882806693175001126) (lf 630859) (lf 630859)) (lf 2056419) (lf 1966192)) (node (node (lf 1035927981531652258) (lf 7010501413119470108680) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 16174948557) (lf 3490073) (lf 136354475212896))) (node (node (node (lf 139273) (lf 134701314785302) (lf 139273) (lf 139273)) (node (lf 136902151184567) (lf 1071938082556788756) (lf 136902151184567) (lf 136902151184567)) (lf 6510338135) (lf 3506547)) (node (node (lf 116558702747780) (lf 1103489671985922086) (lf 116558702747780) (lf 116558702747780)) (node (lf 55531042021443) (lf 936856480001851414) (lf 55531042021443) (lf 55531042021443)) (lf 1892581) (lf 126456051843126)) (node (node (lf 14966579355) (lf 1130534362850115672) (lf 14966579355) (lf 14966579355)) (node (lf 114912724082829) (lf 909834889216999492) (lf 114912724082829) (lf 114912724082829)) (lf 16712130791) (lf 7527136375461634375738)) (node (node (lf 102266259726498) (lf 7453367386077380771848) (lf 102266259726498) (lf 102266259726498)) (lf 14430134419) (lf 3162431) (lf 1103473177297993736))) (node (node (node (lf 918828891648401540) (lf 138004682096662) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1126002723126591642) (lf 7969732111551181389844) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 53332287299617) (lf 8264916049926136627228)) (node (node (lf 1261056276323008520) (lf 1130517867088445482) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 117111747289221) (lf 6125057710773940551712) (lf 117111747289221) (lf 117111747289221)) (lf 15906676909) (lf 136352327729216)) (node (node (lf 1008911880453079184) (lf 6272559592575707807752) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7449747535) (lf 8191264204709729747014) (lf 7449747535) (lf 7449747535)) (lf 2056429) (lf 9150593972437638709312)) (node (node (lf 129753983303820) (lf 828743704692031500) (lf 129753983303820) (lf 129753983303820)) (lf 1761367) (lf 3490125) (lf 1103500665089097736))) (node (node (node (lf 2214731785) (lf 138001058627616) (lf 2214731785) (lf 2214731785)) (node (lf 106115691372719) (lf 7969903248337021779988) (lf 106115691372719) (lf 106115691372719)) (lf 1013430876934635680) (lf 8265006121918684200988)) (node (node (lf 18143888236557) (lf 1130512370872401982) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564335815) (lf 7969903254934091546656) (lf 14564335815) (lf 14564335815)) (lf 16175194321) (lf 123159664394326)) (node (node (lf 1351717) (lf 909801896485765128) (lf 1351717) (lf 1351717)) (lf 16040845519) (lf 3383707) (lf 9150593983432754987092)) (node (node (lf 16040452267) (lf 972854491231731724) (lf 16040452267) (lf 16040452267)) (lf 66526426882133) (lf 3440987) (lf 134702523580428))))))
set_option maxRecDepth 524288 in
private def p21743 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15cc2cc80c7084e0f7c22a88e298772fac03a80850112020403d887d11be1f143fe8139052e00a402f839d02bd30e6092812b10c130de0e187f6986b1574291851702722fd411c828e98672314254891a986319442c14c2f810a022443d8b8d11912e6e5cd87b8985b055414e48f38aba23ca3a6c0e70e9930ae09180ff00ca011c614c58b0c9e1602613c02900b530962ae874e98471584014802b02392fa61b68be898430d941b4891a8af3176c03285790b29307e2c7806498330194175858f180f19042eb4bed854a0bba479c1ad0e9923b615283e705dd226625482ea90ff07f40df45b79756248a255c4ab17fa2fac1448bed0b6e2352400c099013e2fc443345b7851212ac5f682010aba16dc14e828b00ce211c43f8c070192010401588268b6f0a242558bed17fa08042ae813905160a3c11385b7100116ee044835f0b7515d62ba80648b6f211c44c812b013e16da35acc1906be1f722dbc07b038e0a440f986b500e60d5c032858b0b1e15b42b985b70b32084c06384fb11e60dc41b788f907ce23b235ac55f012a140447984fb0d6922664348bd50d62002400781510082061c44c4c13805601025f6cbfd17d608042ae822f17ba0a3c0cb806f028204f4005801302d60cbc5f684cd1826229a60ec42711c5306e2cc86410b1d301e3e480cf10fd12ae10084ab02d600cc6034c0582d6301260cc1ed181e1f742ddc06509f615d62c982130aea16ea60bc12b025e2172607c08901021f7240ec16b0066061a255c4ab10392f96433812b10852f6e0898be48b2f193c2cb481d84021574147822f17b600a444c44ab895608040338139103a065c1178be7181d207641e88790192033c40e87bd0062010260ac3e7018d3046100822f032d12ae10084ab0512002c007801317e22f6c033806f02820cbc5f6800f17e2002c6088c13834e133402087d89823218c4588427114d2f6e100855d051e08bc5ed804111332264607c1a70f91300e147822f108d2f6e2ae8067011a2f6a5f6c86711c6109c46e44ab8aba300a144c55f0aba12ac1448bed04020774601c173037d2fee25382ee97db0a2445a8c0317f6234c0d18be70fd10a266018bfb00660a245f688d2981b0a44113828697db06945f64289840205ac1448196981720cc065885e9813042c3584c078332301625f818c98072ff42554c018ca2168a5fec55f0aba077c0f181fd17f92fee255855f0aba01a45fd81df17ff078c5fec16d037d2fee2ae806700d20a2c5ee808d01160a743f4822f17330694469491986622eac1a0833f124e246449b835b05422fe44a0837708a2115422b83df17312fe61ad812f00ca162c2c7856d0ae617842eb838b087e0ba25fbc6510b1912ae25588fa8d63157407a44ab8d6212ac5fac55d02720a5c14544ab97d6239425581c3116a071c408888d17ea2fbc3f44bf580662fce045804097e304f45ea4bef819e217a358c06917d6239425581c3116a071c408803300b601b442f8033030e003c5ea86b1022622340678bed80821fa2358c561106604645ce80cb0fd112ae47d86b1095615740c488b50342234c5f6822f051d2fb6255820111a606840c488b48d63148428b8141027a250442f8877084e24c45d5892707f20f9c3584beb8aba063a5f4c33f06552f9e01480408c4b194c312418f83fa06ea0c4c1890016063a5f2c03100b52f8e1b3836317c3249c5d5893097bf15fc45a4bdd8aba019c034828e8aff05ac0cb44ab8afe12ac2ac88fa8d6f080431cc16b033115fe2bf86b68af715ec31c457f8afe12aa5edc29d05152f5e2af851f0a1e00b401784a48aff0fec18c84bf0fd21acc29984850a9e190c2bf861b034a12b2255c4ab17ad2f660068013030d2f5e26386b697ab157407c4bd386f61152255c85f127e148428b84bf0d66121429985510c8615fc30d84ab05ce0f941fa86b0851308bc47d4287851201b41434bd18a620b4421b83d4979f05d40bb852a978310ec5e04bcd879215f62f885530afa1932027c04f06a92f2e2a1852d047e156a5e4cba50029182e23183b10c1617b41e445bd8caa16f22fdc3b3079108ae062822a8bdb19242f6459f8afa167a2f4c5e90caa17ea5e3c15508fd17d62f486550be92f162ae825b04ba088c0dc4bc3801e004424a4bc182a2013c08d45118a3e14445c14bbf83f606e25dec43709ba0b741a54bbb8586001c2e5864f0ad52ee62a78461176f191c324860a976b0ec41e34bb382de05b412f4bb183fa06e25d7c15d02b604e414c4bad814602d2193c2af064d2eae1ba82af065d2ea605a800f0319097e2ae825e8b7f07ac10982730b6e193c2df4ba780d601bc0ad459b8bb218c42cd4ba582de05c42954ba386ee0cba5d0c371173f04ec2264b9d812201025cdcb8d17210586219835482bb0584033815c97330ba41c58b978ba60fde32785e0864f0dd419343f187ee146c1f84b9588e615a25c9c4670ad12e463ec8b8f884e1f92234c13b02b611a42b4444f85f20fc2225c44f00de112a5c6c13b08de2e2e1b8845097130db41934b878a6e103c2a94b8589c214842898b83887615a25c0c1ff0375134e18f84d296ff154424d8b7d8c8a184e329861296f7148428984e116f310cc2b44b77863e10ba5bac399075601ca5b9c0a701e52dc61dc83bb00292dbe0b981fb033d2db621f83b50851) (ReplayFast.packedGroup 6 0x21942ae852118ea22dc12a8727084e23140628bab191f0fe43a34c7580da30462ae81bf02da069c448487984aa09c240cc3df08ae112a0e5c137034a323c651806f00da329c0e5836306d60d741b38be309ee13cc25c891f12360e7c19541cb8396323c09b8c39019e21f20e5cc8f026e04f4090855d195630440678881195220640f880190142019407b858b01f6193c2c080450382072c63a8878995704dc01e8c3c99531fcc621881898eb05ac63a8186994f04fc6478137019e222a652c4b909ed328e067887a994307e447248959872326c44a4bfb80de01b44808bab065e23fc009829f07ce2fec0cf4c9d819e221264dc06d0afd2f7e113806d17bd323e0d28137027e04f409088411072212c42e8c3900fe323c42181f100ca163c32085d7193a089c6508851099a326a650c06f00da2eac197884f00260a7c0cf84a705d5327e2538198993b04fc42e8c8f027a212c0d288411872210c0f88137107201fc09080650b2218c42e1829504e9326e64b885e993311741c84c9780de01b464ac4b509ed324e1b58be2910722145d58882992318c42e14c8f86c60d9c4288bab109d32361b1806497ef001c0328bf70add322e2c981af0b6b181c2da4c87990e21da644c32f114d321e12a88e48b9f19042e74c85831a320e0b681de9903095413b45db8b8e176a614cc2900c931fe01981d302da061a63ec58d00c90fde03283f7071531be032839107ef0fdc2c54c11819631ba444c16b182121664448858904f032c4134c7b876a10fc2154799887e1e6263cc3b3078d3196632806498ef2f54050811e98eb15842ae8009006e00cc07b8c7381f204dc08f4c718abe078a61cc55d18d120562ae80f50ac22f54050811f008630e440a8c6f81aa20e2636c02b173931ae2f385c70b11161e2da86070b0d31a60b981fb037d319e0048029023e03da632c6310b212226444883901b61eca444c0d301a21ee242cc8591112033c3f04c6380ce304a630c5d718bf0a941744bb7976e118a62ec1a710c5316e0d0889c8bfb194c2fe4c5988c62edc2a946478c92191a62bc59300c917ae32985ea98ab055414d4c4b8aba312a626c13d051d312e0de81bb001e01b45ea4c438aba028408780f697b702345ed4c39819e032c40c8c090fd930de1028c1586e6303627f84f297cb219c26688708d6700b43594b9197221ed25eec1e703d222da5ebc133182923ce0458c26914302845f848179142205c3f680fd0fe1205e08280ff102d228640c886102021fca359c04100d616b627b84c109e515ce27884f709f20d5c2ba456d987220d40918838847f01945fb85b280c70a2440381ed00c6021435988f317ae01942c5856d0b0208fc00b8029005a00bc5fe8beb0a1e06843fb88a1066e0122287cc4d186e1ff211fc4ab0a2e147c03186b30512201c4798bd7010a07b403283090976163c2b985ad0abe1574287804100ce01a45ee808b01260a2c1138bfd0a0208fc5f584cb062212940c38163032612a426688da97af1acc0318309095615842af851f0a2e12ec18b850117ae2f94197832b001a0aa45f9835497cb2144068831912592f5e2ae806b00de01c4020828f05162f5c11f84ca91e7148428b835706be0d941b5836911e6248c48f814108aa114423583f491e72eac4794b9b86d20d941af8357067e3084479c30312511ace1448807034a1acc1b2836917cd1ace144880700c6069404281ed09562e6c3e280650b1e15cc2d68be50d66071c47987aa8d671acc14448f38d66083447984cd0fb123ce2af851f0a2e0c745d58be917ce12ec28084a911e51ace28f8517099a1f645f38bab095212ec3594be582d207b42ae81c117fa13343ec8be717d212a435a8c0d03252e6e2ae81fd03762ff40e98c4e900323745d588da80c7201c1448c4b00c606943dc4063989607b42ae813917ea0a5c0348071050e056411380fb00c620045fe805918120cac5f28081181e2e6c3da406380c60d7c1b2836b06d22f9c621856d0b0231544948b8d125d3156195833f0662006402348018aba0a5c143822717ea07f40f68801063a30fc032858f0ae616b40d287c517ce05a42548192900320040d287d8987719042d648018aba0a5c143822717ea07f4038813903da315460484cd10012f960d287b30f6a027c60d81a507be1ed422a8b909003210c4008c3b17c9315609c81ed18a21334421880117ca0424629c8431046032c3e24c51810201ec3d54c4f834206943de4c4d839e071c44a4c4b989604e414b809102b20104611800917a9312e0f6855d1896010403380690116024c1458bfd0fe6221c1488beb0b76071c43e4c4b805a311e0d08878988707b42c5806506ca0da40d28be78fb22eac3ea480789562f9c1448841100e0484092812b10f621945fa8bd500e207f400888b7065e31225f3c07517cd201e2558841100e0a2462281ed0aba311c45b8c4b10f604e45fa829700e20a1c1138c1b1886230c5d58c489897033c06887c106322332624c4cd1189311e2ae81fd037606fc5fe800b02da22440d38bf30f8131161b28369118a2eac4614c1b80ca306c0634be7810201ec3e08be70ff5201e04c809f100d310e1ef83e708aa2342620c08900c930fe040807b181e2fa43d5480797e2219219fcbab0656201c19f891e987b021404087b897cb2f9443380650b1e)) (q (ReplayFast.packedGroup 6 0x1d3c273875107461d2421f8c8e8d1315842af855d06aa140402c868901ca1d3c27387508ca7225441e88e486df0a4c44a8c93025e02041b78c3917de1aac03288b106da194a458cc3911be23942af855d19a90dbe44a826d03ee145c1498bab0a3e12ec649812f0abe1574032858b0c9e16041b7883d037606fc009816d065e0cb41b688b101ca1d3c27385010ea1246600c804891630cc40e080650b16193c2c085170a3e12ec2af804b0fee016428086898d12139c34347f78ff6068c3fb483d912a145c1498bab0a3e12ec2ae8bef116e12a4128874e86df072c2ae88e5037606fc0e0801302da0cb445a83311232006c02488108527109c1b78cd9084e20f446e836f03ca2254649812f04aa020403285910c62170c1498272907b0dbc0f28895084e324c09781fd18722404462808100ca164431885c3107a22c413b483d86de109c0fe825112010dbe65f8895084e072c60a836f107a32b4039436f912a109c60a88dd197e0dbc41ec901034a12ac462436f86de246c12a883c982b109c60a4cbf912a109c6688cd711ba32fc66cc90104022fd265fc427197d335e49489310abe15740fe890119ab140427d82510ea133462138895182a23745fa8cbf0956240265fc9291262157c2ae82551957140427d8750982b157461c8caa916308a462e4895839622544588bab06f20cac197892306620a7c60a8933197e333e1bc8ca309e5305665f835b010613cc27b84f9094e0e345cb82ea9163225465f8c15112a22c465fc203182f069446848b1912a24cc65f88b111c6305c27b84a7112a24bc6678cd119a70d6415282ea99a312cc49148b1912a22c265fc89512660df449188b111c6305c44a892f054a0d640418ccf05d6129c27884f903ce0d64032858b0c9e178465f4ccf925e0d6404185d70c8233262c781e700c932fe18f838c9163157461c88b0912b32fc44a820303ca01c4213812f19922eac195832f053e02041cf84ef094e32f4666c3671831332e0d288b69993080c5fa4cc7838a06ba65fc89504060794038842717ea2eac195832f06620a7c65f4cc580ca162c3278cc38bc20e3265fccbf198306944644cbf996632f60d288c297eb069446248958b5a2fd4213837d06f2225448d4cad91ba09b42af855d012a023c442829b1012077c653c1c71959328e651832a9857058c002816905d6327c4624bf598562fd41028cbf12152fd642e8cbf1216033c4458bf511f130ae07280e7185633041c18cbd03ca08140ff880311ae329c03b8019038e30a40224cc1985615842af8cc106f20cac1978331053e0aa41aa8043197a0794102880319662fea65eccbd198330ac2138c5d12020814067888517ea23ba65fc55d04aa238c61c81ff116306fc468816d034622c265ec3790b5932ee26084f699470e9c0394c2b884e157412a8c2b17de30e40ff81bf02da328c65cc55d196f07fc0df801306f20cba651cca3118930ae12a842701ca039c0e58367185632dc1c1809506e6303446e8c97065601dc00c80730662011c0f28c28996f109c0e585610abe32c41bc832b065e0cc414f82a906aa07ac0468cb300e607fc46f4c2b86ce109c65b838306e6303446e887d192e0cac03f8019066207ac6154c0d86e607fc6064cb7884e15842af855d19620de4195832f0662004c14f82a906aa010c0f58cb3192e32d60ff81be9967020c5fc4cb18aba237461c81ff195706fc462816d1947068c45341cb8102072a650c80d17d224ca64dc81117d224da41ec895125d200e48589051006109c41e4c9791c61ff446f842717d22372644c59500c93176651885c9843217c1b2885097f723fc4858bab084e24025f7cc1d1001194e329832e97cb0cc41954bdf86620e2a44ac521087a145c17383f90aba1d1c21383e710a11c9e5f288768d5707c465046538b1e19042eb829f0026327c17541cb8e4e325c0e5427587ce0d9c2bc82ec83971aac0e58727187212ac654865317f61c9c61c84ab19521aac5ef889504e92f8e12a8744912b0d945f742758e4e30e42558ca9024201942c886310b862fec13a822704e62f8c0d3889497c7072c3938255193631725efc1cb0e4e30e4090888d190e04ec4a08be300ca164431885c304e2069c5ef4bfb83961c9c35584ab187232a4149865297df220c1b58369027616da329c65310d6242c425809f084e048465380650b1e19042eb890117f62eac11388ff103b0f9c60d46ab8e4e01bc03686ab09e612ac65886ab0e4e01bc03684f30956207461c8ca918422fbc393806f00da069c6558197112a004c0b584cd191132ae09084e900ca164431885c3044e09d240ec72700de01b435584f30956050c14d8cb10ecd1aae0a1872718720484036855f09f232ac2558501053632a435581c103ba077c0b58be9033212dc40e857519630a54610c0cf10952076610892706c224c2355c7271872033c42588430d5632c40e1881c9963071c355c2950d5532be2c58064903b2074393483d97d2240240ec0cf0fde207441e4cad852a09543504cab992e1c9a654c1e703d6235a653c36306ce24045d588fe83ef329c0fb81f91179329e46981f5121916de2db892e9947109c42847278e4e31d60d2884091070d941b488828ca704ec0a088808c7b194c31e850a8e4f0694067887b027623440368c35117a148c28b823d0396) (q (ReplayFast.packedGroup 6 0xf7c001868906de07b445880e700ca0cfc19246898fee081434447f786b613cc27b84f9094e1fda401c36905ce072c22a83df10060a7c152832f18660bb2401c36910791fde1768b9707210c961b482e70b16163c32786410bc2175c1c582e905da0cc414f8325186509ce001803f06f60dfc13988ff095632f2139c003007e0dfc1b88273120a12ac6604273800600fc1bf836f06ee09cc3fb84ab099a24023fbc03f06fe000c1b7827306ee174e2668bf4867f163c32085d70b16193c2f082a5113109ce01f837f00061fdc01f837f00060dbc1bb8357199609cc13bc0e7116109ce0f6880680070204001426d9252133449b4003807e157c2ae826d03560954001831d06ee09cc13b85d310060cfc02181c703be1a9a401c35f06462f822e9cbab197909de139803f00060ddc1b4835b04ee0c8c1bb81cb08a20cac1ce8cc084ef00fc1bb81cb08a20cac1ce893684e700fc0e5800306ee114422b845507be0cbc154829f06560cc45d5826d03e204b4032858b0b1e193c32085810bc2175c1748911003a0e2c19f81c70091000e01f81cb00060d5c22a82730ba6246c1f5827710a120061018ca48ba70c84001427383960d5c228836106b624a45c6846b110a036c496400384da00fc0e5800304e6133448d837b10a211541f5827781a624b2139c003007e09cc13b8323112909de0e5827308aa249c42f83eb01a624fa129c12d04a509ce1bd837f124d000e13681f1025a01942c786410bae16343288255007e072c139845507be0ba42d985a300060014074826b035d09ce13681f1025a01942c686510b6609cc266858f0c82175c12a80711856331a139c03f04ee09cc498859386fe0c8e1018c9484ef2fd4139c26d03e204b4032858f0c82175c2c5864f0bc200fc1918277063e09ca13bc1cb10060dc41bf893684e70ba440c838a84db04b401f8273175609b413b8c39197232f41b48b9884ef0ddc0e5845106560c74400835b073a237a136c1cb06ee11541ef832f053e2eac1368277187232e40fb80650b1e19042eb82e9197909de0e5837708a2115c197829f06560cc418e8801107a174c2eb864f0c8217842c7838b00ca237c0f28ccf0d5509ce01f82730b2609dc1af8365125230845c68c9c84ef164c0fc812d007e072c032858b0b1e193c32085e10bae09dc61c88dd1186236c1bd884308aa0fac06988e0918730e4152883d06e2237c44cc4fb07222064174483d8396200a13bc593007e09dc41e8895807e06940e588c306f6210422a83eb01a6233241ec1f9025a201e5fa80650b1e19042eb81cb054a06946088071100711541ef82e884ef07e409680650b1e19042eb81cb11ba22dc40188db06f609dc421480383960a9425482ef19a60f7c46f875186e211522c9c03f04e6239461c8b9884ef115404f822907be306a139c12d06fe09dc61c8203194a236c32982730bae19042c781eb00c909de0e5837f08aa07ac2c9865307d609dc47080d31085194e329891b11b60d64606891e8ca70d841ad88dd181a24a22c9c1cb025a01942c786410bae09cc65e829386fe11541ef812d04ee22dc129884284ef07fc25984f684e7072c1bf845507be317c6584253813e062e1148c1a807f225401f818b04ee09cc48581a504a509ce149812d04aa09ca149c07701063282139c94103e62eac491836900ca162c3278581116224cc5f4836d04e6203213bc03f11c630e460b418b807e062c4974253895623420c5c895007e25040c58c39099a238a0c5cc17007f2254149818b04a600fc13b8077010612ac4014277831622541498253007e0dbc0f98c93025e01942c5858f0c9e19042c085e10bae12ac5fd820f120a201c4014273838e194a107c89909ce0e441c6843f06620ba414f832c807f04bc12a8081007e01c4197801303e206ac649855f0aba019441e85910b2618c430385c30c6609dc139875117d2077c3538bdf041e13b25efc227094e066a01fc03f03e2324c0e580650b2218c42e182730ea20db4195890d874201ca3a8c55f0aba14043a848b18aba157c1c18caa91330bac176829f087e2f7c196483d992607c403285910c62170c2c5864f0b02157c2ae883d07061404139875184221d4241ecc9b126e201e0e3836d0ca72f9448c425381022254149818b04a6194c1b78071065e0a7c0f28bab192604bc032858f0c82175c41e8cbd199a12a4403483d912a0dbc5fd88991179194e0d5826d040d094e0c588950ca6145c1498bab0a3e12ec65e836f0aba20f425482530e9d20f645e8807900e22e2329c8950526062c09782550ca6157428b8bab0a3e12ec3a784e70ea2157c0e5850106da328a329c65300ee020c64d465391a607c428b8bab0a3e12ec64980650b2218c42e1855d0e9e064413b418b912a062c32987f7987212ac46b46538316332c32981fd0d13069445e4653999622540c5836f052602040f6855d037e004c1968331065e0db40b681bb0382145c5d5851f0976324c09780650b16193c2c089190fee0d04344436f851224320c5c293112a324c097855f06de01c40f2832b065e0cc4009800d053e0aa43298c3917de2364659801d0102325c03280430b16077c32785810b960124162850f092e062a329c29306de01c419780130aba194c0de88950a2e0a4c5d5851f09760cbc154832b0aba14845cc868904a2) (ReplayFast.packedGroup 6 0x201c12a816910161fcc0e3807b035e0c8411f480b901609542b0855f0aba0a5418f873f10330c341a9480b800615743dc8ca70f55201e09687fd10fa03fc03d82950e4b05242d5832118c91a8e2c880648d130a6c192807f07ef157c2ae81df183a109c4458ca710190a4e3448293116e09541fb8827116e23242b0855f0aba077c1a888190ff50fde1498561084e201c46842938d121c9440e882706fe11541ef845108ae07ac2b0855f0aba077c1a8829304aa0fdc40581c7063e1a8a1fbc35907ee02243f7c2530fdd0fde1ac812d00fa0cd41fb429386fe11541ef81eb025a1ff446f807b06b20194149858f11b61904630481d903a209e0148b9c813b0274074481d8ac2157c0ef8351183a0954410881d084e24ca410c427101920762ae8819866a071c3514815805a2e72392c68903d6158433c8725100f0dfc401c45108aa1ef620b847e8e4b022c0968c1d04aa05a4392858d0ca2168c2d981af0382309c07d80e9013e3172392c6ab110e24cc0428c8c8d570d6462046798a46145c11e86788d1307ac09680030f821f743e2808906b209540b480650b1a164432886310b4616cc2e181af0382071c0e187ab0f7a00cc3448bdb011a1ebc02d809d01f603a2344c12d00061ee414a887904521eca33cc5610abe15741a8811b0cf2095434487250452232443d86ab0ff51c962ae883910aa1aac3f7467991be21f445b87fd10860cd407f82290cf11aae07f83350cf91a262ae831f0e49174e1b880728b6f002c020438f98520122107c20f02b10cfe188834a864b000c5c8420f984601020e5c3a908fd062e18b847e81cf000c3dc80870fb901fe0148bf2800701fc001880304e612aa001c07f01ce000c450807f03961574100828f045e209c03f81cb0aba0804601400380fe039c0e5855d04020a3c117800310d1039e03f86ab01ce07f410282890ba60cfa073c1cb00fe30d440a407f800601fc425886b0aba072c07c80a1019620a203fc07f1756039c61c8ca904e6062c5d5831d0006072c28b855f0aba14841078be110de020407c8011065e0cb41ab836d06ee0cc4032891f0a0216dc1fc858b09f6193c3ca85e1087e0e3a107c1cb0aba083c07c808100220284197832d06ae0db41988c0b00ca162c32785e1064a11ae27d838c841f000c0e5883510ee02041b480650b16163c32786410bc2175c107832f053e0ba41ef83e708aa21d2107c00310ee0da4040836d06ee21cc107887484e70de4191418b84ee0ddc40340e780fe2eac00181cb0aba039c43780f901421a22073c07f03162eac0e585230a2e157429086ab01f208f4008832f01ce0db41bb8855119224cc1fc822907ce1cc20c5c00303960de4197801117aa09ca03fc07f100630e4235855d039603e4050818a87030e0442f480390061aaa3fbc229018d01fe03f832310061fda403c1cb0a2e1484098812704ee20e422a845108da0fd2401c55d039603e405081a51082032c41047f780fe0c8c355c00304e70694432407f839615741be827301f2028403f8689909e032c415407f8aba01c40e5827301f2003c03f83eb896a066203fc55d039609cc07c80a106e601fc192c3eb10a901fe0f5837300fe01c4192427380060dfc13b837300fe0df41ab806b00e2072c438887310ea21bc0f5827303e601941988333066a129c2c5886d0fe213c4327803500be13e42f081c1072232642b9845710c20a440af446b80061c9a0c5c46b181613340c5446b807a314a0c5c851019620b2073c55d00e2072c07c800f037e02842918517047a062c1bb80e70262217c4288381899a210a073c6ab07021a2407384a918150e0617385170a3e12ec041835703e6231423588508317148c28b823d05ce157403881cb01f2003c0df809900220e0c1ab827707020cb4198818b05ce145c28f84bb1282234442e84a908d5062e355808300ca162c2c7864f0c8217842eb838b041e10fc42f818b11a51a2647284a9116d11ae114873880ff000c0e5807f00ee020c443880b181221ca1f5c0cb105d0c96001837f04ee0de41ab81cb0aba0c94438892f118a03e442880990452207219fc8430aba072c07c80a10196208a192c31f04e509de098813510b909ce0f98065094e162c278864f09f2330a0f9c57919a5048e1ef845481cf3124469403f825a048c13b812d025e242a001c08104e6039c001803f039609cc228803d19822e342358858800709cc00180e7864612ac0f94003807e072c139845108ae000c073836f03da0c940958c74864b13ec1af8c6e81cf09cc07381f3040a13dc2598cbc83e7039c01f81cb04e6115400188ff07d6212c069890881cf00fc0e5827308a2000c0f980e7064612ac19f80db04ed039e0f98273000600fc192836f06d2200c0f685d70c82163c032812301ce1a245c681a510f51a2628b82e70a3e12ec46484a918490c9613981f30d120c941b0803f0396114400187f7040a2414480839d06551fde27984ff19811a260f284f309fe07a4464433f920a11ac484432583e600fc0e5827308aa0f7c19280650b1e19042eb82e9053e0a941978bf4864b000c01f81230b5a081413bc905171a22020f9c03f039609cc228845708aa0f7c001835b064a30e419f836f0956235c0f984fb0722179c2e3859504ee019219fc2030fed0c961ad803f039609cc228845708aa)))) (q (q (ReplayFast.packedGroup 6 0x235c07284cd06dd0396191837f01c9052614d809d187215740a4888511ba0a545f14149813a083c0dd823f067e0522128c16b0319052614d8c39195223941818c3910fa0a5421388e3010a0d9409685170a4201942c5864f0b4e05243b38320829321f414a8561023605243fe423f813a0a6c1078c390376094412a83f7047e01042b0806700d6200a128c55f0a021574472887d11be0a5427d82510e8508fe11f8c1c83770274107812d187232a410181ad064a0dcc27b84a703760cfe12a833f07ef15842af855d005600a4611802f102e0d4c18f867c867f024c02041bb90fa194c46d808503750c9604e82030536083c61c85610abe0c8c035837f07ee00a425a8199062205ac1a5880a841f30e41928593105506f617a83f483770a9460c41ad86fa200204ec1ad013a219400187b5102a068443141ad813a21c443581eb0536218414a81bd035a083c43b855f0a02196c43941ad90d621940d68359067d06b6042812700ca163c32085d7037606b219fc20f10e506b6042812700ca164431885c3052a15742ba81c1035a2e0443341ad8aba06b41388743032213043a041bb86fe13e427984ef00da129c2598455037621ba0dec09d10d60a6c430829500061ed418b81bc841f000c18b87b4837b21d443080030f6a21c42b0855f10e611ec22e831f067e1d5204ec09d117a06f400187cd0342205444e41bd813a2404107859511ce000c3e68317117a0dbc14d855d0b3206f40df816d18b506f603680710379166626688d68b2b0394480420f91ce000c3e680e5062e083a1c0c1ff09ed0c8618a829387ea112a107c37f053616b40dec5610a46145c228845508fe106411e824883770f7c5f640e5884e242a04ec0e5013a231400183210fb1027614980e5037604ec5c681bd013a0d940f5812d0006083c3e08c2f1192024427d815f08ae0e442f385c70b2a1aaa107c29301ca06ec5c6855f0a0206f409d809d041e2e3400185230a2e1f7427d823d0f6608a439d420f8122083a04ec1eb025a234c49b8359011201942c686510b4616cc04e80030b321fa204ec0030fd2024409688e5190e05a40d781c1038e20446138bdb01f6027441941bd971a04b414883810b521664001855d0f821ad40e081bd02da313a2d4c1eb0702157c5c685010aba16a440a81dd0b5622dc44888c904aa070c27d86a48b572e342d48815052204b403f850f0b7516a600188208b3302442ae88150b3201020ddc0e5000606ec3ec88c5064320540d088a68377039419081bb0abe15741368069064a20540f185b703790e0600187e9102a0e022ccc00b005231c40de432181ca201c0ddc827064903962918517053603944628885052a08f442882290e510396072806d05360a4c2ae8321037609b40e98599188e21ea2ccc55d052a09443a243818d4e234a190c5230a2e08f414d81eb064221f4266888c864304b42ae8295010a0c841c080650b2218c42e18599099a22dc11485a88b3304b446988e5045221e211fc427099a2502072c29b052607ac09680030ac208fc3ec88c51262221414a80850e7e0394497859900861c942288455082e11fc3b385ab0c6216445cd80648b3322142b088090236052607f868081cb000c3ec8885025a157464980650e8a162c072864f0b4e052422e845b12520c54496423f85360a4c11f867b0d121664001807f0f7116a612887228b3307ac09680030ac20a54042859911a61f0462285a908a2115420b847f0ece31942d545a991a6157c1b885010cb623222ccc085052a04b42b0859906ca01942c5864f0b4e16a4392845108aa1d9c3de47258aba01c41b881bb0382074c2ddc5bb034222aa2d4c12d010a0d9414a80030b5211541ef82530f6516a6001855d00e20dc40dd81c10d6916660428295025a000c2b087e90e4a114422a83df082e11fc3b385a90c82166442f809f0fed1d9e22b808b0052052407d839d00b91c962ae80710376074c353c1a111691a260f5826d00e2114422a845707be1a2443d888d11061fcc03d825310711a260968295010a1a243fd80ff0e491a26096872501fe20441b287ee8cf719ec03f83248cf70a6c2b0811b0cf6109c445467b8aba0a54213880d01fe094433d467980062e3a136c55f0aba2ffc0dd423f85360a4c0f5812d0abe081c344882b047e022c03983710a0219e412a826d0d56163432885b30d4e05a426688d28d4f022c01485610abe06bc0e0833f00bd19e6472887d11be0a5432dc4fb0ecd08fe14d85610abe15740ef811b0cb61a9c344829b03d619e41b8845108ae08fa417c2550b6613340d781c71021196e2af81df0aba21f43fe829501fe196c131867a9057000c414c7e9104313343e242938526157c0ff855d037606fc0b681e300162fcc40ec003189e1f02403c81d18390a4e149806f0b5b01b42d646a790f6329c3fd429380060a4c3ec88dd04aa1cfc41388dd0abe15740ef8809038e1a9a39fc8dd04aa0a6c44282950aba1d12149c2930e7e2e34403881d104e2e34192481d84aa07ac0968821038e01ec213832111a201940b48c8a900f2e3460e473f85260dcc2ae829b100e22dc43d8255052a0c7c213873f11a20e74228480785360a4c1b981eb0d12114422b823f100e095403f80030aba1ee414a831f073a1cfa405c1dd00bd201e001807f0f8908fe096855f03be) (q (ReplayFast.packedGroup 6 0x10741ea484b8ace077a0dec5450379210e21884110ecd2106241849a907b0c7c214422b8a7a08aa41cc3b108020f222fac53d018a100405783e90bea0f2241ac31f09a920ce2b3811a905f15042ad482d820a03f4503482b82022852414c1fb02e606620bcc17902f614aa413c52b02f6097a231cb6d080610fc2fe860908c5208e0f38c5688db11b422948219042116422f8afc90432d6c22e8afa903320645b3845d15fd206622c845f1601205e09c8072836f05b40db481189062dfa406c3b30855202e5be8550893b120c24e4809866a0ccc4f146b38d66134231fc63f1012032c06c8acb099a2ab2404c80901a628d42668a3e901329b42668a86900f27ac06989d29007150420c88018482156a3fec095011a27a22c3c1c70b0d1fee01b80ba8b0f01142c381ae8fef04ac04f80e883fb07f403947f38136027c4ea47f1930613344bf47ef8076128c0c647e9807600523f2c5470a551f8613c821d04b11f7621d8059023d182e1fe860a8fb3120424d47d58b6e18423e8c613093502fe21883d4817302fc00480b88f9b0b441ee428d83fa0a323e4c5e70c4d1f162f586130932141c1e347c18a5e15a23dcc54907f11ed616b87b3876e0f623d7c2d707b91eae2f683c68ecf0edc1eb475585ba12923a2c1fd05151d0e2bb85e28e8319142a9473f891e123400a472982a605340394727883a11da392c1ff0e4705b40dc46b58a9e1ace32386268d63050c14d46ab8bfe191c2a946a789061352352c3b3085d1a860fe825718991a2604680728d0300d402e416186560cbc15481608cfb00dc0c6412f8cfa04ac097467d8cfa2a240998adc8cfb04c40968135151504be097812d1575181e61885d48b370f9c303859b018d165e2cb85808cf714bc0c6465d83d60a5462b809d04e1196e03d83370046012232cc435023d195621980f300120172014c02900b9194e27083528ca301f40118339009111c623885688c9f193c1ae836716b9193e5b2835b16bd192624a852a8c8310dc29885688c7f18fc06580d9158918fe51d80d314fd0ace21c856885630acc158852a8c770dec17b463586ba177a319c4d90ad118c612a812d01d118b6145828d043a097a314c27d00e5188e20983b717a1188622f838a8c3f0a84174461b8672011a30bc4b305ed185629685688c1f07642b4460d805a0102235c2a105d50ab614b8240822b04542b442ab855a0aac295423b825e177a119c2330a3a08ea129c08908d507ce1b081f283eb07d4129460786c623b2302c0371751180e1ad82ea830f00dc0c345f98c92187a2f8c6490bf1179e32486148ae319042b845df8c9e32ba2b5c64f0ad51726327862c8b4317242d045d78c1e18322e8c60f0c05173630785f08b8f183c2ef45c58c7618a22e1c63b0c41170631d86168b77195431145b78caa186a2d9c5c70c6916b62e385e68b57171c2e845a98c0e18ca2d3c6310c0915be328856e8aef19442e6450b8c7e142a003c577000d15c62b880068adf15bc003456b8ad6001a2d1c255025a07c41384599806e2eb212dc55d04b50f5e29883d6894b14bc25243dd8a620f721ecc53107b10f5629883d487b714c41ed455b8a5a156a12ec55d04b909662ae82588007000c5f3459580061fa22c9c0030fc9164600187e08b1f000c3ee458d80061f622c5c0030fa9160e00187d08ae7000c3e2450f80061f021fbc0030f710dbe00187b2867f000c3d7432580061eaa127c0030f69083e00187cc837713840ee416789c20d2a0a4c46f17410396236815c813b181c2e24065837623bc03281bb11cd019604e81bb02ce04dc2918517046e019461c855d01f2003c0cb8203041d019604e85230a2e06ec11b816700ca04dc60485610abe03940a4881906a1059e04e81bb02ce0c820ddc09d000615740dd813701f200245ce87d90f9a019609b86b1021203ec60480030f6631443d587af03d604c400f824f008a160c328858d0d5601943ee8363171a1f92127c0030382071c62587c4837702740018325037630e414d809d02ce000c3d987b9052a093c06487ae849f000c3e2855f0aba310c3d581df038e093c350432582ce1f320ddc5230a2e08f414d824082cf0c940dd856100822fcc0338166864b02846318bd481cb0394423432180061f22107c8d5099a23ea0ddc02b0ac215746334167823e1ac20a4c31f0e55039611488b8813b027461c80e510e21c9c0d6886f06c2052443580030f6a024461c886703e220540208863002e00a401781c30fe221b441a807b066e04c41c74149987221ac430812710ce07c404282950406000c3da86b3040630e44338863038612d42b940e581ca083c0a4809d0642059c192833f037623ea19fc2030a46145c11b84b503390c9604885610082308c0ae81590496108c09d831708ed059e0a483210122083c12a809d187232a4096855f0aba0a4414c881500820774005802b0052308c192833f044e21e42e0865102ce20b4404850f020219620b3c4cd116a059c417433f848e130c0cd4325864202740a4823f81220104005823e8643027461c832106050c8e0b5823e8643000c2c98b908607000c41487d8847f080c1f5420f8292027461c80030f8a024446e85610abe205402081dd005600a4611802f10461ff428788d906a6040419b865c83771334477414982920396480809d1872) (ReplayFast.packedGroup 6 0x7f62048bab063a1a945b680e10e122f0412f825b035622ac13e81fd0d4e0de43138b070c8e2e3a5dfc2c116cf2d9c2f783c6976b0cf45d44bad84ce1a72316c62d17892ea634f8a3784ce1b8219eca3706560d0c19e886697430e8c19545e781f62e6c1a185e6973728dc19546698d2609ac3344b9983561a9a1e6c3cd0c31074616081d0972f09ac330466f84d619ba2dbc5b70c852e462a38238971f21d438e4b878cae099c3324b678b8221ba315c4e50a01179e135869e8b8f09a45b341d18c4e18ac2f385c7093a074419d4b81843a09e412d4b6784d61a3a5b2c03300b90f362e683cc946f0db451b4b5f85822ed21cbc137027209721a1c33d0aba07740ef83970686183c19785150022097c5aec259027a03ca5acc2b5014e0052583c54509752c0621b853110ed2bfe5b883d507ae0aa4058801495fb2e1c3604af9865e0db41aa4929802a02d44944add80220cba56dc0a101690f2e21b82d1016a0f6a19ec33d087601641e583c9159e03e408e87fb03c52b3e0078011037e01c419743c980da01bc1e44acb827a0a2a2f6c7fb01f204721e5c3cb067917461de801487972b2c0d5831d0ba20f2c37e45d189aa120c38c43cb8766016421d831d0c4e18ac2f685d10d4a038408e80ab07960aec45b836d159d2b4e15d886e959f0cbc08e8011001a02ea565c43b0aba1f02562c8b7157f0c3c23b433d867a2a2e5418676951310cc30a4a8384ca1b4a52ac5cd0c3110be300842e879306fc009832e867b0c7419e8a5515061bf41e4871e8d6b14cc35a886887931574297872116f219dc3888409079221a4543c4bf0e390f261d986270c5617b42e883c89507295418e81ab150e1bf433b872108661c6454183fb073a11da543c6fd0e221c8420487190cee2a0e24184d50c4e18ac32385ed0ba2153c28283c98d4a040c1e44a7f8c8a155215bc2b7065d295619e84c70aba14b42b48343063a130c38f87190e3a21a431385e70fb205fc0f14a3f831a078a51dc015044a0efc295415982b211ea2f4c3b30d4a17a41e346298076063219ec33d13f912f60448cc4874f00340c6433d83620e5c1978011001a0aa451d8a3f03c60e9c19e81b3097a06321d3c55d0ad20d5428a83a70c52096a51fc3970aba01441a180730ad209f428a825a9477095c079813705350e5e1cb8a3786f214022bec57d079928d6036815e9463139c3c14a1d8a9e14d43844a09873a108c23b4a0785a61292502c67304d21b724fec67704d21b824fcc2e1138f0614252491b9236189a4c1c66d04d21b623e4c7c9093525fe36d82690cdd25de33482690da912f628081ff097a13da48cca5315021174542482183fe32ea22dc3fb08b6116422f8821078a295222dc91916b2116c57c49418a6e1b0249fc6cb04ca19ba498c931126f09a413086629267090c47a49318cca09943614919878a2a0c22d8a50818f01ec063459b8266166a480c1f11901094e1af825283e7020c0f948d18a4e096a086c1370219008601088d090e714c4439461b80fa186a2fac3b10be911b609d846c8cab10d432a48b189ca22c2427c431109d05d60ba89008eaf04fc3ab4079803e01e245bc43b116d01de03b8918925f157407b801101ea01bc197813d00c924b609f8b7292530aa41ed49238ace1c9a48fc38708c1246e323855092230554436490b843a08d2484c56707aa146c2ad46ab8d562db22d8c41307a906a60d487d90c2616c2482c00f00120632480c22d033523fe0b5819a91f714a411c48ef811e0182476c37f11cf0504228419382d2064a472c03701791276160849c91af09ac34e482b91ae20ac56948e388620f5a470c5390a6a1e921f6c3ed17a5237e22f83908053022c01448dd89260052462c25f051d22ae0b98bbe8ebf0694455475786ee11423a1c657030219ba086c10d01e513c621a88c487fb0ff43ab83ff0ebd0ff61fe84030eb113be277807109e115de19c802300fa0d6c15087430c3e175460385770bca0b0c205838a8e870ce4011807d08021014161874307151dfe2008405080e1dfa46dc43b023d236621b83da8b6b144c28683f8835f06bc2da882291af041407e8a0880f3041403c80468c6710cc31948d58a4a0f6a003c5ad000d234e21b83b707b523460e78048919b192c2aa45538a6a154a464cadb01fe2872462c4db0ad1230e4e38337129d22f6292851907e922e645c8acf0202283a45cc10501fa281245bc4e100b20d5245ac3e5153122ae0d38b06914f0edc1fa48a1937203444bb489d819225da44cc899019e035451b48999496032c54848958016065a448c5250a5205f2446c0bb016a222e21c83d487b300340098b7107b1221e25b8638910b01bc035815e910701ac03484f68b0f0aa419440c783ce161a04fc12b013e031a440c29704b10ade1de82b70a5507be00580b4832707bc0c9487d882e2dd423b46018b8a180243dc66f015e1bd243cca5b14be0f9451848778aba15a243ac5330a9d21ce1db85490a5521c62108bd090df120c24c486d886a11ea435c289040a13c2434c4e7090a133a433c4e100b2077a432c2c905b60052431c4df03bd21860578838893f060424f485f81560f2242ec85d13fa0ccc4fc485d866a0cdc55f47ab85761eaa417c419105d21661ce847e8a170b0428588558b9a0f1a428c31f16d90d4621d8350909f))) (q (ReplayFast.packedGroup 6 0xe9626784350aba1854271821502320e943ac880b050a1ab426784350aba1854271880b050a150c298860118111d6626784350aba237430a46ad8bfe11e2300c2d114120e741ee83ed085731b418d43a5899e10d42ae861509c6085408c8531074a10ac421892902120d1423f442b899e046421a855d0c2a08542718531074a054c0758455072a10ac23f45e9863a13521d2c4cf086a15741468923029a0e922e3c24b0471142e08481ca82a710d40a9810908f110ae08487cc883f0de40394215899e046420f81b882a70f741a284768233054c21582150a2a087408c86fd12160ecc24186c10a161bba08cc55d099e10d45d4842b0a2a15a410e84e30dfa0cc408c86c088572ea42e386fd099e1b042f4811982aa10d4377839d08562444384843d0231171e267815504f20a6a285c5370a1510660628ab2874b106408d415382a60e94390442b882e216220cc4350ad20d2443643a5874a10aa1f4c15507d10e96267843518160e921f4c43517e50e96267821d0a3a108c40041b5882e072a0a9c15308561eac0da42b789c615a20dac3e902a610ac26784350aba1ab43b5831f036a105c1d4839909c60cac4958568836b10d43ac81550f79054e1f481530372133c1ce84cf02f7055421a87bc82a72bfc26784350aba185420c815302aa11e423f8447074a0d2446d80bb0016171c13d829a82a72eb430084cf105e06242a084190a5a0e7426784350aba11fc23b8153029a111c15b817b02160d3415d886f0c32173463c417b84b621d412f822f02f606d2300c803099d0fa61f4842b0c021eae2f487708c030fa421586fa8bef0604349442b8c02133a1f4c42b0e410726075892282330ec429e80c503920fa407085f7023217ac42f442b899e10d4605842a8bff11541ca847e8857133c5d68bd50a860ecc21a839d14122fcc21e813b051a1154070810b06ee10ac1a687ab0bfd2f562678bad076614b45ea80eb086a0e745048bf308aa042c1bb8bfb16cd302e0aa8bf388462162466c06b08a9180621a855d17e618522e5c3b3076a1dda0e6c4e70399133e46685cb0e3110b626786010859237631184e289231514295849111b90ff61fe875a919b23343884bef85960f6a466cbef081e233434f4c0987ae042441348cd89062fbc0c088cc980706045be48cd919a126a3b3c4130ecd2fbe5f787208eb3099c3ac4bff98d60e2a5fdc2bb069923362e088cc97eb05a40d7c1e7035d2df62a78b7d1081242e26c8342839314f406281c90855235e10e88d712152bfe0078afe8dbf1b7c3ce4bf38992138a5f7cbef09921c7a5f7c20d0d3d2fb60c0869e8f9310e449441cd890607140e687c909a12f9e63d879489a3120c2684be589ce1c72413c55d104e21d25f1c4850a76139c5f0c191095907260e483e8921b0e4c4864b998c02133a1e0c013078117be5f086da8bd30c7c1608c790bd217bc07085c51732097a5f0c2670d2d2f562ae887504be003c5ea4bdf85620bda5eac013078205e25e9c3f307ea0dec2284bc58232046c01880ba923714cc48d886897830ddc1954bbf877a14aa5dac36d0655287611782588fcb0c7c434428d84be0a3412d45cb898e172a36fc4e70f351ad61bb83288b971c8436f87110b96102426286ef063e1c7c35a8a868b97287437e456b8ad6172c16246b38a5e122c3f242e18d66154202ac43b09ba003402a82e106a52ec62078780975b1a4c13386d497432be412c41b582fa06d40394b8f8a6e14cc39c4a1d85ae28725c3c48509ce134250ec4c714392db621f8708943b10e457e86df0e42287437fc40f080e1bfa50ec7210e22287432285fd0dde214642887088dbb1a6c13386dc9103220408f4b0795f2096a57fc0ed10e91136035844c95f3088c112801486a72be41a945b1876e10e42d84afd876e16c2562c151053528de10e823c92530edc20a83d4924701b40a08bc49017150c10e8259115608f236fc52f0aba18b626e8b828be30aa419641c98be217fa0acc4c902b21c820dccbad0dbd0566405832d056a0034008801306560de41b6807103920c740ac84d70c5a06e43f0892908722bfc3888afd0c8a17f45b6892292530cac1bc836d09ae118e34f826b0ced0566405832d05520ad4009832b06da01bc03881c90a6215740ac880b065a003400981c9063a27f421c8aff0dc21c440a384631247104c38448d791560962355c5250a361aaa43ac25f1762096a316c431122224a20acc43108f605641ed81090ad2136c0dc862c90ab136c43b480b8392136458046ab832a12ea0acc06f08620562352c8d70ce9191e5be854e8c4f0ea449145e78a8a14aa0acc06b06da05622e3c073037209f412c44d789b6140224ec80b10dd0e8e20186aa8393072437e41fd90aa18620e8c5c7170d013e21d804e839307f426d84d90ace074426b832b06da11dc1fd831d0dde1c6434f82c10391074626481fd09b6135c26c831d0e421bbc38c87110d3e0b0420481c987660f1c0e885ef0d4e17040e4849c868715745c141fd899207f219ec36d174107f619e81fd0bce0d0c21983a308f61a7c33b8155146d0d0e19e81fd0bce0cac1b6867712222ea219ec1fd173610cc1d18ac5068507f626285e7067a07f45da451185821f120fec6770e321c8438883b308122efc3778511087621dc28a81fd0bfe191c43a84c10e39) (q (ReplayFast.packedGroup 6 0xc6440a89eb13ae237c2f28c0705d60a9c002433b86b6174c4f442a7824a274a0e2c4fb01120d6c0e282eb180e17941c884570eae275409589d2838b0a7c5d1400583da13ec044835b198a0a9415082a7000a02241ad833b0bba16ec26a81c50aea09840d746b58d6a27b2361c26304ce1b0a39cc7650e9e09bc39c47358e6a1d8c137874a93e72bd44c880d3152125d606980d901b628ba4afc95f019a25d20e1c1c3038e27ca14ac2950f9529f62a483f294f7195c05786929013202453d4a49949229f419b89e894930ce419989e6948b1f3c15487d689730df425c42518a5e094225cc8cd0972004c17b48df86b6237a1a0c03b05c90aa601a852f0a620aa205ec03901790aa61548340926714b449949c78a5a090c3e3499b8a5a092c3e3475d84be04f412c4747815e19da398c7470e6209bc3ae4949870e1192415c82b1491072e20e81ca91730b5c57e47af886210743d74429863e2e64214483789c22e0a3fac8b914891f363e681c70386251a3f8c7f112e91f364a481cf13351f0621087cc8c8f191c437477b89be1f02387c4df05c6271a37ac4df10ed17de2fb86f489a709a433543c5819a035c41b83c5081a103c06c80d7015614bc298856309a601fc40a870f0ef61fd443d81e30a6217da3fac07f0a5a0554585824b0ffe0c5c18488f10aee23aa3bdc5310de51c3e048877b0fe9134e06c80cd0f610f1606c80d70a5a14c426983c50e1e1bea3fac041102a00bc44f477b80fe20543fa8317061222a42bb88a2878b02ac296853116160f1437d44d38ef6134a585c52d1682092c5854b4182aa196403f87b6961723a418887c691c30c0423b487d82aa11e23bdc52d081a02bc33a434186820b92387c52d08161c3a2a3c44710f9141e207877a89a714b429886fa804b0094470442f8a8e08f2216c42d063e134c283842e885b0c7c21649978a762f82170c48509ce0b82434c4e7132e21a2159c53105652bfe15a832e82a7054c5ab47c58f8a1d02567c09102b50b7621b82dd07a91ef609f87bc8cfb05ac33e4acd8a6a10fc5dc48d588722352529c6270552019241ec03907a90ed61da883c949f14dc2a84a4d88720f6a501c43707b90416082810101fa2832082ca03020a2b32522ca4513c929264f58a4901fe294a521ca4301fe2932522ca4f01fe291238bc1810e2d1a2e35e81810d152ace10284f29143228406d80cf1565237656780db11b92b3e4d380d112e129d600780b494e710c4436424f925e093a513c2a506c20baa186c30d08fd16ae2d58588944305cc0fd8196941300ac05d437586ea0abc17b49f985521ad24dec4db03b92676101819c932f0ccc27e4961886e0d5246acb7107a917161df83f48b83120c2e085c511aa126a078c13701e124ae5e7819a924f05d417b8bdf002608c40cd492386ce187a485c35b07ca187a2e9c0930282174a480c36118bd238615083c5058523760678a9c91ab13440bf81ab03b9136626f88d509490cf619584d9067a0582466c4b9074922762198a08913304b448041c980b2072243ac4e113f11d5626e8754804301ec01046ad8aba1ab232ec92705122eac032434f824e19721a6c34f0ace0d32436c41d08f1217e02681e290b301b403784f28cb3055432c4843877603e2417c06914691da608f811b01421fea215c42b0ed103b600a80ed160d209e2a48bbe829b23840a6480b84c21a32401c899132222744b0461b8c360c9208cc55d0231200609c828b02bd1ef60a0825a8f571eac0e181cf14411eae50c81c716151e4e2b48c770235186e5f5869f038e15ca2f6c0230c350f261e48acf0bd91e1609e80f88ed70aa400a4759865a123415484a48ea7098c34f40d581aa294c4b480cf1479035639e898101aa2a5a39ec0c90196265a356c013001e03e45f8806f0c4f0cbc0324601856a0ca22ffc0671199150e100819889c7081427b442b8ea609bc39e428d851a29d21f6c547078e14aa1a4c349133a0694582428b80d2019c14543c7843e088400a43a5840606621cdc505078d0d260d381a113550d1621c8b71002a02c41eb42b780b20d42146cab9019626f2112c0390175028e05180a50a55085609c828a839310ec32941b9849608d20a9c559168105362998790823310d42b4410b899e10d400383fb1752055442c409b8f0a10043c940078aba133c21a81190a62001c2b4809b09c610742678155086a072a04dc4cf083a157426784350a6215a40aa847f08f20d141a481c907aa046c1db8152800f046400384cf086a14a42a183d507ae088c0598225003f0b1c00a40078a86046429884cf056e157421a85690372001c10a839b029a189c1d4845506f61554322861315a610ac1ee40078a86046426782b7037210d42ff84cf0a62242c2ae84350ad213e457f854d08ae0e6c0a683a5048a0a3447183dd14e6189c1d48ab302160ee41f682d9013611545a48a27065a00545a1835700fa007c5a38163054a001c1c842158a62133c21a8843076e152410a45ff90860e940e542b7823214c426784350aba0adc2a18119099e17a621a82d1073a2f441ee83b9086a11fc23b811317460d322a1c119083a133a285c1ab0bd108562858826837306e426482148737133c21a847908fe07241cd8454842b08540dc4153886a17fc0a943a5829a04241464215842a0e9428e821d1001) (ReplayFast.packedGroup 6 0x146c294823683f722844f941f985a2280a0f8c4df0949071613386ae82e7050422940e989c20ada072c35d026a177a053c205102d02760428172812f021c31a408397560d32002c5d9010600143f980968107001404181eb13c207a44ed85a90b91020e041809d047e279204ec9d3000a17641ad81fe810703944ed808313a617644a180cf13be275c11782ac810717644a18083013a0014034857f014e276204ec9e101ca02744ed40a78bb20cea04ec9d30262001403a80690bb2250c60f8c0701d202744f181a713b2221c31c89e5094e048a04ec5d9128602743f687eb13be08b4118876302d60aaa041c1a513b50016053823f13ca07144f185d91286001410189ef0fe627a41af807105ce0a8418d862f13ae274c0418c0705d20f7c1f3846d13d907162ec8943034e27640b587ee800b0014074c7f313d100162ec894301d227941ad81c5094e12d44f781ed09f6069c4ec800509d907162ec89430c721d8a074c0e9038a0df40394199979e06620f2c02f008105ce0f68c1e82470d6c23540e982e61672041c0830402080c4f089ef0262208a04ec011047e279404e835706c1027604e80a781ca276a04ec09d014e03a44f687e913a608044f0813100e2071409181f0814f03a44f6809d03ca1fa44e9820113c204c40388099001e07140918898813b02744ea80a70022002400787ed0fd6065c0cc819f89620fb2074c00f01ca276c07482010e9603944ed80e90402274c099823f13ca0f9c0f280991836003c64f819e81d3278411f89e50132274c074813307ce07943f48c1a81d303944ed87e9044e274c099823f13ca0f9c007819b03e2065a072c9d3034a169c4a1409d847e27944e981e5025609c43f484a7013a09d44f6409d813a27840fd81c50fd207e4039823f13ca274c072835b054e07fa072c09d13c207ec0e287e903f201cc070801100120394113828f15f203a2072c0e513b6274c09587e9047e27940f2809918360f940d282ed13d5027607289db13a608a404e41f983f227bc4e9812b047e27940f2835706f20dfc64489e713da176c152427183f227bc4e9812b047e27940f287e905de32242ed827106f20dfc4f389ed054b0a941f382e884e307140fc89ef03f609c2177c1fb03f227bc0e2835704e3220c039409d83f61fa400782710b4602741f589dc84e308fc4f289d3038a0d5c1ad807313d2024c0ffc7fd1286033c4eb41fb8fd207e44f780e513b6274c11f89e5002201c410281ff13c2277411483610b4507e611f89e501ca13544ed419f847e27944e98099038a01d4041807313d20dc41b689ed0b36279a072c7e901c203940cf800f03f207ec10089dd13c216cc2d141f981ca07e20cfc23f13ca003c0e2835706d20d9c4f789ed0406067c039822101d302a41df85fe81cb003c07282010ba6065a072c7e9094e278425a89ef05de08fc4f283690b462774183809d847e27944e9812b0132079460d83e513d60f9c4f68c57013a31f4600834f04e203a44eb829101f603922d1c23f13ca274c095809903ca306c1f289eb07ce27b462b809d18fa300431882550b4603ec1a7829101ca275a177c23f13ca27bc1b489d302560794008800f038a089c3f48197191201c42ed832f13ce0a9421382ef024627b2183c24d18d108fe4e9823f0d46250a11fc23f060e1d944eb4899983616ce113819a86c30d8419789e687d709340df41f9801e06620f2c89903ca003c0cb889907d627bc0fc85b287d722640f2800f07d522660f489da82e727bc0b989dd175613344f3482386be07e460f480784b203e23b2c0d113d51a8e18288068107020c04386a2838b07144f287650612250a3b2c8070eca07160e289d285db0c644a141c585da275c067894310460712176c7f313d20d6c17689db047e04dc09d8139128627544f689e101060f9c0fa48238fe627a41ad82ed13b60f9406889d7047e04dc09c894313aa278404181f48fe71fcc18b89428fe70c4c40347e9810a0204351c9d7047e250a2ecc5a713a516ce2e989e08b3b12dc0cc42ed93a601b42ec82270b4e250c2d980cf13de275c3b18137027605ac31c87f313da233425389e517ae0f9c1b3859d0bb60bb22ecc06700da065c005816b00821d8c4a145a7847e275c06881c4888b0f8449184450b4e17622d9c8070c5e275c3518137027604e44e989d513da27842d989db010207d41f38765860a2792351c80706d20d7c4f282ff13d116ce06789d7100e020409c89e103f204ec4f6836b026e2754090806d0d46322464885b30eca13b4253819d1052089c44c89dc8ecb13ec18989e88ec7069c4ec474b844e065a35ac37d05ed08fe184823f13c907c625381fb13ba07c460384b705da279225ec4fb097918be06789d28c0705e40df45c993be22244ec41f183e2307a155c2ab0fd116a6048833b834e250a153c367067627b211fc23f13b620540d089d8847f0a9c11f89ee854f0244020831113c60a9c1b4800d063227ac18b861f13d2301c27d80890bca0e341c883311492116435a42a793a60f940e2c31913d5001615389db011217242f0862f180e16a41b48391000a129c414863913ba080441189e10262274a002c3690c06334c176800513ce110c0e289ec8bbb0ddc57f45d3845e277a26ac1a1034a27644a182a7062e27a2153c4a906d2022427d81a51286))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2406288470d5123de20b84f1926623dc27848998a6e153c322861308722bf4405c2bb10de1c62323cb7d0906191c0bf82bb0a151b263128b7d0906191c288817f05761b9428580070d911e2e20e884f07720cb45a3831f0dc9188640581d083fb10240fe410b8876042a09ec0891131021e043862081eb04f407a444587721e2a1e6c55d147504a60f683cc812f04a404b436786ce1112310c35b0c4127062f7867f800e1b0a285c9c10a160722336c269028e19b2276c4ed0cfd26de006805700720d4a3bac3fb08fe08c2386c41d0831113e267844e8a0b1c3438281470a0905f60d9817c8cc7101c20687748caf27bc32b82630cc513ce55780d3136d0dce1b984f28b7715742dd4a2388261eca4fdc2d106a927de05a8015058e237a201c40d080503be008800917422c1c0d880ef00e50bee1f982fb07f11cb6299872c8f0710343c1480b899e1b0a3a9c7530da515162a282f50826229a365c14107e11a5e36582630d2d1b0e361880b0d1d27ce49683f093df09ac132868c8e5b14d429b872c8d371384320444f8d36098c36744498892113a248c5310921216642c828e8ce71a6c135867293db20a40ee49eb806600dc08f4827802a1cfc413411989be04624f4c69904c609ac36684cf0ce11df6206840f0ef9279e636847f0756304a4f2c27904951d163a281dc93c701a403883ac8c37186c03249e188260fcc0a08bd28d931b5c13086c88ef301a402e44038f02100c3bc49df8a920edc4ec49dd88262bd24edc2c706891136033844c854b087413c82a50fc12766298852b0ac20f5a4ebc283050a01ca4eac05706a5078603f81e093a7077444181de907b20f41eb45c9880e17224c6c28100e5113e1db8431089d253615d80bf882202fa227c411089d23761238c2c8c23016421d811a8b771aa426744d18c2216ec2684491876e1242461c8dd11862b940698a8c918723744c646af8d5e0cd41998a228d5f2cfc19c8a2489ab1354461833306722532314cc730239154e5d286288a0b10fc2a9410b8186042a24cc4e10c2907f616086af0a0614140fe84988e8314443a0494b881a252a4e0c4e100b207821e0c00f0781252e2888a7e859708bc51041c38596070a07ac25701e9135626a894a85870a8416149bf96862c9c2548b4c935f100c566499783421efa4b1c1a112b91f36185847e855b103405782ac8f5725cc0d0897080871f343d580d30085254626f82b28ab7031454b453f861e12921f1c3e315750a9e02c82a687a7109457a422587a60892244c53f0ab5121e24384889287069c4d7476587c62ae20e5c431039519be337869687a310e41ee40a38a62028c1e8876482030cd403b40fd81fa040407f8a5081fb001407e8a1292472db438848fb8956189a1acc359066a0e2c635804891db1074472c43107b9237e5b883da90bb0a8442e43e391be0f9c1f18b4e91bf2d441f28b5290bb0da460c45bf811213ec2df44b190ba12c446f89fa8c7300b40208069180a18e246fc33915850d7e1ad835f06b22d82466c37f08a922661af84fb0721221e23f813b08ed10a624284e7085102f647280bd09490b8629982e0910700cc0c6467584ca19d2303c0d315d912f63ca86070ca10f361af84bc855b0b041e682ac90fb0f841f18ab6904701642708352902f0de42c347fd877602d216ec2dd0a4a1d523f9c31706a917ee20485fa8fdb104c05c41f586b207d23f5c96301a628e23f4c0d112a91d1e3a386fc8ec707fc1008762817f0edc05f46fb8cea02bc37d47c58a4e06623e0c07b071d1ed628e85150a4614a430147a78d92099433542b784420ada085c4970215001e24b80068bd310742f4479586b6187a3c5c43717dd186e5fe861a8eff10dc3e0477788261ed20a6c54d02990d8626d81e28677044c19d434f82120d82042c085069d1cf6066873c8ee706240c6816d10951a0604686808ecb00dc5e44111827e028408880f28ec7146c47d474b862e0c4445b472784020672357c2c108121f12354c4db056508ae137822a8d47133c1a1c4e1068515ae30181da89131204244856a8c6f125c2654553976e154a31ac3df089518c649683f4832b06540be422b842e08aa317c435178d17fe21a887c8bf310c439340c389c221da060c0c301822fda20cc4070831113e22780be8bcf0b045af8a55093117663d284e70f4d174e2a283f48ba30ea421245c9881a1de20e1c43707a9010e02181c313ed113e227847684b3122c2f34237833a080412c4199846e08e410081988b672b9c2d5caa1019e26aa2d4c6370bf2265a2d3c35b0719168e01182c30b56011a2cec189031a136c64143b1876214d45e6459b86fe138a2bfc0cf01a225420dac1410afe23b41bf8455036a2aca2bfc43511d907be13a8495178607ba283c4b5133913b613582690d5113564e08335137d12c642e8abc8087010c0e181cf153511ae33880af0ded01860468060885f0c9c5c4831a87db02942e843eb814203ca1b0c0a1026e03ca19dc08d060f00c402e42ef85de069c0d0898e85df26340d28ade85db0e1c27e42b78fc209e4414823c855b0b0424c42ab85be2362153c4e103c50a96455842e84eb004400680b484e31be4057867284631dfc118840d081e1dca11fc40d0a0d08c63bf878b0efe102c3bb422d887e1e52114c137159d080e09f80f883ff) (q (ReplayFast.packedGroup 6 0x1992171c67f02870c7c0a182d7086210743d7884f097e146c29483bb05c609fc1408471816a002c2a1853d052e08e2171c143056f0b5c427852503e2146c25f82b7063d0a9618781f0829b1a1c132874e82870c7c2978143029a137c32a81dd0eb20a9443f848f0a7d0a9614d806508e105362628143082e0c7c152814d0ce619a432b85550fc2191432581ab05c217ac312857b08d620e42be86850cda1db20a1c31f0286137c32a81dd03c631a401483d2859f07c4247887e82870c7c16784c5097e0c7c32b82990536155410e87e10a06050c32681ab0b3e02e433982e108d6297c53481a301bd0b3e13c8656856f195c5c082b70536053c079422b85c60b3c11546c9886209e45c0829b029e2dcc471883d15b5195626f81e304f20a6432a829a8d8f10e400480b30c510a961528656832b087c0ca46bf8eb20192357c30f0f9903b616d82c901d91a9e1858abe89b310e40f880e909b11a362678752863f131438f868d0d720c7c25f891b0d7d1a362db8a86853b091c14e465589be14bc43b8681029e055c14b81f10caa234233fc40d0cd119b613588690d310c1e0ee830700d206fa332c40d0cc919ae2ff8313122119963c182e10f0d140e4148a1c855b0ab420685030e8112be25788bc8cc701fc18b834c861b01fc0ef406180c223bc23f402f805e2e74186465f8ebe06844d644d189a22102324cba50c91191e5108aa88b6f293c2db8be28a7b2dd423f453b8a761cbc29c87368a7714ec29e878e8c87056c14d46338876208a10acacb042a046a082c105148600121f6c3ed07e512b624084ac82bf057c1a545ef85a2258204dc6630135170e5f3879c8a9f08b4273854e89371f5424d426f8e921d8413787328b7b01a403584f48b5328c43c3454f8a9e1e6a279c4f3167911f622a847c8ae3112c2b845a58bb221aa2b8c5371695153e21f87908a6f1e7c21f87968a3b1474294850987e60c141fc42b185620fd2092c12506dd14165d583f489e329244048a7889db258c4ad44d393fe15fc50a44199592032c5424409964e034c55043d387a606840d289a687a7250c58443ad962e069c4e74397834a29a40658aa882b701a4036815a8713081442c42bd9366274426689c8845b08b43ce4269812a0eb2133c5a905d909862188423076e1504494824585fa0fd2115c73f078e21ca111c533047d086e1998339145507462048464838b0034197415f86ea0c6a0aec38918f9056611181b304be1d741f540078d82001c206815902ba2eb20acc15d000e101c207815902be071421888b9000e0574203815f04ce1a520e2c1c505ae16c413482670cbd057e0ac8007081e101c0ae826102be10e427641598a6e15443228613043608ac003821b080e074426980fb0a9a09142f481588437057431041d1800e103c203815d0db214dc2a886450c261b5c05f82bb10de17ba0aec1d1000e10344bb821b000e101c0e88537086205742a8864b0b860af445c84bf098a1c0c5f18704857b14dc2a886450c26134c05f82bb10de25fa0aec21b000e101c0ae8261886222e436b415d8436001c203853702b9086e003840f1306074600381d1042f103437e41d1800e0fec21c81d1042e0b5c3d7884f0166149446a818303e1085e45c86fe83a310e400384070a6e154432286130a9a091407d81d10bd208ac0acc53704361c0410b81588457202c05f421b8a6e154432285fd0e021b942418159093a2dfc284821b04320aec01382bd109e15c41dc85a5065a0c7c5bb87f71561074620785370aa2191430983fb0dfe0edc1ea82bb10de1c2a0afc8b90eb5057636d86d7129a12720acc5510c8a120c24e863d05760572003c6c1000e056429b854f0c96170c5f18a86823314bc08c4007800e1c7a0acc9fd0e3214dc2a786450c4a056433f86470a6e1bf43a086ee82b3056429b854f0c8a1894323867e82b314dc2a7854d04920564322861310de0aec05f870d0f1505761d7884e82b31534124800702b205740af81d1017219b4525821104e1074605c815d0db219940a286d5015e292a0afc15902be1534124815d0cda277420c415f82ba153412486650db2051457a841304561b5a0acc6e1000e18840ac82110a6e153c32286250df21c543a086470dd9056644c82110a09051e4ce850081d302cc058873e800f1314003404d916e1dac07440078e321b842a68249000e01340a3854d0a6e153c322861310820564134893712ee15743a08667082e24cc3194159849205743368af50632069c4c841478a6e153c322861310de0aec05f815d0cda2772026c9c10dc20744003854d049223dc29b854f0c8a1894323826102b2013437987410dcd013629b854f0c8a184c312864710de19342eb814718b2119421e804c82b31b1c3a086c4809b056437782bb06661abc3538af3009a06ac1cb815e83a3001c29b854f0c8a184c43782bb0b61001e370800703a214dc13483d3018a19aa1e9c54d04920f4c134893712ee21142ae87410c66199a1e9c15d0cda0f4a0e8c531083210c449b885503a110662a6824902ba19b4269822b818a2a42003c6e10a6e153c32185bd0c8a211c346841909e2001c11544f18a9e192c2a6824909b613c42e8862b8c56170220cc5370a9e1914346854d084a1062346c6c90de110662a68249083108ae1158c030d19211e2a682490cfe) (ReplayFast.packedGroup 6 0x14660c281830029140e0468b6489ef16242d685850b9e301c15081230b4e0b1425384f90c6d13ae08f811b01422822274c03b006a078a26ccb37034a273a24fc7990f19127626e8a06880714bc2014493883a07e2246c39d13f511c61e08ba488c7118c23881a10cbe0f944b9447193420f944b844638ebe069c0d288b488a722142de8a3509e9113e06c8449834a035e0698a3281ab03544ba84490e7a035c4b7444992ea1fa44ac4445962e068459b43e390fa0f8a220ca6d1366032c556428d851a1fac06c80cd12f1103651081da880713745bc43d987660e9c42743bf836606521dcc421179503f607e8ad101fa20b452343b58a5e149428f848d0a920f1c0cc43b389be123c0c184a4874f14943878b70873709d41ec436184d20c6a1acc54700e502a611080a8869f133c23143458d5a2f1218fc43b09ba1e4a15fc16b057d0a96294821f044220f41eb82a501690c1e13a844485eb104c15282e381660b6452642df83860d1416f80b307b90b6e33a86d085ab1a7413186d0859f1dc41608788859305e40ee40ef93ae03ba054c3bf0151014e02986c6857f0e9428042ad80da01bc27b42a593b62352141cbd10ffa07e2056c0ad000d08662068bb0809f0e8402740f995ba03e2056c0ad0506086424b8867054e2414142816d002a0b543194299861e0c4c45b421984321a3405642838506072a142c013074d08662a688dd01590746307876882bb06240e5410785a20ab2081c39d08660b442fc841d109e23b423f85dd17b60d32056c285015a030e21b853108c6030c54540ad850a0a9423184e109061c4437e867712821b045bf8551093a009c322864b0c9a0afc2f585fd0532175c38f85c109d213ac1d985fb0c7a040c0568107043220342b781d108820572152c285151610cc2ae854d08c613842b480b90e8e0a92156cb7b109d0a961238824853313842e084e5073e135a145c40f08c90a1604f828382fe2504408423f860e078a04fc1cb13f901260248597013d08d620e8431052e050423f86af07322bf422a4195892606520e1c3b9038508ce1db89e08447113c33942158236047c050878484031f7c0d388ac83fb1a8441941cb839600a438c86ef042a080438881fd0dfa103c2aa86450c9a184c2eb82230e3e247c43782bb0b62248a111c9bd06c21aa42dd8c6900fe2072100c21500521c64377843502aa08044a586fd044614d43848449047e09fc62a4223893a154415d8645017e17f4384886d087a0ed2100c9410402127416086fc842b00a438c86ef039619dc10a8711081e05142aa864b0c9a175c4a484650e3e0e0c26d862a842b1bbc33b802915061c6433b82ad0dfa080420e86c8840315344a086c1048e127415d80bf0e1a1c220f8c7bd08a5072e34f81cb0ea609ac267867683971a7c0f8820108c605540e5820d0e3d080637e869f0dde0b0424f86190b9a1034160839b0e8107fe43b86d283e300a438c417d85ea105c2e94143848e0a6208cc19d04020a62076c2050535017e005819a805312fc119811900520b5c26c4029823200a418f852f0a9a088c08c8029063e0b6c16480ed078e050c1fd805f0a9a08d420140ed823200a418f852f0a9a088c08c831f0466050c1fd805f02fa003c0768285080615241df8bd28287046418f854d005214bc11182cf0233017c014862080bf08cc21a8029063e153408c82d7083a1ebc42780b30496146c2928529047207c4455814303fe1d8c145805f0429050e21a88d70eba097c14181090a790466014831f0a9a0a941fd82e302321724297834f03e2092c0a1434f85920b6c1e382358a92137c17e89ed049608d43658744823308cc08c82e380521b0c15283fb046600a418f854d0b92152421a824b11ae0a141418b7508fe11dc2238728854b00a418f852f0a9a0a94171822383e2146411142e3854a0b3e014854d09be0c3c188824b161a26e40d189ed164d0a961528233086a00a429786f5175105f626f821d05b6219439f89ed02f90ade03e8358854b00a43614233805227f2111c24b0465050e2a48232805312fc014822305ae13641118029063e050c13f82810d1a08fe21c8155083a14f2074c52501d22932111c223063e0a94262827909be078c0ee823f00fe06ac414830f0cca0f4a152c0290446137c0ee81e300a6153462a882900fe0c7c152842504620f4a152c549054a07c416483c704790a962a482e28447050c18f82790ea5050e0148c550d1900a625f802905ae0c7c0a18279047e195a014c223005108fe26f82cf03b908ce292851f0f8900a618f814304f2195c26f81e303ba00a443f8c69091e0a941e942298a3208f20a1c229097e0c7c0a1823f0465050e11482d7028614bc32b84df03ba07c4292851f0a32190c301423f85ae12fc10e8b810a0608f428d8519094a159c14d834f07b508a625f8229044713140a1867f04461544322862509be1df411f81dd03562e1a114c4bf045108ce3f08829046508a614c831f0286131415b84df03ba20a42a68229084a152415282e38a4e08f215bc5550c8a189432b87e10ce606ac5c389e8845308a426f81e303ba00a441483d28453050c18f8657043a2e0428183d304520a6a0a1c31f02860fec15b827f05020b8c16b84310f5e213c25f851b0a520eec23842b7856e0b8e25f8143098a0b8c26f81dd0356))) (q (ReplayFast.packedGroup 6 0x2e2000c06f15ce00045d7804b804201bc573811314c2014403f802180422c7c02589ab061e1022025c0f5004301cc4d58a1b0042173c03989ab1436012c010c3390b0a179403b802104a607040e38b0500aa2caa025c9ab0672008c6038349034e012c530803700f2021c59083050811021e530806f15ce0a841ad82eb05861e5416285390786120405b87d102122a8430e8ad9025604a4256407994c202640508aa108122b640958129060a2c84150835b05d61e541628539090e126c256407394360c641848b270aee2c82037c00101f226ac55080c918262982036c3390b4501464d5804b81962a82023c33917fe17b2000c001135601bc204400180020c2459040018116286c0378b27009601445928073163e01b40288b2506b60244573806f164e021c2f285e3180e30c4023800105d20f9455040478116286c048804715cd01ce0488ae70116286c0288b250672021c2f28c0712162a82037c31901ce286c1828b21009626ac2d5806f069202540bf8ae700a22c9400c82a100e616142c48c070b9e16b43ca8123058a094c29c84ad0faa1f62039c06b00a22c9403a8077041a169c2f28c0708da0f7c3ca406f8662012c0738a1b00a22c9419a8b23067227e458f406d86620cd44fc8b22808f01d4033807900da011a025c051164a2ca40258459164e01bc1828b2080df019c034806b00a22c94594845d15ce1a2450d80731646025c033806900d60144592845d15ce1a2450d806f00ce01a40358051164a11745738689143602444d5801908b22c9c1ae807500ee16142c48c070b5a0e34105838f08861e5404ac30f163d01ce0288b2508ba2b9c033806900d61a2450d8091135601cc0808585180e10fc480407380d201ba025c051164a2ca404a8b2101ce286c0258ae7012226ac00c80a7164601cc10482b6814f02444d580a700a22c941ae8075023a0e2c2f18349186201dc0e081c700a904760288b2500d6025e19883390b0e2c7a025c051164a0d7403a804b012e178407c838b13560ce407ac311163d012e0538051164a0d740f581e7163a2c6c09085e50bc6301c618804b164624041f38aa080970144592807500d204740108b0502da1c8c65a81c104ae03d4025411d86620ce408e412180a22c9403a806b07160cc419a832b1645047640b8b1e81f300f42d540a796560144592835d00ea07b409e85e10bbe04cc55040959652029c04a8bab164503d607f8ad8812b0144592835d01f217942f185cf1862014459281eb03da079c58e8b1b023a286c04a85ed084e03ec07a8ad8823b022c4d58051164a0bf458f801d06660a8c16281a709a103e60288b2500ea0e2c1998094814f029c50d80e7811602342d940a780a22c94594835d00ea2a8409985df0bc20e2c19c809585fa2c7a039c9ab00320144592835d00ea01a419a82b7071607040e385e106922c6c11d80e5036e2b6412b8b1c80df07040e781c7160a1c8c58d406d94c203ec07f83eb15b101563928b1a80a3024c4d5809515ce036c1898b26807f09c437d82e108d5004620180038ac21574026833109be07040088c6900a2060c25181d310fe32d4329835503ee0c741c183170006160c12783250b2a0da4011803f0f810146291851f0a2e14841698344802306ec26f81df009a00440288be9062e2e3412786790b1901460088051009a137c2b084a30a3e21d40e0834b00aa0474020831d049e15cc2c78003181e143c2ca835b02d20de4053820f04aa04b40d7405589be0134272850100aa12ac07c40558ac2128c26f834b17560c74028804d0a3e21d4198804109ca145c28f84bb0aba093c2c780030a1e01b427d84a90e990046028851f10ea004402080bc8023013426f851f10ea004402881c100aa01cc2b084a306960c74037811d0082093c2b9820f0b1e039c001850f04aa0d6c5fa411d84e618e42ca40f98c72093c2b9820f0b1e095445840738ac2128c1a58073051224bc2b6806e817b04941fb4073840a107a037c331008201b6094858e80ab2fa418b806d00c9004626f8561094601bc02a80110c4e0cbc1a5831700db30dc18140558242137c2b084a30306147c43a804d0a2e1484198851910c60154039834b00da0abc14d828102820fe423d84bf098a131c4fb886b0bb202f42d48b8f0aa21b7c326845b0bae153c094846080e7147c2908be9062e0ae4032858d0ae60b9c61b84cd0cb901b62ae893080ab0a7c198813900ca2fa409d813900ca0c746548b9d0006093c2c9858f181e2fe2026c52f00b201343088343106e0c7c356806d037e219a026c0590876137c297805500e6004c008800d059a01340e48b9508ea0ad42ae888d0c5101ce02a805909be14bc0398395172a2ff4313407380b2137c1a8805500e601c4297886704da18b2039c4df02c1015603988850a8e10ec02c852f0d4620dc5c28801065e01545298011053218a2039c059087615bc0c284a3039222dc1b6857d02a2052c0398867036203e408e859700220ad414c45978ade128c319457d8ade128c0e48183030a1f7430880a116b20a6614c888c8adf10ec02c84df0a5e31c42b4454785a607221a2c52f094a157c29541d1920a27ac0e88345031907460e88188885710ac056873488c7118c1e943e387c61d922a1c00b14e914fe0598b708a7b1c5c34e45258366133a28dc52f104d) (q (ReplayFast.packedGroup 6 0xa5c1e981e30a1211a403a820900de1a440c086e880df01bc04b8971134626944cc81f5133d025e06981a51531023e0888508811b150c2a0803101ae0fb203cc0490c4615045e580bb0106229c17e827505e60ca42a1819b06020c24263860504c201e404684d5011e036c5718ae1067207da047cb1504362c42046c0bb098e01245e582610c46150404188a706120bf41808543033609d4179832900f218141db82ef011e02340e3408f928e036c50c408d81fe261c06d8ad680f30edc1e1808d0e22071c0a280791326263c4c28945132a008c0b282a301c62eea03cc1a300f2036c464408d89aa068c04680db15d2282c19b8aea811b2cb410d8b3281070edc2a082048093012405d80b901aa012405d80b90156131c2a08bcb00fe0c4418b8309000a09740418189056a09b2041c005038206bc14f80fd0ce206443304049810602ec05c80ab098e15045e5814d009201fc1888317061220545ce809107e20fd4005813b033603cc223813d0c0213c404681c1053e064435c408d817208da024c0bb0106195c05d80831796131c05580b9012e03c40a6810511fe0a14105808d00920d0406880b903221ae435d86bd058206944b24049800a070419f833109321dcc00b808f12ba25540c8807b0091023e2248396811b2f2c00084c70172025c078810511fe0cfc14b84c90a5a0764281808d011e042c1988a8908d20bcc0ad812f09ea04de06881a512d604a44b34105841a2dbc0cd819d035e06ec005877881e72b3c0ad819d0419025e007890503360832041c001017602e405584c70a8214b41198255020a0bf418082f105e609cc14b827b026e03cc04b868901060c9c27886ea826f04ec09b851d04b509ce05c8255020a0c240a8c0b901a904165e5800102a2131c2a0852d04ba025c082829704fa09cc106807f06220c5c1fa82b70bba0fc2082c541053103f63fa8105097a03f212acbcb0002054405c84c70a82062412a8297041a01fc18883170612001415c825d05690ae60c4826d8e8609b215bc005069a13c434182b58fea20ac082857701f9095600084c703122f2c0a880b904a908ce05d80ab099208ca14cc3f50a5227cc12d42738aba0fd41f88529125a2ecc46287ef031a0754016831b06e22e4c473426d94be297452c857714b509562a0825504b60834184825d8c620fc212ac52907ea0c24106423783121a7c11b80a514ad08de0c88b968467000405c8bcb02a213bc12a826d14d505465b78175046d02ae05d80ab02a21ecc3a3415181761d1c2a08150840b09143d9408f811e2d941a3861481330264330410b8a5a11a41f840d791ce0a6a068c95d01ae29a205dc4c90175033611983d28177033415a85410a5a130c26387130176042c36682630d3220dc5c2874b053102ee261825d0dee131c389871b0dd60b0405d840b0e2210d40aa814b0d5e279c068820481770b0412e84c7098602ec2888609056e09cc15c8c550e210ae61c386b108c90ade18883170c5e054c1c38710856b0334261879080e701cc38042b18e4e0a6a08bc297023e045c350884a83fb078c0fe81da853f299c0028a65097a298a14cc0590a0a186a144c07f0c1a078a13dc00f00122f0c1e640cd89920332139c001052e0f4c48282718ff60352066c0cd0e1109762a0825c84cf078c016877282970554317831701a9033612a84a709de02ec5e580cd04da2ce2066c0cd04aa129c27780bb1796052c317831704ce09b60c886c084cf2bbc06d89b082971c44205814a84bb1f240a8c2fd114d052e12a84850e3e1b0437e82670c461bba066c255094e13bc05d8bcb029605440aa80cd02010956273871e82032ce40d081a5163220544e840cd8e22102c25384ef04aa16a435d819115561aec0c884a70b5213bc06680d30202304c53542558a820edc5e94101894e13bc2d486bb032226c205dc541179614b42838b6f03361c9c0ce800b001e004c0bb806900e2315447d804102021c441db832f017618fc3f882bd0992033420585a912d500060008bcb0d810006000825484b3131c38c4257920a1fea12ac4890e3900060c8848917960002127c981139e0f9c4e241c5880e1c2209ec13d038a010211dc23b089e257c12a898907ca25b211dc441072e09544c54233841a113c06687aa841b13b40d381a514ad082e52081a512ad082625880d309a901e603c8a8e81a3036c068897a840b2bec4c980d3152507de5068a13066628420e3c8710ccd06e6040808900f6253a025c04b07b904664e58ac7019604620dbc5310d4506be47f840c82d30b5c1ec416188720b7a09ec3110cc504e6396853a825b0ffc1d8412b877a0ac205fc0bf0465048624184010bcd04761db82f4823329c42ac8a8081cf10dc073400182320002087c6a5099e0b52080c52b078e24aa07cca17141e0f9c4f840f5919a1d4428040e780061dea05bc5490371029e2978258814b2fb438c40a18e560e1c39d4099815e1aea04bc1b104f6097204ac535135e0e8c1c1831d1779022e01880a1021e02d2043c191000101e6303898e80ef1b7410686dd04221a3a039c1810d2901be4c381a515a9015612b887e80a30d340b388f2804314dc056849e800300844d580010811012e05c80b5014a0f52000c00106262c92010c001062e2c92000c001004201fc550804b135610240658a61083a) (ReplayFast.packedGroup 6 0x12400280190156002424085e70ddd00ce0628387158d00ae0028711001200142648019005624143fd803304d20352019c049080a0dc40158019120a1fec0248bcb0012001426489e3033a0c041cb824e805701245e58009000a13244f1819d0602118a00cc02b006601241ef83d1016600f45ce8019000a112c064403d89860064015803311160f4405988d517960ac444880050a4a0064015803311160f4405988d517960ac44488521056601d40eb81fd053500ce5e580330622006402483df000a130c158819d00e22e7c0644033862200cc00cc02b0872006401e84a307a900f600c802b0a4212841594019805601241ef843901f60f0c00280090a5a24140c48285007a222c1e8832d0a4214fc33e860f02c605b400c88150c1a023418b830909860a6c035844d049a138c028804306be193c1b28b6a8087011c02e8043004601140638b3a808f2da4516804516b50066004832d0382001402483df0986006404b830105ee0d5c491802b07a200041e1804700b6017c4e681a51669017e07d804500fa194414b810900da160409782a30bbe07a4598405b943e06944a9404793860694597404580fa011c03682a310310066015888b07a214fc0b185210d520acc0e0804907be03ec0028019053620cc3c2824d0896011402884d900b6017656083e516a9016e01180c715e2036c4da4051800a01241ef8922808b0f7c22580f9008a134c2bf83e10105011602184d880330014004831b00560f44000804907be03ec14b8109029209a41f1812f06ae248c26c8019008728041f28a28803301ec0f58c7d186201140118019138500f60008285031224140158049087214b401d818d02da05bc0b8855706220bf407180a30c1e2204314402b807a00ac03f802d098e1dcc188804a805700f4000802b000a012414880430076128c3028905031206340e0816d02d6130c17e830b0992014407b80d5052e0a3409784ef04761d2420281190b7e0402028c16f02da2d745d9404380920f7c0048005007a0e6c26184c70c0a132406a8ba705ee0d8201ec02b000a01241ef8bcb0e22248c2028ac9018a19840a28b0301e20322019c04905fa118a017c445153a0f9c589402b80920f7c002844a801b02642358191018a2aa45528aa313ea15dc5534005801a159c01784c717960124015807f086210d405c84c30612078c002402f805601241ef88150c1a019c03583ab08f900ae015800d086210d42b084c300920f7c0008bcb0a5a00bc0cd817502ee0f042ab852a805f02e4066402b8002003421884350986002402483df179600bc015829708e623fc05c85610a5a155c2638471050a24141a08015085e00cc086831b025e1ad43a384f1026d00be2188467098e0a141a08097063500ae0068431086a0542006c00d098e00bc015890504e2003423c8001046a0a6a015c00d09862f2c158802f0056118c024402f801a062a015c00d060211fa006c4c7001a05545e5804907be130c4f382750a8618140cd8463012e2382006c001052e2f2c02483df098614b4015837500ca00bc006809705ee0e6423b400d801a0a145ce80cc805f067403889268057055c0aa8bcb0092130c004802b00fe2d9402e805f08c500ae0218bcb00020a5c0a781550092130c00481af007a0f5c472802b075e14a45b9802f0d4e13243f7825b051a10f40b6823b0d8a1b3c21486cc807b130c5e58043035e0554024806108c600f402886c1018a1d1c02d406180020a5c0a780490986002414288150682038c18d84c90c2a2dd40ea84ef040d016e0d08a3280a321e404c846b10f606440d44043829e05545e58049098600240308189005600160c4800510f20264235887b018a06440d480d9153900ae5e5804907be130c472802f0d4e1154066807103390016015800500de10040e78692801301241ef8bcb0176002421980d701a2052c021802f1406131c261889d073a10f4028837500b61d0c34585f50bed016e3a38878808703445e5800901aa055c05d80d7019a28840a584c303361a7c005805b0085034605d800901a2040c05c40d187d2002602483df08960022015ca7b030221ea004c52d005610ec35180d100fe03cc46d862900122e72079c43b011e02345e840d18176131c0c480c980921c4420283df12460eb2015c0490e22101405d8bcb019202e42a1818705ba00ac068815b032e0f4a068c40511861d0c34581450ab503260248711080a0f7c06880f112462a1456480c9160503c60248711080a0f7c5e5815b102a2e744918895088903460fc80d0817703c4079843b086e03f405d80d181720124388840507be2f2c491841901a102ee07984e1017503f60788635009103ce02480f10e2210141ef84991246112c49d40f189c210cc544839d00920f7c000847708fe221c22a829706ee0192071c59106de0f942c540d7898e0622068c9691302031404c40bb80fe131c13340ab880210143c04097898618ea047c0b900fe31b4275408d80fe31b463188430235020e54a80db12f901e60bf81a10c8e076a03ac18f053501be0c48a3d14be0314345404989860124384402b817200ac14140498176150402482610c46020c45382f300de0cec046406f979600042a08049076e02ec04188a705fa24a404785610ace188c13a82f30652150c0cd83010612131c302852d00f2)))) (q (q (ReplayFast.packedGroup 6 0x1404033882909720774100830f003a1eec45488af1126228c44f808102660d746648c070f2900762978072802f15941fd84770a1a14b4298851307e608c2002c017004e001400e852f0ac6019c0c481df00761f6c3df87c70f8607a4044852f03120704253852d1336091c1488227032616bc61d85db0b72084c27d87e7096601a201dc52f0a62069412b881f019620fa00bc06b02da19ec01b803b002e14bc0c481c118fe009c002801d0a5a06e403681a5118e1fe445f881f0ca20ce42c484f70b5a230406c825309660c1449e406d803a01ac63f81b902da19ec01d80170a5e06240e080270a5a1f6c3d487cf0ca20ce42c484f70b5a1f4c12984b30fcd01ae002806680d31f4c51381231489019e03380690f75019e0d38996800b14bc29684cb003a019c25b8005003a01ac25a852f03120c3c037807509f601b203ac50d0a26069c45683f50a5a14c404d406b8a5e12dc0028189094e007425a806b00ea2472035c07900d9001600e800500cf1f6c25a80790fcd001600e852f00d6247425a8925034e23ac4518067000a2224487880511fa213419c8131025101ae25a81c1094e0074297806b00ea01e448b81230baa30c432881a7101e0014459407989f61c7a03ac0810a5a24d448981ed10ba23c4123822f120604c4429406b8ac6019c0f181dd055201ac037c1a7115101ae035806d834e22ca035c1ed034e229444b81f30596226c098883a80cf00ec128401d8626019c00e820080d30694447401d80ce00740d3806a803b019c3dd899700ce1eec034852f0a5a158c036839d0f8e0b2c11781dd003a090a036c52d0a5e132c3ef851300d901a6189806700d21eec456806b81a620ea034c301004e129c286851300d2069c3e587d306161f3c15081a10f7e12d43f3836905d6301c03587e307de04d4030845706cd01ae289806b013a1edc237806d837a0182035c127171a1eda034c1a70fbd009e297852d0995006e00d87cf004e1eea033c0670a5e14c4189890500d21fec065803880d314bc298825710260c4c06c885680cf0c4c3ef852f0a620f1412b87ac803b057429e401b803a006c44f40618a5a14c4118405f80fe13aa02ec53d1035016e29780a480ab0e9c0c183be80a30d3c3a9404984221b82019c0330aa214cc38e804900a20edc0be40518e22103c2aa4049842e1552001c4df00061afa023c1070205011624e84ca8087021c397403990621eb40698812806b016432c4033838a1552017c423000100ae13586770382133c0e08752803f09fc4c64019990a0a9a00ac4e1006900361db8549001a007c00480150c46104c00c82c70056147c4ec832d00ca06f42a486b705f608e41fa837b0282181417c84510c5e092a015c0150a62003400480190a920edc2a9401995fa288c2d8856110e615140f740158a8a00ac2d882c7076e0b8c00c80b10086007c2a48531002a00bc4148bcf0496157c0f08320805f010c00f800d0a92171a015c01908260edc01783d5107a00aa017c0190826188c004800d0a920edc29885670ac221cc01c81590a8a04ac24a4019882600240068549076e14c43b3802f1446277c2b3856105b200642488032808700240068549076e14c42a2804310e601143b3802f0ace00ca022c5310086152400683b70a8a002443981ef023a05e44de801f0995010e2098623001a15241db855f0a3e15844ec83d5107a17c4015806510be0a0413f835917a500f62a480a900aa08f201cc2c9047d00d621b89b68013003401a8873076e007c2a482d70826213c01c8bd3017e29f409d829b001100e616b85b10eee188c01c800d006a21cc24783b7014e137c00f854913da08fc4f28a368073003401a83b7014e15242988198806b158445c401f876e152400f8415048900ae01580b48067125432482c8803f105400689290f921ecc2b08873098e12bc0f7400d801a007c110821f043a104c51185b1008602d2006c01f0442087c006804511a6005405a82af0391003600f800d04420edc02288d3016a00f4308401f8066087c110801e8067003410f821d008a00e401d803509d2010c2b38415023e00ca006c21d043e00340228413008501161db84e100ae0aac01b81e280870edc41e8567087213a43d98599047d0036006841108620a92006c00d043e088400a85230d3608742a482850086159c08e83b70a6202d40ad83db0d0215aa021c21f043a148c2a483b70a620acc4e9815b0c050036291869b0442087429384df12a208ac252850302b6003201ec221043a080c3dc4033813e0b6a017c2c7144500661878549003100ae2a487ed00330bf42e2400d8f6a077a004c48b030a092c1da400189860002002c16b11050006024800507be112c015830900920024002802b1796006405584c900020104005819b0c1a1114263831700fe00bc38880a500f203141f380a116c500065e5800100920014015801900fe0f7c034806b01260244226819d006600f402184c70092001400c80ab17960f7c015807f00120a141a082f7001a2464388404380ce01a45628117099e0a3a01eca09098e2412019cbcb00d20674024800507be1134015809101260c240248005003202ac222802f03421c44576845d166500ae26384c9003200140048049179600ac38880ab008600f438a86bd00661ba2021c6bb0dc600cc37c403d8e3a) (q (ReplayFast.packedGroup 6 0x20bc229873104de1ce40ce8405137d001e3118025000e004c00b80270029005e003802505b500560038025001e007416d4013802613840814013892610dc2468031083a0a0c003c5e9000a003c1688437000e0f741ed85210026137412383190626200c08a85ee8027009421b82d1000e0f6c1dd800f0c52016400b400780260014311844b000e003c1688437097e137407487550272152c027824702d618340b783210a560f3c0af83830602005429b87a50ae22ad45a283e5008500562a8864d0bae1c44450828a8027188c00780210896001c0128247002613840c48b0f002a14f2009c00f05a2091c55a8013016610dc02780411376033c57b811306a5001e003801902c20c4c2f74019804a138426e801a800f003c0128059000e137400c40078c46044c0078006802f005416a40078c82112c14e8249000e005a015c0050d45009600280250d4617a4012c00f160213742708025015a19ba012cb0109c21a9200ec0ad127d006e0078019821e00560568696801f0054007839f00ee0054007839d07060b4421b86230772006400d83d503f20094267808d0312112c00e853d0a6e26a458b80d3153d007638889af003900960c486a5014a112c49181c5162d006e189800e8033003c00c831305b90066002800f07420e4c00f84dd002a10dc5ec86270ad10056002800f0032005418a842104960c8441b843709c2008c498401585a207e400d80150505006e0e186328033006421b82d109c2003c1c983a1170203bc3f081b103662434075830713aa27da00cc01b09c2009402c80530031009600783a10726007c18386270d35006e00782d107660e9c1898bd0801f0b4421b8623004a13842f7807f0036057c210800f01ce132a013c711012a1e9a007c2d1086e009427085ef00ae059c262800f031a001426b8877196e26f2007c02509c217bc1688057116e003c1e585210d35006e25f802509c217bc02b82d1086e059c45b83070036012c210807f17560cbc0388379005a0f3c045802b004e2e04125402d87b61aac46f402b8a8606fc4e94027800a0c840cf8b90804b040c0284023800a21da00ec02b0d29006e29483c70062236200bc53711f1002e002843502aa138401a883700b218444db86ad147d0016002852f0ac6002c01681890cf605b4186400b800a0c6400b83c500160014297852d0ac622b429e807f03c5005e00285650a62023c2b1801703c6002c297852d00b9002e0058005003602442b2852f0a5a158c144807f03ca092c3f9815c803714c400e801b0e8d007629880050aca007400d806b10620c5c23f8218803b0c64002401b8a6200142b2805e802f01fc002400b801623c4002830906320c4447588f511d215dc03f87fe80170c5c002c025003a001428685630a26002c280831307e9002e00b800b000a13042cd400b8036002c01387ca803714340058515047a1454011825b0a5a050c00d40258a2a00dc012800b0a1a08f401c4037802e001401283a906e205ca012c017000a158c28084c1055a2332011c017000a158c09f80f5004a008c5f48023004a0aa400b801d0636105c3ab4025802e008c1bb8005067a1d5a011c00b00ce001402d8023001614bc63f859d006e009418981a511960f1440f4025802e00142b1850106fe2082011c05b000a130400b856300460c2c01285008047002c3eb87cf0046019a012c37f0701008e002801d0fa614bc2968c7f03121ea42ce81c100f6008c32d8337006e161427b87ad0b9e1f6c012803a80b70014260801700b6166c09f80610016019a030c5150a5e2414403405b802e04fc00285630a020ea45c58016807300141d4801706e21454296853103e22e7c0b9829b003601842e88906803714bc296842a8017002c189800500160ea400b801d0a1a144c149400b803a001427c852f0a62158c28084c106460e940a3882903ba002c009816300b61eec45488a30102224c44b835b03ce08bc41d889b026233246628c0706620b9400d889f0f2a0a84060401d800a14bc2b1801d09820c042808069064620a401c87ba80d3007418287df06021f6c2b285150a5a14c403487b708fe117c036829b052a271c05b83fc80db0c0400285630a0213042cd801680d301a400e899b052e1f1a034c50d0a2a08f400e852d0286271a00ec301060a007410080050982158c15f81a5119500e60ee80a4803b0c1400e83c50a5e14c401c825700cd00760028563035a140200bc0170626144c286806d07de005c00283a900d2007427f80611272248449e836b010207b442b83e7026615e430f401d8a26143403683ef000a005c00e830b122901b6180801680d714c405c4069802e0014286851300d21f7c1f9801c80d3005c002852d0a62174400b82ff0b6900ee18987de803b14b429883a90461005e00e8016804f069445d401d8a1a144c2844017803a005c42b80270102001400e84f90aca14b4298842508ae11ec422885310b6092c1ae8297072221242f081eb01c9009e3d8801d8a1a144c28480050ac61404297801d0312009c01d852d0e0d00ee297878d09ca00cc2b185c10c95009e00285630a0214bc00e828500760c8c01387e3034a233a013c3e7004d00ee1be8616804f1f4c0d288c0803b00142b185010a5e007403384b5105212e40ee80a5115e0f9c451401d800a130400280170ac6) (ReplayFast.packedGroup 5 0x1324002400788420002002c721001612fc00584c5000a00340038018800b005c00584c5000a1c7c38e85b70d8100160068011001600142a682270066192c326857b0b3e004c00d801d049a1f8413c81ab097e13bc414801f017200fc3c085a914ee29ac028800909fa103c0d28385010a037a00fc011003a1f8410e82790aba006c009800d001620a40108229003d00862a681ab007e02e40b68051030a008401e851a804304b4384401f8a9a011404f401d9516006e00680130016014402684bf00331c44019864b0af61c7c3778be505d9005e25f800a80230044009c4c500150046024871e801b0044006843300161374011875280230034008800a801b002c26280330c8a189425f86ef0e3e1f9438e400b8e32001601986450c2600140058013013d002e01986450c2621040068529003205fc005801709b602b401986450c4a17f41d7801b092e15342418b77106a03840d5825f00a6132c0ca8b70802f003429082b30031003605680330c8a184c00c8005002e027c0068ad31115003600c800b001a001400b809f003a02c411280330c8a17f400d884f10a21c4200ec019000a005c04f80330c8a184c5698a4c803700143774019800a1bf44a586ee802f00cc3228613002705fc420400580661914309884102fe1894005848310de0aec28584e10cee004c21982650009004e019800b0c8a184c43782bb108205fc31284830a161c4400386fd006619142f587470bf5002e01986450c262fb442040038006157c0f1807f0006157c0ee8c391039000e00185610aba205414d807f0429000e19082910006083c03281c103d630fc0058bb506562f042c7835706f209dc2ba84fb0b29002e2b0855d000e01641e48866800715842af855d000607041488297042a222405e805903a62f740318c3d036a164c00584f9173615d41b1858c801715742908ab307120df43dc89228007002c02684350ef613140178013097e00a42d280028027002c0b484350ef605543b4807f002d002e62a866b005e30b400582350026072c00d83710031004e0aa84350025006e335817b005e10d40aa8c55185a08d43ba800b0f46172c1678b670f1100661d5801f048d005e6168c55005e05541fb812500c603b40da85ff122229cc20b85d106e5005620d800080131e843c3855d00122544502400982d2131c003801500121f845c081ab01c208b400b876f0bb210b200bc0330c8a17f42e14015843a157402a86b2800b00140ff4013800a0742007c005106d001e0238007084200040078241000e1084000800f018606dc14382d10c461dfc05984c9086e242402784c30082057c18081fb09e6))) (q (ReplayFast.packedGroup 2 0x34001802f0012088c00680030d3e0014017800d098e000c0158697000a00bc006802b039a098c26186cc8007000c007400d800a001c05c802f0e22002c00083fb001a004433b80af060a29bc38480af028a21842f9860b0b420f9c06e4011800a1564000400d800e1bf2005c0150009001e00380048013) (q (ReplayFast.packedGroup 1 0x1c37e8121000a1324002800700161bc400186e500020b0426387008003001401787110016000c3728705070e000400283fb061e0c4c0a94003800a) (ReplayFast.packedGroup 0 0x90002084438f40018dc2000c377800504b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21743 : (runProg 6 (evenMask 217) (s21743,get4 s21743 0) p21743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h24 h26 h28 h30 h63 h64 h75 h76 h84 h88 h90 h100 h109 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R (R (R (R Z4309 u26 26) u63 63) u90 90) u127 127)
  have u67 := (R (R (R (R Z4310 u26 26) u63 63) u90 90) u127 127)
  have u5 := (R (R (R (R Z4311 u26 26) u63 63) u90 90) u127 127)
  have u69 := (R (R (R (R Z4312 u26 26) u63 63) u90 90) u127 127)
  have u20 := (R (R (R (R (R Z5087 u26 26) u63 63) u84 84) u90 90) u127 127)
  have u45 := (R (R (R (R (R Z5396 u26 26) u63 63) u90 90) u109 109) u127 127)
  have u53 := (R (R (R (R (R Z5414 u26 26) u63 63) u90 90) u117 117) u127 127)
  have good : Claims4 f s21743 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6064 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1172 71),(R Z6914 u75 75),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u12 Z2246 12),Z3738⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z6316,(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨Z1585,Z7163,Z1585,Z1585⟩,(R u57 Z2509 57),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z657,Z6580,Z657,Z657⟩,⟨(R u116 (R u100 Z1850 100) 116),Z7476,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R (R Z2928 u88 88) u128 128),(R (R Z5384 u26 26) u90 90)⟩,⟨⟨(R u20 Z877 20),(R Z6760 u75 75),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2024,Z3372,(R (R Z5773 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6120,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1277 121),Z6978,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u100 Z2282 100),Z3789⟩,⟨⟨(R u65 Z418 65),Z6372,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),(R (R Z7217 u28 28) u75 75),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2599 116),Z5222⟩,⟨⟨Z705,Z6638,Z705,Z705⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z7590 u28 28),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u121 Z2959 121),(R (R (R (R Z5417 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R u24 (R u20 Z971 20) 24),Z6799,(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,(R u100 Z2069 100),Z3439,(R (R Z5861 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z6184 u75 75),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7055,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u45 Z2405 45),Z3854⟩,⟨⟨(R u12 Z497 12),Z6422,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1729,(R Z7269 u75 75),Z1729,Z1729⟩,(R u116 (R u100 Z2698 100) 116),(R (R (R (R Z5326 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R u71 Z751 71),Z6708,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1957,(R Z7743 u28 28),Z1957,Z1957⟩,(R u121 Z3047 121),Z5516⟩,⟨⟨Z1076,Z6858,Z1076,Z1076⟩,(R Z2131 u109 109),Z3608,Z5980⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6236,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z7097 u28 28),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R (R Z2475 u46 46) u64 64),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨Z599,Z6480,Z599,Z599⟩,⟨Z1757,Z7403,Z1757,Z1757⟩,(R u126 Z2818 126),(R (R (R (R Z5351 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R Z810 u76 76),(R Z6738 u28 28),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1990 7),Z7822,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3198 126),(R (R Z5637 u63 63) u127 127)⟩,⟨⟨(R Z1127 u94 94),Z6892,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2194,Z3689,Z6016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6080,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z1183 20) 24),Z6928,(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,Z2254,Z3759⟩,⟨⟨(R u24 (R u7 Z344 7) 24),Z6336,(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R Z1602 u127 127),(R Z7179 u75 75),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u57 Z2522 57),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨Z679,Z6588,Z679,Z679⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7497,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u57 Z2947 57),(R (R (R (R Z5389 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6772,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2050,Z3380,(R (R Z5788 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6136,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1358,Z7019,Z1358,Z1358⟩,(R (R (R u45 Z2316 45) u46 46) u61 61),Z3806⟩,⟨⟨(R Z436 u75 75),Z6382,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u65 Z1692 65),(R Z7223 u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2632,Z5240⟩,⟨⟨(R u7 Z714 7),Z6656,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7594 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u121 Z2963 121),(R (R Z5442 u63 63) u127 127)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z6803,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,(R u100 Z2073 100),Z3471,Z5954⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6198 u75 75),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7064,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2434,Z3861⟩,⟨⟨(R u12 Z547 12),Z6432,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u100 Z1741 100),(R Z7287 u75 75),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u116 (R u100 Z2709 100) 116),(R (R Z5331 u26 26) u90 90)⟩,⟨⟨Z782,Z6719,Z782,Z782⟩,⟨Z1966,(R Z7759 u28 28),Z1966,Z1966⟩,(R u121 Z3060 121),(R (R Z5571 u63 63) u127 127)⟩,⟨⟨(R u30 Z1081 30),Z6870,(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R (R Z2159 u46 46) u58 58),Z3620,(R Z5992 u28 28)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6256 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z7103,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2484,(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R Z620 u5 5),(R Z6538 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R Z1787 u3 3) u36 36),Z7415,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,(R u53 Z2828 53),(R (R Z5367 u26 26) u90 90)⟩,⟨⟨(R u1 Z823 1),Z6744,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),Z7843,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z5652 u63 63) u127 127)⟩,⟨⟨(R u24 (R u7 Z1135 7) 24),Z6896,(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,Z2212,Z3707,Z6028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u20 Z1200 20) 24),Z6940,(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,Z2269,Z3775⟩,⟨⟨(R u71 Z365 71),Z6352,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1606,(R (R Z7192 u28 28) u75 75),Z1606,Z1606⟩,(R u121 Z2547 121),(R (R Z5197 u26 26) u90 90)⟩,⟨⟨Z685,Z6604,Z685,Z685⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7542,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u121 Z2951 121),(R (R (R (R Z5402 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R u20 Z926 20),(R Z6783 u28 28),(R u20 Z926 20),(R u20 Z926 20)⟩,(R Z2055 u36 36),Z3386,(R (R Z5810 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6154,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1376,(R Z7039 u75 75),Z1376,Z1376⟩,(R u126 Z2386 126),Z3823⟩,⟨⟨Z473,Z6392,Z473,Z473⟩,⟨(R u65 Z1700 65),(R (R Z7251 u28 28) u75 75),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2643 116),(R (R Z5284 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),Z6672,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,Z7620,Z1924,Z1924⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5480 u63 63) u127 127)⟩,⟨⟨Z1051,Z6817,Z1051,Z1051⟩,(R u57 Z2086 57),Z3509,(R Z5962 u75 75)⟩⟩,⟨⟨⟨Z289,(R Z6212 u75 75),Z289,Z289⟩,⟨(R u30 Z1450 30),Z7077,(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R (R Z2451 u109 109) u127 127),Z3868⟩,⟨⟨(R u12 Z553 12),Z6440,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u100 Z1749 100),Z7302,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R (R u53 Z2741 53) u54 54) u61 61),(R (R Z5338 u26 26) u90 90)⟩,⟨⟨Z798,Z6727,Z798,Z798⟩,⟨Z1974,Z7779,Z1974,Z1974⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5585 u63 63) u127 127)⟩,⟨⟨(R u30 Z1093 30),Z6880,(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2171,Z3641,Z6000⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6272,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1574,(R Z7132 u28 28),Z1574,Z1574⟩,Z2493,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R Z646 u69 69),(R Z6550 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u100 Z1793 100),Z7431,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R Z2873 u117 117) u127 127),(R (R Z5373 u26 26) u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z6750 u75 75),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2012 71),Z3321,(R (R Z5752 u63 63) u127 127)⟩,⟨⟨(R u7 Z1143 7),(R Z6902 u75 75),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2237 u75 75),Z3713,Z6040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6112,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1250 57),Z6955,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2274,Z3782⟩,⟨⟨Z387,(R Z6364 u28 28),Z387,Z387⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z7202 u75 75),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R Z701 u94 94),Z6628,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7563,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u121 Z2955 121),(R (R (R (R Z5407 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6793,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u100 Z2061 100),Z3425,(R (R Z5842 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6176 u75 75),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1391 u75 75),(R Z7044 u75 75),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u126 Z2393 126),Z3829⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z6412 u28 28),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1706,(R Z7261 u75 75),Z1706,Z1706⟩,Z2658,(R (R Z5316 u26 26) u90 90)⟩,⟨⟨(R u71 Z739 71),Z6690,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1937,Z7629,Z1937,Z1937⟩,(R u57 Z3032 57),(R (R Z5502 u63 63) u127 127)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z6844 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u121 Z2117 121),Z3547,Z5972⟩⟩,⟨⟨⟨Z293,(R Z6220 u75 75),Z293,Z293⟩,⟨(R Z1495 u94 94),Z7087,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2459,Z4923⟩,⟨⟨(R u12 Z561 12),Z6464,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u100 Z1753 100),(R Z7322 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u126 Z2812 126),(R (R Z5345 u26 26) u90 90)⟩,⟨⟨(R Z805 u76 76),Z6733,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1981 7),Z7809,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u116 Z3117 116),Z5615⟩,⟨⟨Z1121,Z6887,Z1121,Z1121⟩,Z2186,Z3647,Z6008⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6296,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1580,Z7146,Z1580,Z1580⟩,(R Z2503 u128 128),Z4955⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z6560 u28 28),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u100 Z1845 100),Z7463,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2878,(R (R Z5379 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z6755 u75 75),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2019 71),Z3328,(R (R Z5760 u63 63) u127 127)⟩,⟨⟨(R u7 Z1149 7),(R Z6909 u75 75),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2241 u75 75),Z3719,Z6050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6068,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1174 71),Z6924,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2248,Z3739⟩,⟨⟨(R u7 Z341 7),Z6324,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1590,Z7164,Z1590,Z1590⟩,(R u57 (R u53 Z2512 53) 57),Z5007⟩,⟨⟨(R u30 Z658 30),Z6582,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u100 Z1851 100),Z7483,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z2939 57),(R (R Z5385 u26 26) u90 90)⟩,⟨⟨Z897,(R Z6763 u75 75),Z897,Z897⟩,Z2030,Z3373,(R (R Z5782 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6124,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1279 121),(R Z6993 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u100 Z2285 100),Z3801⟩,⟨⟨(R u65 Z421 65),Z6374,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),(R Z7219 u75 75),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2602 116),Z5224⟩,⟨⟨(R u7 Z707 7),Z6644,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z7591 u28 28),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,(R u121 Z2960 121),Z5418⟩,⟨⟨(R u20 Z973 20),Z6800,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2070,Z3443,(R (R Z5862 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z6188 u75 75),Z247,Z247⟩,⟨(R (R Z1442 u84 84) u90 90),Z7060,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2408,Z3858⟩,⟨⟨(R u12 Z500 12),Z6424,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1734 u36 36),(R Z7278 u75 75),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u116 (R u100 Z2700 100) 116),(R (R Z5327 u26 26) u90 90)⟩,⟨⟨Z758,Z6713,Z758,Z758⟩,⟨Z1959,(R Z7750 u28 28),Z1959,Z1959⟩,(R u121 Z3048 121),Z5518⟩,⟨⟨(R u24 Z1077 24),Z6860,(R u24 Z1077 24),(R u24 Z1077 24)⟩,Z2136,Z3610,Z5982⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6240,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z7099,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R (R Z2477 u46 46) u64 64),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R u45 Z606 45),Z6484,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1758,Z7406,Z1758,Z1758⟩,(R Z2821 u117 117),(R (R Z5363 u26 26) u90 90)⟩,⟨⟨Z811,Z6739,Z811,Z811⟩,⟨(R u7 Z1992 7),Z7823,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3204 126),(R (R Z5642 u63 63) u127 127)⟩,⟨⟨(R (R Z1128 u88 88) u94 94),Z6893,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,Z2196,Z3690,Z6018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6084,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u20 Z1189 20) 24),Z6933,(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,(R u12 Z2255 12),Z3760⟩,⟨⟨(R u71 Z361 71),Z6340,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1603 u127 127),(R Z7185 u75 75),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u121 Z2535 121),(R (R Z5193 u26 26) u90 90)⟩,⟨⟨Z680,Z6592,Z680,Z680⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7508,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),Z6775,(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2052 u36 36),Z3382,Z5800⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6144,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1364 u28 28),Z7023,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R u45 Z2318 45) u46 46) u61 61),Z3808⟩,⟨⟨Z440,Z6384,Z440,Z440⟩,⟨(R u65 Z1694 65),(R Z7226 u75 75),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2634 u52 52),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R u7 Z716 7),Z6658,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z7596 u28 28),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,(R u121 Z2964 121),(R (R Z5463 u63 63) u127 127)⟩,⟨⟨Z1023,(R Z6808 u28 28),Z1023,Z1023⟩,(R u100 Z2074 100),Z3472,Z5956⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z6200 u75 75),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7072 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R (R Z2448 u109 109) u127 127),Z3862⟩,⟨⟨(R u12 Z548 12),Z6434,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1743,(R Z7289 u75 75),Z1743,Z1743⟩,(R u116 (R Z2714 u84 84) 116),(R (R Z5334 u26 26) u90 90)⟩,⟨⟨Z787,Z6723,Z787,Z787⟩,⟨Z1971,(R Z7763 u28 28),Z1971,Z1971⟩,(R Z3069 u127 127),(R (R Z5576 u63 63) u127 127)⟩,⟨⟨Z1082,Z6874,Z1082,Z1082⟩,(R (R Z2161 u46 46) u58 58),Z3632,Z5994⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6260,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z7106,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2485,(R (R Z4943 u26 26) u90 90)⟩,⟨⟨Z628,(R Z6542 u28 28),Z628,Z628⟩,⟨(R (R Z1788 u3 3) u36 36),Z7417,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,(R u53 Z2829 53),(R (R Z5368 u26 26) u90 90)⟩,⟨⟨(R u65 Z840 65),Z6747,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),Z7847,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3317,Z5715⟩,⟨⟨(R u24 (R u7 Z1137 7) 24),Z6897,(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,Z2220,Z3708,Z6030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6102 u75 75),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1206 24),Z6941,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u100 Z2270 100),Z3776⟩,⟨⟨(R u71 Z367 71),Z6354,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u30 (R u24 Z1608 24) 30),(R Z7194 u75 75),(R u30 (R u24 Z1608 24) 30),(R u30 (R u24 Z1608 24) 30)⟩,(R u121 Z2548 121),(R (R Z5198 u26 26) u90 90)⟩,⟨⟨Z689,Z6610,Z689,Z689⟩,⟨(R u116 (R u100 Z1861 100) 116),Z7548,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u121 Z2952 121),(R (R Z5403 u26 26) u90 90)⟩,⟨⟨(R Z943 u3 3),Z6785,(R Z943 u3 3),(R Z943 u3 3)⟩,(R u100 Z2057 100),Z3388,Z5814⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6168,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1388 u75 75),(R Z7040 u75 75),(R Z1388 u75 75),(R Z1388 u75 75)⟩,(R u126 Z2388 126),Z3824⟩,⟨⟨Z484,Z6398,Z484,Z484⟩,⟨(R u65 Z1701 65),(R (R Z7253 u28 28) u75 75),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2645 116),(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),Z6680,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1925,Z7623,Z1925,Z1925⟩,(R u57 Z3020 57),(R (R Z5493 u63 63) u127 127)⟩,⟨⟨Z1054,Z6825,Z1054,Z1054⟩,(R u57 (R u45 Z2089 45) 57),Z3519,(R Z5964 u75 75)⟩⟩,⟨⟨⟨Z290,(R Z6214 u75 75),Z290,Z290⟩,⟨(R u30 Z1455 30),Z7078,(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R Z2452 u127 127),Z3875⟩,⟨⟨(R u12 Z555 12),Z6448,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u100 Z1750 100),Z7303,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R (R u53 Z2743 53) u54 54) u61 61),(R (R (R (R Z5339 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨Z799,Z6728,Z799,Z799⟩,⟨Z1975,Z7791,Z1975,Z1975⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5586 u63 63) u127 127)⟩,⟨⟨Z1108,(R Z6884 u75 75),Z1108,Z1108⟩,Z2177,Z3642,Z6002⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6276,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1577 u63 63),(R Z7133 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2495,(R (R Z4949 u26 26) u90 90)⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z6552 u28 28),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u100 Z1796 100),(R Z7447 u28 28),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R Z2875 u117 117) u127 127),(R (R Z5375 u26 26) u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z6751 u75 75),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2013 71),Z3322,Z5754⟩,⟨⟨(R u7 Z1145 7),(R Z6903 u75 75),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2238 u75 75),Z3715,Z6044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6114,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1251 57),(R Z6961 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u100 Z2276 100),Z3784⟩,⟨⟨(R u1 Z389 1),Z6366,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z7203 u75 75),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5205 u26 26) u90 90)⟩,⟨⟨(R Z702 u94 94),Z6632,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1866 100),(R Z7568 u28 28),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u121 Z2956 121),(R (R Z5409 u26 26) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6794,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2064,Z3427,(R (R Z5846 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6178 u75 75),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1392 u75 75),(R Z7047 u75 75),(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R u126 Z2394 126),Z3830⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6414,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1712,(R Z7262 u75 75),Z1712,Z1712⟩,Z2665,(R (R Z5317 u26 26) u90 90)⟩,⟨⟨(R u71 Z740 71),Z6692,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7679,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3033 57),(R (R Z5507 u63 63) u127 127)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R Z6845 u28 28),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u121 Z2119 121),Z3550,Z5974⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6222 u75 75),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1496 u94 94),Z7088,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2461,Z4924⟩,⟨⟨(R u12 Z564 12),Z6468,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u100 Z1754 100),Z7328,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u126 Z2813 126),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R Z806 u76 76),Z6734,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1984 7),Z7812,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3120 u128 128),Z5618⟩,⟨⟨(R (R Z1123 u88 88) u94 94),Z6888,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,Z2187,Z3651,Z6010⟩⟩,⟨⟨⟨(R u24 (R u7 Z337 7) 24),Z6300,(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1581,Z7147,Z1581,Z1581⟩,(R Z2504 u128 128),Z4966⟩,⟨⟨Z652,(R Z6568 u28 28),Z652,Z652⟩,⟨(R u100 Z1846 100),Z7464,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u24 Z2888 24),(R (R Z5380 u26 26) u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z6756 u75 75),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2021 71),Z3335,Z5769⟩,⟨⟨(R u71 Z1167 71),(R Z6911 u75 75),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2242,Z3733,Z6052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6074,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1175 71),Z6925,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u12 Z2249 12),Z3754⟩,⟨⟨(R u24 (R u7 Z342 7) 24),Z6328,(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨Z1591,Z7167,Z1591,Z1591⟩,(R u57 (R u53 Z2518 53) 57),Z5024⟩,⟨⟨Z663,Z6584,Z663,Z663⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z7491 u28 28),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u57 Z2940 57),(R (R Z5387 u26 26) u90 90)⟩,⟨⟨Z909,Z6764,Z909,Z909⟩,Z2038,Z3375,Z5786⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6130 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1280 121),(R Z6995 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2291 u76 76),Z3803⟩,⟨⟨(R u65 Z422 65),Z6378,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1672 1),(R Z7220 u75 75),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2611,Z5232⟩,⟨⟨(R u7 Z710 7),Z6650,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z7592 u28 28),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,(R u121 Z2961 121),Z5420⟩,⟨⟨(R u24 (R u20 Z976 20) 24),Z6801,(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,Z2071,Z3445,(R (R Z5868 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z6194 u28 28) u75 75),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R Z1443 u76 76) u90 90),Z7061,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R Z2426 u63 63),Z3859⟩,⟨⟨(R u12 Z503 12),Z6428,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1735 u36 36),(R Z7279 u75 75),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u116 (R u100 Z2704 100) 116),(R (R Z5329 u26 26) u90 90)⟩,⟨⟨(R u12 Z771 12),Z6716,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1962,(R Z7751 u28 28),Z1962,Z1962⟩,(R u121 Z3058 121),(R (R Z5520 u63 63) u127 127)⟩,⟨⟨(R u30 (R u24 Z1078 24) 30),Z6865,(R u30 (R u24 Z1078 24) 30),(R u30 (R u24 Z1078 24) 30)⟩,Z2151,Z3611,Z5984⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6244,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z7100,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R (R Z2480 u46 46) u64 64),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R u45 Z609 45),Z6492,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1763,Z7407,Z1763,Z1763⟩,Z2825,(R (R Z5364 u26 26) u90 90)⟩,⟨⟨(R u1 Z814 1),Z6740,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),Z7834,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3205 126),(R (R Z5646 u63 63) u127 127)⟩,⟨⟨Z1129,Z6894,Z1129,Z1129⟩,Z2198,Z3691,Z6020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6092,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u20 Z1195 20) 24),Z6938,(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,(R u12 Z2258 12),Z3762⟩,⟨⟨(R u71 Z362 71),Z6348,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1604 u127 127),(R Z7188 u75 75),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z2541 121),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨Z682,Z6600,Z682,Z682⟩,⟨(R u100 Z1857 100),(R Z7527 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z2949 121),(R (R Z5400 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6779,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2053 u36 36),Z3384,(R (R Z5806 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6148,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1369,Z7031,Z1369,Z1369⟩,(R (R (R u45 Z2319 45) u46 46) u61 61),Z3818⟩,⟨⟨Z447,Z6386,Z447,Z447⟩,⟨(R u65 Z1695 65),(R Z7234 u75 75),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2635 u52 52),Z5275⟩,⟨⟨(R u7 Z719 7),Z6660,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z7608,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u126 (R u121 Z2992 121) 126),Z5476⟩,⟨⟨(R u53 Z1032 53),Z6811,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2080,Z3501,Z5958⟩⟩,⟨⟨⟨Z287,(R Z6206 u75 75),Z287,Z287⟩,⟨Z1447,Z7074,Z1447,Z1447⟩,(R Z2449 u109 109),Z3863⟩,⟨⟨(R u12 Z550 12),Z6436,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1744,Z7299,Z1744,Z1744⟩,(R u53 Z2735 53),(R (R Z5335 u26 26) u90 90)⟩,⟨⟨Z788,Z6725,Z788,Z788⟩,⟨Z1972,(R Z7765 u28 28),Z1972,Z1972⟩,Z3071,Z5578⟩,⟨⟨(R u30 (R u24 Z1087 24) 30),Z6875,(R u30 (R u24 Z1087 24) 30),(R u30 (R u24 Z1087 24) 30)⟩,(R (R Z2162 u46 46) u58 58),Z3633,Z5996⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6264,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1553,Z7114,Z1553,Z1553⟩,Z2487,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨Z631,(R Z6544 u28 28),Z631,Z631⟩,⟨(R (R Z1790 u3 3) u36 36),Z7419,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,(R Z2850 u63 63),(R (R Z5370 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z6748 u75 75),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2007 71),Z3318,Z5720⟩,⟨⟨(R u24 (R u7 Z1139 7) 24),Z6898,(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,Z2226,Z3710,Z6032⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6104 u75 75),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1235,Z6942,Z1235,Z1235⟩,Z2271,Z3778⟩,⟨⟨(R u71 Z369 71),Z6356,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u24 Z1614 24),(R Z7195 u75 75),(R u24 Z1614 24),(R u24 Z1614 24)⟩,(R Z2556 u117 117),(R (R Z5199 u26 26) u90 90)⟩,⟨⟨Z693,Z6614,Z693,Z693⟩,⟨(R u100 Z1862 100),Z7557,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z2953 121),(R (R Z5405 u26 26) u90 90)⟩,⟨⟨Z958,Z6787,Z958,Z958⟩,Z2058,Z3390,(R (R Z5815 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6172 u75 75),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1389,(R Z7041 u75 75),Z1389,Z1389⟩,(R u126 Z2390 126),Z3825⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6400,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R (R Z7254 u28 28) u75 75),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2646 116),(R (R Z5311 u63 63) u127 127)⟩,⟨⟨(R u7 Z725 7),Z6686,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1928,Z7624,Z1928,Z1928⟩,(R u57 Z3021 57),(R (R Z5498 u63 63) u127 127)⟩,⟨⟨Z1060,Z6826,Z1060,Z1060⟩,(R u57 (R u45 Z2095 45) 57),Z3524,Z5968⟩⟩,⟨⟨⟨Z291,(R Z6216 u75 75),Z291,Z291⟩,⟨Z1461,Z7079,Z1461,Z1461⟩,(R (R Z2453 u109 109) u127 127),Z3881⟩,⟨⟨(R u12 Z557 12),(R Z6456 u28 28),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u100 Z1751 100),Z7307,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z5342 u26 26) u90 90)⟩,⟨⟨Z800,(R Z6731 u75 75),Z800,Z800⟩,⟨Z1976,Z7800,Z1976,Z1976⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5601⟩,⟨⟨Z1109,Z6885,Z1109,Z1109⟩,Z2183,Z3644,Z6004⟩⟩,⟨⟨⟨Z334,Z6284,Z334,Z334⟩,⟨(R Z1578 u63 63),Z7141,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2498,(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z6554 u28 28),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u100 Z1799 100),(R Z7449 u28 28),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2876 u127 127),(R (R Z5376 u26 26) u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z6752 u75 75),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2016 71),Z3326,Z5758⟩,⟨⟨(R u7 Z1146 7),(R Z6904 u75 75),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2239 u75 75),Z3716,Z6046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6116,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1274 121),Z6967,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u100 Z2279 100),Z3786⟩,⟨⟨(R u1 Z392 1),Z6368,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),(R Z7211 u75 75),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,(R (R Z2585 u54 54) u58 58),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R Z703 u94 94),Z6634,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1871,(R Z7588 u28 28),Z1871,Z1871⟩,(R u121 Z2957 121),(R (R (R (R Z5411 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z6796 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u100 Z2067 100),Z3430,(R (R Z5851 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z6180 u75 75),Z141,Z141⟩,⟨(R Z1393 u75 75),(R Z7049 u75 75),(R Z1393 u75 75),(R Z1393 u75 75)⟩,Z2401,Z3835⟩,⟨⟨(R Z491 u90 90),Z6416,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1718,(R Z7266 u75 75),Z1718,Z1718⟩,(R u116 Z2693 116),(R (R Z5321 u26 26) u90 90)⟩,⟨⟨(R u71 Z745 71),Z6698,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1952,(R Z7737 u28 28),Z1952,Z1952⟩,(R u57 Z3034 57),(R (R Z5508 u63 63) u127 127)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6852,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u121 Z2123 121),Z3572,Z5976⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6224 u75 75),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1497 u94 94),Z7090,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2463,Z4926⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z6472,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1755,Z7367,Z1755,Z1755⟩,(R u126 Z2815 126),(R (R Z5349 u26 26) u90 90)⟩,⟨⟨(R Z807 u76 76),Z6735,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1986 7),Z7818,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5624 u63 63) u127 127)⟩,⟨⟨(R (R Z1124 u88 88) u94 94),Z6889,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,Z2188,Z3671,Z6012⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6304,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1582,Z7158,Z1582,Z1582⟩,(R Z2505 u128 128),Z4968⟩,⟨⟨Z653,Z6574,Z653,Z653⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7465,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R (R Z5381 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨Z859,(R Z6757 u75 75),Z859,Z859⟩,(R u71 Z2022 71),Z3337,Z5771⟩,⟨⟨(R u71 Z1169 71),(R Z6912 u75 75),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2243,Z3735,Z6056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6076,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1177 u88 88),Z6927,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u12 Z2252 12),Z3756⟩,⟨⟨(R u7 Z343 7),Z6332,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1601 u127 127),Z7169,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u57 Z2521 57),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u30 Z664 30),Z6586,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u100 Z1853 100),Z7494,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u57 Z2945 57),(R (R Z5388 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6765,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2044,Z3378,(R (R Z5787 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6132 u28 28),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1341,(R Z6997 u28 28),Z1341,Z1341⟩,(R u45 Z2310 45),Z3805⟩,⟨⟨(R u65 Z431 65),Z6380,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1675 1),(R Z7222 u75 75),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2613,(R (R Z5234 u63 63) u127 127)⟩,⟨⟨(R u7 Z713 7),Z6652,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z7593 u28 28),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R u121 Z2962 121),(R (R Z5430 u63 63) u127 127)⟩,⟨⟨(R u24 (R u20 Z982 20) 24),Z6802,(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,Z2072,Z3469,(R (R Z5872 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z6196 u28 28) u75 75),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z7063,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2432,Z3860⟩,⟨⟨(R Z519 u3 3),Z6430,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u100 Z1740 100),(R Z7283 u75 75),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u116 (R u100 Z2706 100) 116),(R (R Z5330 u26 26) u90 90)⟩,⟨⟨(R u12 Z777 12),Z6717,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1965,(R Z7755 u28 28),Z1965,Z1965⟩,(R u121 Z3059 121),(R (R Z5558 u63 63) u127 127)⟩,⟨⟨(R u24 Z1079 24),Z6869,(R u24 Z1079 24),(R u24 Z1079 24)⟩,(R (R Z2157 u46 46) u58 58),Z3613,(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6248,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z7102,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2482,(R (R Z4941 u26 26) u90 90)⟩,⟨⟨(R u45 Z615 45),(R Z6536 u28 28),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1765,(R Z7413 u28 28),Z1765,Z1765⟩,(R u53 Z2826 53),(R (R Z5366 u26 26) u90 90)⟩,⟨⟨(R u1 Z817 1),Z6743,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),Z7837,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3207 126),(R (R Z5651 u63 63) u127 127)⟩,⟨⟨(R u24 (R u7 Z1132 7) 24),Z6895,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,Z2207,Z3696,Z6026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6098,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1197 24),Z6939,(R u24 Z1197 24),(R u24 Z1197 24)⟩,(R u12 Z2261 12),Z3763⟩,⟨⟨(R u71 Z364 71),Z6350,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1605 u127 127),(R Z7189 u75 75),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 Z2542 121),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨Z683,Z6602,Z683,Z683⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z7528 u28 28),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u121 Z2950 121),(R (R Z5401 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6780,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2054,Z3385,Z5809⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6152,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1372,(R Z7038 u75 75),Z1372,Z1372⟩,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3821⟩,⟨⟨(R u12 Z453 12),Z6390,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u65 Z1698 65),(R (R Z7248 u28 28) u75 75),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2642 116),Z5278⟩,⟨⟨(R u7 Z720 7),Z6664,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z7609,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,(R u126 (R u121 Z2996 121) 126),Z5479⟩,⟨⟨(R Z1044 u5 5),Z6814,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2083,Z3506,Z5960⟩⟩,⟨⟨⟨Z288,(R Z6208 u75 75),Z288,Z288⟩,⟨(R u30 Z1449 30),Z7075,(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R (R Z2450 u109 109) u127 127),Z3866⟩,⟨⟨(R u12 Z551 12),Z6438,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1746,Z7300,Z1746,Z1746⟩,(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R Z5337 u26 26) u90 90)⟩,⟨⟨Z794,Z6726,Z794,Z794⟩,⟨Z1973,Z7778,Z1973,Z1973⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5580 u63 63) u127 127)⟩,⟨⟨(R u24 Z1088 24),Z6878,(R u24 Z1088 24),(R u24 Z1088 24)⟩,Z2166,Z3635,Z5998⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6268,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1554,(R Z7130 u28 28),Z1554,Z1554⟩,Z2489,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨Z637,(R Z6548 u28 28),Z637,Z637⟩,⟨(R Z1791 u3 3),Z7422,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R (R Z2872 u117 117) u127 127),(R (R (R (R Z5372 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z6749 u75 75),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2010 71),Z3319,Z5750⟩,⟨⟨(R u7 Z1141 7),Z6900,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2236,Z3712,(R Z6036 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6108,Z35,Z35⟩,⟨(R u57 Z1248 57),Z6943,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u100 Z2273 100),Z3780⟩,⟨⟨(R Z386 u88 88),(R Z6362 u28 28),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1638,(R Z7198 u75 75),Z1638,Z1638⟩,Z2560,(R (R Z5202 u26 26) u90 90)⟩,⟨⟨(R Z699 u94 94),Z6626,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7561,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u121 Z2954 121),(R (R Z5406 u26 26) u90 90)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6789,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2059,Z3422,(R (R Z5816 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6174 u75 75),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1390 u75 75),(R (R Z7043 u28 28) u75 75),(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u126 Z2391 126),Z3828⟩,⟨⟨(R Z488 u76 76),Z6404,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1704 65),(R Z7258 u75 75),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2649 116),(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R u71 Z733 71),Z6688,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1931,Z7627,Z1931,Z1931⟩,(R u57 Z3022 57),Z5501⟩,⟨⟨(R Z1070 u69 69),(R Z6839 u28 28),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u121 Z2112 121),Z3545,Z5970⟩⟩,⟨⟨⟨Z292,(R Z6218 u75 75),Z292,Z292⟩,⟨Z1487,Z7082,Z1487,Z1487⟩,Z2454,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R u12 Z559 12),Z6460,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u100 Z1752 100),Z7316,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u126 Z2809 126),(R (R Z5343 u26 26) u90 90)⟩,⟨⟨Z804,Z6732,Z804,Z804⟩,⟨Z1977,Z7808,Z1977,Z1977⟩,(R u116 Z3106 116),Z5610⟩,⟨⟨Z1112,Z6886,Z1112,Z1112⟩,Z2185,Z3645,Z6006⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6292,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1579 u63 63),Z7144,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R Z2501 u128 128),(R (R (R (R Z4951 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z6556 u28 28),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1817 u67 67),(R Z7450 u28 28),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R (R Z2877 u117 117) u127 127),(R (R Z5377 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z6754 u28 28) u75 75),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2018 71),Z3327,Z5759⟩,⟨⟨(R u7 Z1148 7),(R Z6905 u75 75),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2240 u75 75),Z3718,Z6048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6118,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1276 121),Z6968,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2280,Z3787⟩,⟨⟨(R u1 Z398 1),Z6370,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1659,(R Z7212 u75 75),Z1659,Z1659⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R (R Z5207 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R Z704 u94 94),Z6636,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z7589 u28 28),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R u121 Z2958 121),(R (R (R (R Z5416 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R Z969 u67 67),Z6797,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u100 Z2068 100),Z3437,(R (R Z5852 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z6182 u75 75),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1427,(R Z7052 u75 75),Z1427,Z1427⟩,(R u45 Z2402 45),Z3840⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6418,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1720,(R Z7267 u75 75),Z1720,Z1720⟩,(R u116 (R u100 Z2695 100) 116),(R (R Z5322 u26 26) u90 90)⟩,⟨⟨(R u71 Z746 71),Z6700,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1954,(R Z7742 u28 28),Z1954,Z1954⟩,(R u121 Z3046 121),Z5510⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z6857,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u121 Z2125 121),Z3606,Z5978⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6232 u75 75),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1498 u94 94),Z7091,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2472,Z4930⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z6476,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1756,Z7398,Z1756,Z1756⟩,(R u126 Z2816 126),(R (R Z5350 u26 26) u90 90)⟩,⟨⟨(R Z809 u76 76),Z6736,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1987 7),Z7820,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3197 126),Z5636⟩,⟨⟨(R (R Z1126 u88 88) u94 94),(R Z6891 u28 28),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,Z2189,Z3677,Z6014⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6312 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1584,Z7159,Z1584,Z1584⟩,(R Z2506 u128 128),Z4984⟩,⟨⟨Z654,Z6576,Z654,Z654⟩,⟨(R u100 Z1849 100),Z7475,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u116 Z2910 116),(R (R Z5383 u26 26) u90 90)⟩,⟨⟨Z864,(R Z6758 u75 75),Z864,Z864⟩,(R u71 Z2023 71),Z3341,Z5772⟩,⟨⟨(R u71 Z1171 71),(R Z6913 u75 75),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2245,Z3737,(R Z6062 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21743 ok21743)
