import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s39399 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 7305658333195195957270) (lf 57349)) (node (lf 11074289796) (lf 954848888546983964) (lf 11074289796) (lf 11074289796)) (node (lf 112713566560397) (lf 918834384642424884) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177901) (lf 1144050653250650212) (lf 16175177901) (lf 16175177901))) (node (node (lf 221195) (lf 1053928083772227612) (lf 909828290939273254) (lf 221195)) (node (lf 1062946280693907596) (lf 8486484144393913319452) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734814781461) (lf 1053968763756265524) (lf 46734814781461) (lf 46734814781461)) (node (lf 1108019663920054450) (lf 134700241240086) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161191059) (lf 9060515892) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 1116998268757737512) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832853205) (lf 9371900858127027437632) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 134703463465030) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236557) (lf 1035944469373550603) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953940565911115702338) (lf 8043600165833586163756) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1053968771877191842) (lf 9150593983432754987092) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3309887) (lf 6493920523659648335884) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597573) (lf 3457393) (lf 828753601236353050) (lf 1597573)) (node (lf 1035927981531652230) (lf 8486276978811053899804) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465223) (lf 1053947873035026484) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332299202606) (lf 134702523547656) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 918820095555379332) (lf 119855827861544) (lf 101166881636400) (lf 918820095555379332)) (node (lf 16040468655) (lf 9150638988642703196188) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 8043699250522946633782) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130775) (lf 134701985955872) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312389) (lf 918834384642424843) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 117654455762984) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701903) (lf 8486511185782886891584) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211543) (lf 1103496271203270726) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 1144031962157006934) (lf 1302559) (lf 1302559)) (node (lf 12027736550504854511622) (lf 8855301941074556616748) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805726941351) (lf 8486484176279750525014) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342667) (lf 7674539165976971395084) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 999906875724562464) (lf 2483200005)) (node (lf 10994736874783047434250) (lf 1116978477548339228) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396716473473078771728) (lf 116554944118836) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1974385) (lf 1103478675124649996) (lf 1974385) (lf 1974385))) (node (node (lf 1302673) (lf 864785690750451723) (lf 122058139484248) (lf 1302673)) (node (lf 106114751783085) (lf 1116987273641295912) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553951382) (lf 8486511180285328752694) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1941725) (lf 1103490771363348516) (lf 1941725) (lf 1941725))) (node (node (lf 12282224791) (lf 954868679756480523) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 126450683117608) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699579551) (lf 9372026958916594040896) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178789) (lf 666607513789169672) (lf 3178789) (lf 3178789))) (node (node (lf 53330676293661) (lf 1053965465221333003) (lf 53330676293661) (lf 53330676293661)) (node (lf 13960249480) (lf 8855392013067104190508) (lf 13960249480) (lf 13960249480)) (node (lf 7584129065) (lf 9372026971011221946454) (lf 7584129065) (lf 7584129065)) (node (lf 3490133) (lf 909828289194442764) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 85770967089180) (lf 792723700276658212) (lf 188423)) (node (lf 3020251149) (lf 8855301932278463594524) (lf 3020251149) (lf 3020251149)) (node (lf 5704933443) (lf 1035947767908483124) (lf 5704933443) (lf 5704933443)) (node (lf 974931) (lf 1103478675661520916) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 1116987274648551468) (lf 1071978764487606360) (lf 5436219409)) (node (lf 1499315) (lf 918834384642424872) (lf 1499315) (lf 1499315)) (node (lf 1558297154224209946) (lf 7896125303430559924288) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260675) (lf 1103478677137915946) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1116998268757737483) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 864785690750517292) (lf 5033746499) (lf 5033746499)) (node (lf 15101313244) (lf 1117004865827799116) (lf 15101313244) (lf 15101313244)) (node (lf 3211569) (lf 7674593206973476683784) (lf 3211569) (lf 3211569))) (node (node (lf 12013854883) (lf 1117019160485757030) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173263995074) (lf 1008900881242652716) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407546245323) (lf 1080987063388242016) (lf 131407546245323) (lf 131407546245323)) (node (lf 3211615) (lf 6494001592850987663380) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548869) (lf 3391851) (lf 765694405930991638) (lf 548869)) (node (lf 56628003282983) (lf 1035913683047612444) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724033677) (lf 100062269456436) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929895) (lf 9150666053121420951658) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 42334217805837) (lf 1116978478555529244) (lf 1071957877524906022) (lf 42334217805837)) (node (lf 3288719403) (lf 8486511165991677591580) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 1080992560946430004) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523817079) (lf 134700241453078) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 128649974415367) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 112156897542184) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 8486466149786613104704) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 134705074077790) (lf 3162383) (lf 3162383))) (node (node (lf 2214830101) (lf 1117009264881107028) (lf 2214830101) (lf 2214830101)) (node (lf 11953940565911115702276) (lf 8633895976193365557292) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1892455) (lf 1144030862041186388) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 7305577262904345001996) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3391859) (lf 999883785980543002) (lf 1335443)) (node (lf 2751782949) (lf 9371720694350722990108) (lf 2751782949) (lf 2751782949)) (node (lf 6375989323) (lf 954875276826345524) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735783) (lf 1103492968507588616) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 139275) (lf 6711214087) (lf 999895880608448560) (lf 139275)) (node (lf 1071953480082866342) (lf 94561490010152) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 52232641372183) (lf 8265096208204882935862) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783927) (lf 134703462531104) (lf 17114783927) (lf 17114783927))) (node (node (lf 954848892909928580) (lf 963870381587218443) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1458346) (lf 1144031961552699432) (lf 1458346) (lf 1458346)) (node (lf 105784551419033653416149022) (lf 1035933474257403968) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326231) (lf 1103496271471706186) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 1035947770123173978) (lf 6375612447) (lf 6375612447)) (node (lf 15503909063) (lf 7896125292435443646508) (lf 15503909063) (lf 15503909063)) (node (lf 1108016365720846502) (lf 8486511197877514797142) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457357) (lf 738667307118886924) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 122052099637280) (lf 10000343173)) (node (lf 129204227498147) (lf 8264961085922410414108) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027432081) (lf 1117009263874179124) (lf 14027432081) (lf 14027432081)) (node (lf 7583965233) (lf 1103490769752735756) (lf 7583965233) (lf 7583965233))) (node (node (lf 1433759) (lf 963864884028997643) (lf 1071965570347876414) (lf 1433759)) (node (lf 132504104607917) (lf 112155286732840) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348821) (lf 1080963973644058678) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563640414) (lf 1103503965503078436) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 118209782145171) (lf 1008911876090232839) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732696719620923834398) (lf 139646433263656) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1144037465621446814) (lf 8486457149184428113996) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3162407) (lf 8191029983444245594120) (lf 3162407) (lf 3162407))) (node (node (lf 87046201075363972919820304) (lf 1144037459110920203) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979623499) (lf 8265105209906579554348) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621357445350457384) (lf 9150593986731289870426) (lf 1621357445350457384) (lf 1621357445350457384)) (node (lf 3490135) (lf 891789697939456012) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1237127) (lf 864776894657298443) (lf 891802892078989348) (lf 1237127)) (node (lf 97318390292645) (lf 8043735265026314502172) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 1144034160575987764) (lf 14430150867) (lf 14430150867)) (node (lf 679987) (lf 1103490770289606676) (lf 679987) (lf 679987))) (node (node (lf 11879456905) (lf 105557411659783) (lf 11879456905) (lf 11879456905)) (node (lf 1466515) (lf 100062269456424) (lf 1466515) (lf 1466515)) (node (lf 122610379350171) (lf 8486421113790339317824) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326211) (lf 1103503965905731626) (lf 3326211) (lf 3326211))) (node (node (lf 87421711769747) (lf 1008918473160097803) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161584323) (lf 981879282806980652) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 9372062994310682837068) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 792708307113869320) (lf 3326257) (lf 3326257))) (node (node (lf 8338730055520019054755) (lf 1080992560946429963) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 9150593961442522431532) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 9371981940512506298464) (lf 131407411962027) (lf 131407411962027)) (node (lf 3342687) (lf 7674755343157132083220) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548875) (lf 3539307) (lf 999900282413105174) (lf 548875)) (node (lf 88859811084653856798556166) (lf 774704901304713244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886822541) (lf 1116992771199516724) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574799) (lf 1103463281693196296) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 95118293082253) (lf 9060122664) (lf 891803991590617126) (lf 95118293082253)) (node (lf 3154468903) (lf 1035913683048103964) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 1144046255204073524) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800679) (lf 1103472078994309146) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801122323) (lf 131948911951883) (lf 46732801122323) (lf 46732801122323)) (node (lf 828762948696850582) (lf 1008922871206674472) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832738461) (lf 9371909865326282195008) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 134704133701694) (lf 3293455) (lf 3293455))) (node (node (lf 121506572230805) (lf 1008923973335646294) (lf 121506572230805) (lf 121506572230805)) (node (lf 13758931077) (lf 7527136367765052981292) (lf 13758931077) (lf 13758931077)) (node (lf 6912794663) (lf 9371981933915436531796) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 8191020978444014092300) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3252619) (lf 792724797103849504) (lf 1089541)) (node (lf 26940786647049) (lf 954848888547082268) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 1035940071326974004) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 1103512759717183496) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 253963) (lf 131948911853575) (lf 936856486981271620) (lf 253963)) (node (lf 62126769446959) (lf 954857684640038952) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609976631495) (lf 963870382527004726) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372063017957162926262) (lf 134705073340448) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10256632915856606773254) (lf 1035927978913873974) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11946770586) (lf 1080983764853276712) (lf 11946770586) (lf 11946770586)) (node (lf 140202833862875) (lf 1144019866924908608) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277083) (lf 1103512764549021776) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 1117012562409111559) (lf 4228112407) (lf 4228112407)) (node (lf 13356277897) (lf 9150503889449974857772) (lf 13356277897) (lf 13356277897)) (node (lf 9076870067985174806694) (lf 1035945568885309526) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 738667310608580620) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 7305658340891777351716) (lf 11074117765)) (node (lf 15771984035) (lf 7527136358968959959068) (lf 15771984035) (lf 15771984035)) (node (lf 16175079633) (lf 117654455762996) (lf 16175079633) (lf 16175079633)) (node (lf 132507191877809) (lf 1103503963892465676) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731789) (lf 94567060504620) (lf 8191291225207982391364) (lf 2214731789)) (node (lf 1080969475564880044) (lf 123151745187880) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1549291054346977364) (lf 9371981917422762115126) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 140204310388959) (lf 134702523793446) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12416376969) (lf 105559827677195) (lf 12416376969) (lf 12416376969)) (node (lf 35738356162593) (lf 1144040757645852712) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 8486466156383682871372) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 6125057697579801018376) (lf 3309863) (lf 3309863))) (node (node (lf 2885984291) (lf 131950455947364) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 9150548925446248644652) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 1144034160576069722) (lf 1925227) (lf 1925227)) (node (lf 3277145) (lf 999876089399148556) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740061023700435124228) (lf 954848888546885643) (lf 828759099599880230) (lf 9740061023700435124228)) (node (lf 130303739125925) (lf 8855392004271011168284) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698602707) (lf 1080987063388209204) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 1103503964429336596) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 116557292929076) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1116992771199516712) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 7896161332227578953792) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 1103490772168654896) (lf 3383707) (lf 3383707))) (node (node (lf 120407060603027) (lf 1080976068271767563) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 1053936877918650412) (lf 15235342531) (lf 15235342531)) (node (lf 6778806307) (lf 8486466160781729382484) (lf 6778806307) (lf 6778806307)) (node (lf 3506485) (lf 909801897425715208) (lf 3506485) (lf 3506485))) (node (node (lf 55528357437477) (lf 1117024658043895920) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495239061920104460) (lf 1080958476085919788) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071986469458690218) (lf 9372063005305799114848) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3473761) (lf 8191291198819703324692) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 999881586957287446) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 7822194192156302082076) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898132620) (lf 981890277923356724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324271) (lf 1103472077786349576) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112710479093893) (lf 105562176487464) (lf 1071947978161979430) (lf 112710479093893)) (node (lf 7449468967) (lf 1144000075715608604) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 8486367065097252634678) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 134700509888538) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046450943836164) (lf 139647037456436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107986675685179542) (lf 1117009263874179112) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 69825498701915) (lf 8855419045659984740416) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 1103496271069052996) (lf 3227925) (lf 3227925))) (node (node (lf 120956816408724) (lf 1035945568885194763) (lf 120956816408724) (lf 120956816408724)) (node (lf 56630687883331) (lf 8265006130714777223212) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526599) (lf 9372026969911710318676) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 6051225687487578062860) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 93464394285088) (lf 4630585349)) (node (lf 1400875) (lf 85768618278940) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 1144026463994478644) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 134699569905676) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 647199) (lf 139647037456424) (lf 1071965575314260038) (lf 647199)) (node (lf 91880723694654925561987088) (lf 94564711235624) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122609976533143) (lf 9371909859828724056118) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905708437688) (lf 1103478676735262756) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 84023517546408279781031942) (lf 1144014369970962486) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 434221) (lf 1035951066443415592) (lf 434221) (lf 434221)) (node (lf 140202833862815) (lf 9371981922920320254016) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211553) (lf 5682227753418909384712) (lf 3211553) (lf 3211553))) (node (node (lf 14966579355) (lf 123154362826848) (lf 14966579355) (lf 14966579355)) (node (lf 114362498449544) (lf 8265096202707324796972) (lf 114362498449544) (lf 114362498449544)) (node (lf 8121098343) (lf 8855473100950141190230) (lf 8121098343) (lf 8121098343)) (node (lf 3375445) (lf 7453277316283856453644) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 126452897726475) (lf 828755800930730020) (lf 13221798021)) (node (lf 3288703019) (lf 8265006121918684200988) (lf 3288703019) (lf 3288703019)) (node (lf 1080987069898653840) (lf 1117010363385823284) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1085498367919390896) (lf 134700106776596) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473609) (lf 1053936877918584839) (lf 1071965570348023878) (lf 3288473609)) (node (lf 1080969475564863632) (lf 131948911951912) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1794139) (lf 9150666024534118629430) (lf 1794139) (lf 1794139)) (node (lf 17114710238) (lf 1103496269055787046) (lf 17114710238) (lf 17114710238))) (node (node (lf 12349259924) (lf 1053947873035026443) (lf 12349259924) (lf 12349259924)) (node (lf 1581232) (lf 1117024657037197352) (lf 1581232) (lf 1581232)) (node (lf 1585320401457315872) (lf 1008918473428697164) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244331) (lf 8191093033839028895752) (lf 3244331) (lf 3244331))) (node (node (lf 11476967587) (lf 139646433263627) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 8634058105779951190060) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098570) (lf 9150666044325327929434) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3440987) (lf 8191048004439824875540) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1188972292932182022) (lf 85770967482396) (lf 8191147093527231856678) (lf 1188972292932182022)) (node (lf 130304007577741) (lf 8265105201110486532124) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 128649974808628) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 1103473178237517846) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 119852807651335) (lf 1812127763) (lf 1812127763)) (node (lf 11437260579116744491030) (lf 1008911876090232872) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999920078253801626) (lf 8486457142587358347328) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260681) (lf 1103503966308384816) (lf 3260681) (lf 3260681))) (node (node (lf 14698111123) (lf 1008922873824018516) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 7084369473998944649260) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 9150566961834990714964) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 666609712812425228) (lf 3522871) (lf 3522871))) (node (node (lf 88255274378863047984037892) (lf 774704900767809564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121510062301387) (lf 9150638997438796218412) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177963) (lf 1080992560946430052) (lf 16175177963) (lf 16175177963)) (node (lf 3391845) (lf 738672808166719510) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 747680007421476886) (lf 90117)) (node (lf 94569074278532) (lf 981870486713860124) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849485) (lf 954863182198259764) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 9150666050922397696102) (lf 15906480301) (lf 15906480301))) (node (node (lf 352267) (lf 1053928081825431563) (lf 936849888703545382) (lf 352267)) (node (lf 1062944631225090188) (lf 8855419025868775440412) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 1080990361923141684) (lf 48933972254741) (lf 48933972254741)) (node (lf 2040053) (lf 1103489670912180246) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 6711312395) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 1144019866924613672) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853197) (lf 8043744292016778559552) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 134703731900490) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 1053958868151468043) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868503918561476612) (lf 8264961094718503436332) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6778806341) (lf 1035944469373681748) (lf 6778806341) (lf 6778806341)) (node (lf 3350935) (lf 828743704692031500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3482023) (lf 8191102050933888303130) (lf 1204359)) (node (lf 8486322024707295297670) (lf 8633850931400998748188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 1080969471201902644) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090855) (lf 134699301715976) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 918828891648401540) (lf 119852807553035) (lf 891809489148756016) (lf 918828891648401540)) (node (lf 11745452199) (lf 9150666010240467468316) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 8265060179407863906358) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 16443179040) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295474325) (lf 954863185621057590) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 1035945568885194792) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451415) (lf 8634085138372831739968) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 134703462678598) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 1144031961552699403) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 9150449846254446313516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 8855419057754612645974) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375437) (lf 693631314334793740) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 111056580591648) (lf 4630683653)) (node (lf 11745468587) (lf 1144000075715215388) (lf 11745468587) (lf 11745468587)) (node (lf 12396716473473078755344) (lf 1035944469373550644) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7584211025) (lf 134702523580428) (lf 7584211025) (lf 7584211025))) (node (node (lf 1433745) (lf 918828887084204043) (lf 130854232637528) (lf 1433745)) (node (lf 132503030849709) (lf 1144008871808172072) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108003719927611542) (lf 9150593966940080570422) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16376496348) (lf 1103492970386636836) (lf 16376496348) (lf 16376496348))) (node (node (lf 14429708439) (lf 963875882433953856) (lf 14429708439) (lf 14429708439)) (node (lf 69823350956063) (lf 128649974808616) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144037465621479638) (lf 9372062987713613070400) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195173) (lf 6124985639985762959368) (lf 3195173) (lf 3195173))) (node (node (lf 53330676293649) (lf 1080987063388209163) (lf 53330676293649) (lf 53330676293649)) (node (lf 1663051) (lf 9150539918246993887276) (lf 1663051) (lf 1663051)) (node (lf 8120999977) (lf 9372062999808240975958) (lf 8120999977) (lf 8120999977)) (node (lf 3359063) (lf 936849886958714892) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 85765396856843) (lf 909828290805055524) (lf 319495)) (node (lf 26941055082509) (lf 9150449837458353291292) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 1053962166686400564) (lf 5704933395) (lf 5704933395)) (node (lf 974899) (lf 134702523645972) (lf 974899) (lf 974899))) (node (node (lf 9731940489) (lf 1116987273641295883) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 954863182198259752) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 8043699256020504772672) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3285391) (lf 134702523826218) (lf 3285391) (lf 3285391))) (node (node (lf 10404098780955983101962) (lf 1144019867529101376) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 6644359235) (lf 918828887084269612) (lf 6644359235) (lf 6644359235)) (node (lf 123709958095056) (lf 8855473095452583051340) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244337) (lf 8191102041038283653128) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 1117019159478976523) (lf 15235080355) (lf 15235080355)) (node (lf 128657491845314) (lf 8486511174787770613804) (lf 128657491845314) (lf 128657491845314)) (node (lf 131407546245291) (lf 1117015860944076896) (lf 131407546245291) (lf 131407546245291)) (node (lf 3244383) (lf 828753600833699860) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 155655) (lf 3441003) (lf 7305703369191469744150) (lf 155655)) (node (lf 56628540153895) (lf 1080949679992406044) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301325) (lf 1035927976698888244) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826572574827) (lf 9372026982006338224234) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 80999653353768227677749252) (lf 1144000076319801372) (lf 891803990382592038) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 8634085118581622439964) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 1117021358502264884) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147495) (lf 1103503964563554326) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 128651921014836) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 1035940071326973992) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304989) (lf 8634040102376557953088) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 134706147819630) (lf 3211535) (lf 3211535))) (node (node (lf 2214830093) (lf 1144030862645379156) (lf 2214830093) (lf 2214830093)) (node (lf 13758931139) (lf 8855256905078282829868) (lf 13758931139) (lf 13758931139)) (node (lf 6913024071) (lf 8634112170965712289876) (lf 6913024071) (lf 6913024071)) (node (lf 3227973) (lf 7453151215494289850380) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3424627) (lf 1071941381092212762) (lf 1597587)) (node (lf 26940786663433) (lf 819740897712701468) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 963882476215304244) (lf 7449731147) (lf 7449731147)) (node (lf 132507192058031) (lf 1103496267042521096) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253969) (lf 6711214091) (lf 1071953475720118320) (lf 253969)) (node (lf 1450033) (lf 819749693805658152) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 954863183272247350) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 134703730999328) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 981884783385329718) (lf 1237015) (lf 1237015)) (node (lf 1458330) (lf 1008926169741606952) (lf 1458330) (lf 1458330)) (node (lf 105785658228184424664121374) (lf 1053947873035321408) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162395) (lf 134703731114058) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 1035947767908483083) (lf 2080595991) (lf 2080595991)) (node (lf 127008023044291) (lf 8043699245025388494892) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071983720075411622) (lf 8634085150467459645526) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490125) (lf 909804095509102604) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 130849266401312) (lf 11074084997)) (node (lf 15772000427) (lf 819740900799725596) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353741) (lf 1144030862041055284) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792661942320) (lf 1103492968776024076) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 95668115996806) (lf 981879285827190828) (lf 111056580591678) (lf 95668115996806)) (node (lf 132503030833297) (lf 116553870114856) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882133) (lf 1116992771199893558) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563640382) (lf 1103512761596231716) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7896026205551422750854) (lf 1008911878707740736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 96114251527134608588390430) (lf 1053968763756265512) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1144036915530088606) (lf 8855392030659290234956) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3211559) (lf 693629111553441800) (lf 3211559) (lf 3211559))) (node (node (lf 10625756967207516225552) (lf 126450683117579) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 58829979639883) (lf 963864884968865836) (lf 58829979639883) (lf 58829979639883)) (node (lf 1621361843396968488) (lf 1035947767908565082) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3178841) (lf 909804096448970764) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1368199) (lf 918820094950866972) (lf 909817290588504100) (lf 1368199)) (node (lf 97318390292621) (lf 8265096193911231774748) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 123152013983796) (lf 14698586323) (lf 14698586323)) (node (lf 1666396739890462770) (lf 1103492969312894996) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14026940553) (lf 105562176487476) (lf 14026940553) (lf 14026940553)) (node (lf 29140480991253) (lf 1035927976698888232) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 8855355995265201438784) (lf 121510733373595) (lf 121510733373595)) (node (lf 3482023) (lf 134702523875376) (lf 3482023) (lf 3482023))) (node (node (lf 10671595675) (lf 112156897542155) (lf 10671595675) (lf 10671595675)) (node (lf 15235326147) (lf 1008900880973856812) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 8043744303011894837332) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 8191147077034557440008) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 1117021359509012586) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 9371954890327439704108) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 9150639026026098540640) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375457) (lf 909808494495481876) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286739) (lf 3162479) (lf 8191246163922941165590) (lf 286739)) (node (lf 88859811120685952419553286) (lf 6715389547731715719196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854109071898132676) (lf 918839882200645684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574767) (lf 1103464381204840456) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112710479126669) (lf 3489988619) (lf 8191246172719034187814) (lf 112710479126669)) (node (lf 4228243499) (lf 1053928081826021404) (lf 4228243499) (lf 4228243499)) (node (lf 1098999269653364932) (lf 1144050653250650164) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523800663) (lf 134702523695130) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801187861) (lf 136347495333895) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986675685277862) (lf 116554944118824) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8265136760400524181660) (lf 8265123235300205346880) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326223) (lf 16442392638) (lf 3326223) (lf 3326223))) (node (node (lf 121506572230797) (lf 1008923970718318603) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295801989) (lf 7822284272944942678060) (lf 14295801989) (lf 14295801989)) (node (lf 61029808365639) (lf 8855491114249139077204) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211591) (lf 8781316788803793485836) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 3375481) (lf 101166210138144) (lf 872488965)) (node (lf 3288670245) (lf 963856087936040988) (lf 3288670245) (lf 3288670245)) (node (lf 1712209) (lf 1053954470104891444) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 1103463281961631756) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 385035) (lf 131948911853579) (lf 107764488273988) (lf 385035)) (node (lf 35737416605737) (lf 963864884028997672) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976631447) (lf 8486466144289054965814) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 134706147213344) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044682629126) (lf 1080963975187660854) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 532533) (lf 1117012562409111592) (lf 532533) (lf 532533)) (node (lf 123710025195679) (lf 8634112159970596012096) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293467) (lf 134705073340504) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 1117012563415990362) (lf 6375596055) (lf 6375596055)) (node (lf 14027382921) (lf 9371864818334892130348) (lf 14027382921) (lf 14027382921)) (node (lf 7584145509) (lf 1080981565830103126) (lf 7584145509) (lf 7584145509)) (node (lf 3260753) (lf 828753600296828940) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221601413) (lf 85770966892555) (lf 7674593222366639472676) (lf 13221601413)) (node (lf 1053937981860438178) (lf 7822284264148849655836) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 15101206673) (lf 1035945568885194804) (lf 15101206673) (lf 15101206673)) (node (lf 132507057660081) (lf 1103512759985618956) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288473613) (lf 94564711235595) (lf 999906875724726340) (lf 3288473613)) (node (lf 1080961229026328720) (lf 6711312424) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1549304248486510676) (lf 8855491097756464660534) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 140204243271902) (lf 134701314981926) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12416360585) (lf 1035933476472012864) (lf 12416360585) (lf 12416360585)) (node (lf 12953518256) (lf 1080992560946429992) (lf 12953518256) (lf 12953518256)) (node (lf 53332689952801) (lf 8855401037858544992332) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 6493992579054663139336) (lf 3326247) (lf 3326247))) (node (node (lf 2886000675) (lf 131948912345099) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 9371909854331165917228) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076801099) (lf 9150621008329054142554) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342681) (lf 1071933684510818316) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1188959098322862084) (lf 963856091224653852) (lf 792724798043455526) (lf 1188959098322862084)) (node (lf 130303739125901) (lf 9150539909450900865052) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134467) (lf 1117015860944044084) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 1103512760522489876) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 116553870114827) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680295) (lf 954868679756480552) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410684874907) (lf 8043735284817523802176) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 1103492971191943216) (lf 3178761) (lf 3178761))) (node (node (lf 14698127515) (lf 1144026463994478603) (lf 14698127515) (lf 14698127515)) (node (lf 14161633475) (lf 1080958476085526572) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 8855401042256591503444) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 999873890375893000) (lf 3359031) (lf 3359031))) (node (node (lf 55528894308389) (lf 1117024657037197323) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495237412451287052) (lf 1116987273641754668) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071986469458493610) (lf 1080990361923141732) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3490145) (lf 1071938082557329428) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1071939182068957206) (lf 1106053)) (node (lf 819750800901554310) (lf 7895981168451274506268) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854107422429315212) (lf 1008911876090232884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291535) (lf 1103473177297993736) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835717) (lf 112155286634507) (lf 792726998811541546) (lf 112711552835717)) (node (lf 7449600047) (lf 8855473069064303984668) (lf 7449600047) (lf 7449600047)) (node (lf 1098999269653250196) (lf 8633941017687197483062) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986667575) (lf 134701180551200) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 139646432870411) (lf 10537312403) (lf 10537312403)) (node (lf 1107986125593821334) (lf 1144030862041055272) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690001999) (lf 9150566950839874437184) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277077) (lf 134703328460868) (lf 3277077) (lf 3277077))) (node (node (lf 120956816408716) (lf 1053959967663112203) (lf 120956816408716) (lf 120956816408716)) (node (lf 12027664488512300269574) (lf 864785693166534700) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143526567) (lf 9372062998708729348180) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 6493947545257412608012) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 108863999754272) (lf 1409392645)) (node (lf 10994466657705893576714) (lf 1035913683047710748) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 53331750395921) (lf 963886874261880884) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144046262788374702) (lf 1103472078054785036) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 647215) (lf 139646432772107) (lf 936859785516154954) (lf 647215)) (node (lf 91882494582086001678942224) (lf 1035922479140667432) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804116066455) (lf 981884781036519478) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712106168) (lf 134702523777060) (lf 16712106168) (lf 16712106168))) (node (node (lf 10671546515) (lf 918839886160166976) (lf 10671546515) (lf 10671546515)) (node (lf 434205) (lf 1080987063388209192) (lf 434205) (lf 434205)) (node (lf 140202699612375) (lf 8855491103254022799424) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244321) (lf 630578716770140168) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 123152013983755) (lf 14966579351) (lf 14966579351)) (node (lf 114362498449544) (lf 954857685714108460) (lf 114362498449544) (lf 114362498449544)) (node (lf 7584145449) (lf 9150621006130030886998) (lf 7584145449) (lf 7584145449)) (node (lf 3391829) (lf 7674638245168773726220) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7231862348606289805445) (lf 136348502523915) (lf 7453250307880231714852) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 864776897073512476) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1144031961552699444) (lf 1728595) (lf 1728595)) (node (lf 132507124760752) (lf 1103472078591655956) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5435957257) (lf 1053936879865249836) (lf 8191291228506517274698) (lf 5435957257)) (node (lf 1466419) (lf 136347495333928) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 9372026953419035902006) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 134701315194918) (lf 3187075) (lf 3187075))) (node (node (lf 101165137297544) (lf 1080969472745799744) (lf 101165137297544) (lf 101165137297544)) (node (lf 1597507) (lf 1144046255204073512) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 8486511192379956658252) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309867) (lf 6494001586253917896712) (lf 3309867) (lf 3309867))) (node (node (lf 12013838499) (lf 1053968763756265483) (lf 12013838499) (lf 12013838499)) (node (lf 119860459299010) (lf 8855419034664868462636) (lf 119860459299010) (lf 119860459299010)) (node (lf 1630363545429098538) (lf 9372026973210245202010) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473755) (lf 738671705165398036) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122437) (lf 85768618082315) (lf 101166210334758) (lf 1122437)) (node (lf 130303739076749) (lf 963856088875843612) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043744303020015894674) (lf 131948912345140) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 1103475377260806166) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 119855827861556) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 105559827677224) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990912328639266970) (lf 8634031095177303195712) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293449) (lf 1103512762401538096) (lf 3293449) (lf 3293449))) (node (node (lf 981871590655615122) (lf 1008922871206674443) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 55531042021443) (lf 7527091331768779194412) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007331) (lf 1008922871475208276) (lf 15504007331) (lf 15504007331)) (node (lf 3162431) (lf 6051198665889813790732) (lf 3162431) (lf 3162431))) (node (node (lf 94569074278532) (lf 85765396955164) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323595) (lf 9371999926323713490988) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726093) (lf 1117021358502264932) (lf 15906726093) (lf 15906726093)) (node (lf 3424613) (lf 6494001593950499291158) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 8191102048734865047574) (lf 155653)) (node (lf 11544076420) (lf 1008892084880736284) (lf 11544076420) (lf 11544076420)) (node (lf 130305886871693) (lf 963870381587218484) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218401956012) (lf 9372026979807314968678) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 614411) (lf 1080949681536499740) (lf 101166210547750) (lf 614411)) (node (lf 1062946280693858444) (lf 9150566931048665137180) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522516036) (lf 1117019159478976564) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007253) (lf 1103490770423824406) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 126452897726516) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 963882476215304232) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 8265105220901695832128) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 134704134553680) (lf 3260685) (lf 3260685))) (node (node (lf 1946378253) (lf 1080980467862077524) (lf 1946378253) (lf 1946378253)) (node (lf 11953940561512599404548) (lf 819749696892747820) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 1080980466318475348) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 666609714825691148) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3506545) (lf 101165405241370) (lf 1335431)) (node (lf 26940786663461) (lf 8855211860285916020764) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 1116998268757737524) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 1103489669972656136) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918828892453732493) (lf 123154362794024) (lf 8191246178216592326704) (lf 918828892453732493)) (node (lf 16040452267) (lf 9372026939125384740892) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470535) (lf 8486421108292781178934) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114783975) (lf 16442179616) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408773) (lf 954863182198259723) (lf 14295408773) (lf 14295408773)) (node (lf 136352328261814) (lf 1080981565829988392) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364418639) (lf 8855446067257749012544) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277079) (lf 1103503967784779846) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 1008926169741606923) (lf 2214846487) (lf 2214846487)) (node (lf 14430036163) (lf 9371810775139363586092) (lf 14430036163) (lf 14430036163)) (node (lf 135805189808295) (lf 9150566962934502342742) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391821) (lf 8191048000041778364428) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 999910174259494944) (lf 4630814725)) (node (lf 129204361732267) (lf 7084369465202851627036) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101206733) (lf 1053958868151468084) (lf 15101206733) (lf 15101206733)) (node (lf 7584210993) (lf 134699570151436) (lf 7584210993) (lf 7584210993))) (node (node (lf 1302663) (lf 954857688062918700) (lf 108857557303358) (lf 1302663)) (node (lf 132504104607919) (lf 100059182432296) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553853078) (lf 1035927976699265078) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089087) (lf 1103496268921569316) (lf 2089087) (lf 2089087))) (node (node (lf 14429905047) (lf 981890280943468608) (lf 14429905047) (lf 14429905047)) (node (lf 69823216672815) (lf 131948912345128) (lf 69823216672815) (lf 69823216672815)) (node (lf 1008928926708973726) (lf 7896161338824648720460) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227941) (lf 6493920521460625080328) (lf 3227941) (lf 3227941))) (node (node (lf 10625612834976808796176) (lf 1117015861950873696) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 50033081294923) (lf 9371900847131911159852) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121098281) (lf 1008926170010091610) (lf 8121098281) (lf 8121098281)) (node (lf 3408215) (lf 101164465717260) (lf 3408215) (lf 3408215)))) (node (node (node (lf 581639) (lf 819740903148535836) (lf 101166076330020) (lf 581639)) (node (lf 3020201997) (lf 9371810766343270563868) (lf 3020201997) (lf 3020201997)) (node (lf 6107619411) (lf 1080983764853276724) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 134700107022356) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 1144008871808172043) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 963870381587218472) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287405265141786) (lf 8265060184905422045248) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293443) (lf 134701583417386) (lf 3293443) (lf 3293443))) (node (node (lf 85232590831888008332066826) (lf 1144019866924613643) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 954857684640104492) (lf 13356277955) (lf 13356277955)) (node (lf 15101313232) (lf 9150621000632472748108) (lf 15101313232) (lf 15101313232)) (node (lf 3260721) (lf 828759097586614280) (lf 3260721) (lf 3260721))) (node (node (lf 12013887651) (lf 1144040758250029158) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 8634085127377715462188) (lf 1679437) (lf 1679437)) (node (lf 130307900137643) (lf 1144037459110953056) (lf 130307900137643) (lf 130307900137643)) (node (lf 3277151) (lf 765693306419363860) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 792716003695263766) (lf 155659)) (node (lf 56628540203047) (lf 1116978477548240924) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323533) (lf 1053942375476805684) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574823) (lf 9372063014101892137072) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81000833945388945089052676) (lf 94560953106443) (lf 91265371193382) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 8855446047466539712540) (lf 4228259887) (lf 4228259887)) (node (lf 121510330785989) (lf 1144042956669141044) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147479) (lf 1103512760656707606) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 128649974415371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1117004865827602472) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 8855401031261475225664) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 134703328297022) (lf 3244303) (lf 3244303))) (node (node (lf 1946329101) (lf 1144030862041055243) (lf 1946329101) (lf 1946329101)) (node (lf 14295802051) (lf 9150404810258172526636) (lf 14295802051) (lf 14295802051)) (node (lf 7449927751) (lf 8855473099850629562452) (lf 7449927751) (lf 7449927751)) (node (lf 3260741) (lf 7674512144379207122956) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597603) (lf 3506547) (lf 747687700647411744) (lf 1597603)) (node (lf 3288670247) (lf 864776894657495068) (lf 3288670247) (lf 3288670247)) (node (lf 6375989319) (lf 981896874993221684) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735727) (lf 134699301928968) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 385041) (lf 126452897726504) (lf 12348751934) (lf 385041)) (node (lf 35737416622121) (lf 864785690750451752) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038939215151126) (lf 8486457137089800208438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 134704133701664) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832446984211) (lf 1008906381149601846) (lf 47832446984211) (lf 47832446984211)) (node (lf 1392794) (lf 119853479051304) (lf 1392794) (lf 1392794)) (node (lf 105785658228184424395685918) (lf 1080969471202197568) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195163) (lf 134704133767248) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 1053962166686400523) (lf 4228112411) (lf 4228112411)) (node (lf 1035945575395639430) (lf 8265060173910305767468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1108012517094375590) (lf 8855446079352376918102) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3178833) (lf 828752500785184780) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 6494001601647080685604) (lf 13221568645)) (node (lf 11745452195) (lf 8633895967397272535068) (lf 11745452195) (lf 11745452195)) (node (lf 123709085556881) (lf 981902372551442484) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107217) (lf 1103496267310956556) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1187857) (lf 981879282806915083) (lf 114355115524158) (lf 1187857)) (node (lf 132504104607889) (lf 117653515960360) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769431) (lf 8855473083357955145782) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563509310) (lf 1103475378334548006) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10134659209) (lf 1008911876090232843) (lf 10134659209) (lf 10134659209)) (node (lf 11732696719070564040734) (lf 1080990361923141672) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843297) (lf 9150539935839179931724) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 738665108095631368) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 128649974808587) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 8634040091381441675308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1621361844068073512) (lf 1080983764853358682) (lf 1621361844068073512) (lf 1621361844068073512)) (node (lf 3211609) (lf 8191264172823892541452) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1630343) (lf 918820090991050763) (lf 999889283538681892) (lf 1630343)) (node (lf 130304007577771) (lf 954848889621086236) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 1035951066443415604) (lf 14295916739) (lf 14295916739)) (node (lf 2023669) (lf 1103496267847827476) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 105557411659787) (lf 14027202705) (lf 14027202705)) (node (lf 3557072917) (lf 1053942375476805672) (lf 3557072917) (lf 3557072917)) (node (lf 122610245066955) (lf 9150503900445091135552) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 134701986070576) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 1035940071326973963) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624729795) (lf 94564711301164) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 8265105231896812109908) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 101164197281800) (lf 3424565) (lf 3424565))) (node (node (lf 29139809902627) (lf 1117021358502264843) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535388872717) (lf 1035922479141126188) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207851638955) (lf 9150666047623862812768) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408225) (lf 8191264177221939052564) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548883) (lf 3244399) (lf 909809594007109654) (lf 548883)) (node (lf 88859811120685952352403462) (lf 7084324429206577840156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8117504253868195217548) (lf 954868679756480564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324327) (lf 1103466580228128776) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552868493) (lf 100064618266664) (lf 909818390100131878) (lf 112711552868493)) (node (lf 7449468971) (lf 1080949679992897564) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653364884) (lf 7896071254737473241142) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8523800631) (lf 1103489671180615706) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801122309) (lf 136348502523956) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107986675685277846) (lf 1035944469373550632) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1826911) (lf 981890278594658368) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 134705073340478) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 117656804687958) (lf 121506572181645) (lf 121506572181645)) (node (lf 954875284410613892) (lf 7896071249239915102252) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 56631493189671) (lf 9371999948313946046548) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227975) (lf 7305586270103599759372) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 936839987327189024) (lf 1409359877)) (node (lf 2751766537) (lf 981870486713958428) (lf 2751766537) (lf 2751766537)) (node (lf 53331750412365) (lf 1080976068271767604) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452463) (lf 1103464381473275916) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647179) (lf 136348502523944) (lf 1071964475802632260) (lf 647179)) (node (lf 62125695672361) (lf 981879282806915112) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211661586583) (lf 8855401025763917086774) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716307161176) (lf 1103473179177041956) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256777044238822162438) (lf 1080963973643681803) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 532525) (lf 1144034160575987752) (lf 532525) (lf 532525)) (node (lf 140202833862871) (lf 8855473088855513284672) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326235) (lf 134706147213400) (lf 3326235) (lf 3326235))) (node (node (lf 6375858207) (lf 1144034161180262490) (lf 6375858207) (lf 6375858207)) (node (lf 14027366537) (lf 7896161321232462676012) (lf 14027366537) (lf 14027366537)) (node (lf 8121016421) (lf 1117010363385938006) (lf 8121016421) (lf 8121016421)) (node (lf 3293521) (lf 7453250294686092181516) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074183301) (lf 9060122635) (lf 747687704002871332) (lf 11074183301)) (node (lf 1417261) (lf 7896071240443822080028) (lf 1417261) (lf 1417261)) (node (lf 16174948497) (lf 1053959967663112244) (lf 16174948497) (lf 16174948497)) (node (lf 132507124990160) (lf 1103464382010146836) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5435957261) (lf 1035922481355735084) (lf 909835982286176326) (lf 5435957261)) (node (lf 8855301943827497320592) (lf 126450682724392) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1549304248956297302) (lf 9150639002936354357302) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 17114775790) (lf 1103489671985922086) (lf 17114775790) (lf 17114775790))) (node (node (lf 101165137297544) (lf 1035933474257109003) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953518256) (lf 1117021358502264872) (lf 12953518256) (lf 12953518256)) (node (lf 53332287299617) (lf 9150548943038434689100) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162411) (lf 828752500516749320) (lf 3162411) (lf 3162411))) (node (node (lf 6644097059) (lf 136348502524004) (lf 6644097059) (lf 6644097059)) (node (lf 129206375243971) (lf 8265123224305089069100) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076604459) (lf 8855491117547673960538) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359067) (lf 675621313871790100) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740061023700435124228) (lf 1008892087498440732) (lf 7305703377987562766374) (lf 9740061023700435124228)) (node (lf 97318390243469) (lf 9371900838335818137628) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1144037459110920244) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 134700240994326) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 117656804573236) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680279) (lf 963875879145439272) (lf 34638307680279) (lf 34638307680279)) (node (lf 999920078253867210) (lf 8265096213702441074752) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211529) (lf 1103496269726875696) (lf 3211529) (lf 3211529))) (node (node (lf 10671579283) (lf 963886877550231636) (lf 10671579283) (lf 10671579283)) (node (lf 15235375299) (lf 1116987273641361452) (lf 15235375299) (lf 15235375299)) (node (lf 6913024035) (lf 9150548947436481200212) (lf 6913024035) (lf 6913024035)) (node (lf 3408183) (lf 5534689831825006821388) (lf 3408183) (lf 3408183))) (node (node (lf 55528894341157) (lf 1144046255204073483) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920055308) (lf 1144008871808630828) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1062978719843958954) (lf 1117019159478976612) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3514795) (lf 6125057705276382412822) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 738675003700281370) (lf 1204357)) (node (lf 1035923583015338118) (lf 8264916049926136627228) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 105559827677236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438291503) (lf 1103475376321282056) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112711552966797) (lf 116557292929064) (lf 891806190613872682) (lf 112711552966797)) (node (lf 11879702699) (lf 9150620974244193681436) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 8855301946572114755638) (lf 1761367) (lf 1761367)) (node (lf 17114800375) (lf 134701314785312) (lf 17114800375) (lf 17114800375))) (node (node (lf 14295408787) (lf 864791193073483830) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 981902372551442472) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701911) (lf 9371927879724791709760) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326229) (lf 1103503967650562116) (lf 3326229) (lf 3326229))) (node (node (lf 990878240020267148) (lf 1080981567373705302) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736546106338197510) (lf 8486367059599694495788) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127008828350631) (lf 8265123247394833252438) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162443) (lf 7305604284502109274124) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 936856480001851424) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1053928081825628188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502292496) (lf 981901273039798324) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1144046262788341934) (lf 1103473177566429196) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 81605370723245044590002182) (lf 94567060111404) (lf 111063023157322) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191824) (lf 1053936877918584872) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1108007568553951430) (lf 9150566945342316298294) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007277) (lf 134701180764196) (lf 2007277) (lf 2007277))) (node (node (lf 12282159251) (lf 918839882200645643) (lf 12282159251) (lf 12282159251)) (node (lf 368669) (lf 1117015860944044072) (lf 368669) (lf 368669)) (node (lf 122610245099679) (lf 9150639008433912496192) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277089) (lf 7674476113383164837896) (lf 3277089) (lf 3277089))) (node (node (lf 122056462254230) (lf 1035951068658057312) (lf 122056462254230) (lf 122056462254230)) (node (lf 13289160840) (lf 8486457131592242069548) (lf 13289160840) (lf 13289160840)) (node (lf 8121016361) (lf 8855491115348650704982) (lf 8121016361) (lf 8121016361)) (node (lf 3424597) (lf 792710506137124876) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 85770966990876) (lf 765702102512386084) (lf 1105927)) (node (lf 3020251173) (lf 8486367050803601473564) (lf 3020251173) (lf 3020251173)) (node (lf 5839167571) (lf 1008926169741606964) (lf 5839167571) (lf 5839167571)) (node (lf 132506990543024) (lf 1103473178103300116) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 3288604689) (lf 1053936877918584843) (lf 999910174259609674) (lf 3288604689)) (node (lf 3691421747) (lf 139646432870440) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275530) (lf 9372062982216054931510) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195139) (lf 1103503965637296166) (lf 3195139) (lf 3195139))) (node (node (lf 12349259912) (lf 1080969471201902603) (lf 12349259912) (lf 12349259912)) (node (lf 4765294659) (lf 1144050653250650152) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 9150593979034708475980) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522861) (lf 828753600028393480) (lf 3522861) (lf 3522861))) (node (node (lf 15235063971) (lf 1080990363466727526) (lf 15235063971) (lf 15235063971)) (node (lf 128656552321218) (lf 9150566939844758159404) (lf 128656552321218) (lf 128656552321218)) (node (lf 1630363545428901930) (lf 9372063002007264231514) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3490139) (lf 936830091722489876) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1187977) (lf 1035913685262712860) (lf 882806693175001126) (lf 1187977)) (node (lf 792728653582860428) (lf 9150548916650155622428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 136347495727156) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 1103478675795738646) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 119852807651339) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 1035933474257109032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999919527894007962) (lf 8855392024062220468288) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326217) (lf 16443179070) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 116557293060180) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 7822239236948668891180) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 8486511196778003169364) (lf 15772442819) (lf 15772442819)) (node (lf 3244351) (lf 6124985642184786214924) (lf 3244351) (lf 3244351))) (node (node (lf 11544076450) (lf 819740897712603164) (lf 11544076450) (lf 11544076450)) (node (lf 114912724082829) (lf 9150666019036560490540) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 1117024657037197412) (lf 15906726061) (lf 15906726061)) (node (lf 3457381) (lf 828753600967917590) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 7305676347593705472022) (lf 286725)) (node (lf 30239724216359) (lf 85768618180636) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323589) (lf 981884780365135924) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 9372063008604333998182) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 1080949679992307723) (lf 999900283486847014) (lf 1155085)) (node (lf 1433647) (lf 1008892085149630492) (lf 1433647) (lf 1433647)) (node (lf 1531272257522515988) (lf 1144040757645852724) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023543) (lf 1103496267982045206) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 126450682724363) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 1008918473160097832) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 963875880085143616) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 16443179096) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 1080980466318344203) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940565910645915652) (lf 8486322023603420708908) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1603336999258325028) (lf 1117009263874310228) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178821) (lf 7231790286609372577804) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 3359091) (lf 909811793030365210) (lf 1597575)) (node (lf 22542605918217) (lf 9150359765465805717532) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 1144019866924613684) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090799) (lf 1103490769484300296) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 918828892453707908) (lf 123151745089547) (lf 909823887658270768) (lf 918828892453707908)) (node (lf 16040452263) (lf 9372062967922403770396) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 9150503894947532996662) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783959) (lf 134703328296992) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108525670533) (lf 963870384875814966) (lf 117108525670533) (lf 117108525670533)) (node (lf 12013887643) (lf 1117010363385823272) (lf 12013887643) (lf 12013887643)) (node (lf 105785658228184424664186958) (lf 9150593972437638709312) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3293463) (lf 1103512763877933126) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 119853479051275) (lf 4228128799) (lf 4228128799)) (node (lf 15503777987) (lf 7822338316140471222316) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846534) (lf 1008923970986836054) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3440973) (lf 8781343810401557757964) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 114355115524128) (lf 9463472261)) (node (lf 11611234467) (lf 8043600157037493141532) (lf 11611234467) (lf 11611234467)) (node (lf 16174948557) (lf 1080980466318344244) (lf 16174948557) (lf 16174948557)) (node (lf 62129856716849) (lf 1103489670241091596) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433735) (lf 954857684640038923) (lf 999907975236206654) (lf 1433735)) (node (lf 106114751766673) (lf 105557411659816) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798001593970114710) (lf 1053942375477182518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826438225983) (lf 134701180977188) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 100615985488019) (lf 981890277923356683) (lf 100615985488019) (lf 100615985488019)) (node (lf 11732417495893667069982) (lf 136347495727144) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1144037465621479582) (lf 8265096220299510841420) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3309861) (lf 6051207670890045292552) (lf 3309861) (lf 3309861))) (node (node (lf 10625756950164884652048) (lf 1144037459715145824) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829174317131) (lf 8043744281021662281772) (lf 58829174317131) (lf 58829174317131)) (node (lf 1621361844068073572) (lf 8855446081551400173658) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3424599) (lf 909804095509348364) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122439) (lf 864776899422322716) (lf 1071957877390688292) (lf 1122439)) (node (lf 11068262641749675245580) (lf 7896161312436369653788) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839151123) (lf 1117012562409111604) (lf 5839151123) (lf 5839151123)) (node (lf 811059) (lf 1103489670777962516) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 100064618266676) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 1008906378532012072) (lf 1466531) (lf 1466531)) (node (lf 122610379350219) (lf 918839883811356736) (lf 122610379350219) (lf 122610379350219)) (node (lf 3318163) (lf 134701583630378) (lf 3318163) (lf 3318163))) (node (node (lf 10404368998033136959498) (lf 981896874993221643) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624713411) (lf 963864884029063212) (lf 13624713411) (lf 13624713411)) (node (lf 15101296848) (lf 9150666036628746534988) (lf 15101296848) (lf 15101296848)) (node (lf 3309873) (lf 792708305369038856) (lf 3309873) (lf 3309873))) (node (node (lf 15235113123) (lf 1144040757645852683) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 8855446056262632734764) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 9150621011627589025888) (lf 131407411962059) (lf 131407411962059)) (node (lf 3318163) (lf 792714904183635988) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 3506539) (lf 8191147084731138834454) (lf 286731)) (node (lf 88858040197222780681601030) (lf 1144000075715117084) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793800333) (lf 1080963973643681844) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856897071) (lf 1103458883646619656) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 81000834017446539126980612) (lf 3489988615) (lf 1071947978161766438) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 9150593952646429409308) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 1117024657037197364) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 134700509429786) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 131950455947316) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 963886874261880872) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832803997) (lf 9150548936441364922432) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 134703462531134) (lf 3260687) (lf 3260687))) (node (node (lf 86322065875085) (lf 981902375571374166) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295867589) (lf 9371765739143089799212) (lf 14295867589) (lf 14295867589)) (node (lf 7449927719) (lf 9150621005030519259220) (lf 7449927719) (lf 7449927719)) (node (lf 3342661) (lf 666609716570521612) (lf 3342661) (lf 3342661)))) (node (node (node (lf 873787397950718084) (lf 3539315) (lf 90165859352608) (lf 873787397950718084)) (node (lf 2751782921) (lf 918820090991247388) (lf 2751782921) (lf 2751782921)) (node (lf 7449731143) (lf 1008918473160097844) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485287) (lf 1103503963624030216) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 647185) (lf 126450682626059) (lf 909834889216999492) (lf 647185)) (node (lf 62125695688745) (lf 918828887084204072) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511405016791359471638) (lf 9150539923744552026166) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577650871) (lf 16442392608) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447049751) (lf 1008906378532012043) (lf 47832447049751) (lf 47832447049751)) (node (lf 11946770586) (lf 1035947767908483112) (lf 11946770586) (lf 11946770586)) (node (lf 123710025195735) (lf 1116998268758032448) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244315) (lf 1103503968455868496) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 1080983764853276683) (lf 6375596059) (lf 6375596059)) (node (lf 14027382981) (lf 918828888695078956) (lf 14027382981) (lf 14027382981)) (node (lf 1108016365720617126) (lf 9150593984532266614870) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211601) (lf 7453223273088327909388) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 828753601907441700) (lf 10000375941)) (node (lf 15772016811) (lf 9150404801462079504412) (lf 15772016811) (lf 15772016811)) (node (lf 132505178579089) (lf 1008923970718318644) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107185) (lf 134699570364428) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1140957193) (lf 1008900880973791243) (lf 122052099637310) (lf 1140957193)) (node (lf 864788446912544912) (lf 119852807651368) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 9150620988537844842550) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884026638398) (lf 1103478676869480486) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12416376981) (lf 105562176782400) (lf 12416376981) (lf 12416376981)) (node (lf 1581121) (lf 1117019159478976552) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 8265105227498765598796) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 747672307484590088) (lf 3260711) (lf 3260711))) (node (node (lf 2617548835) (lf 131948912345095) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 8855401020266358947884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1621361844068057128) (lf 1117012562409193562) (lf 1621361844068057128) (lf 1621361844068057128)) (node (lf 3227993) (lf 8781559983183671934988) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1122313) (lf 954848891969896476) (lf 828755801064947750) (lf 1122313)) (node (lf 95119232770189) (lf 8634031075386093895708) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1053965465221333044) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 134700107235348) (lf 2007267) (lf 2007267))) (node (node (lf 936845489248239752) (lf 112155286732811) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1387137825643986964) (lf 1080963973643681832) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 9371864829330008408128) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 1103489672657010736) (lf 3547567) (lf 3547567))) (node (node (lf 10537361555) (lf 1053954470104891403) (lf 10537361555) (lf 10537361555)) (node (lf 14161600707) (lf 1035922479140732972) (lf 14161600707) (lf 14161600707)) (node (lf 6778806339) (lf 963886875201421396) (lf 6778806339) (lf 6778806339)) (node (lf 3473717) (lf 8191246156226359771144) (lf 3473717) (lf 3473717))) (node (node (lf 29140078370853) (lf 1144042956669141003) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495239061920104516) (lf 1053936877919043628) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071986469458690250) (lf 9372026976508780085344) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3440993) (lf 936830092259754004) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 936831191771381782) (lf 548899)) (node (lf 127005875298467) (lf 7527046286976412385308) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707800064226900869260) (lf 963875879145439284) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324303) (lf 134699301470216) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95118293049477) (lf 100059182333963) (lf 999890383050309670) (lf 95118293049477)) (node (lf 4228243495) (lf 1116978477548732444) (lf 4228243495) (lf 4228243495)) (node (lf 1098995421161226388) (lf 864791190724673590) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986798679) (lf 1103496268250480666) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836931262867980292) (lf 136347495333899) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076626847213796245654) (lf 1080980466318344232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 8486484164185122619456) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 1103490773510832196) (lf 3195157) (lf 3195157))) (node (node (lf 86321998758028) (lf 1035945571099918422) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 8043645201829859950636) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 9150666041026793046100) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 675616915825278988) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 999890383049900064) (lf 2483101701)) (node (lf 3288670217) (lf 1008892084880834588) (lf 3288670217) (lf 3288670217)) (node (lf 62127843434573) (lf 1117004865827602484) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144046262788374758) (lf 1103466580496564236) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 385055) (lf 136347495235595) (lf 999907981276201030) (lf 385055)) (node (lf 62126769446953) (lf 1008900880973791272) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804653068487) (lf 9150548930943806783542) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712122612) (lf 1103475378200330276) (lf 16712122612) (lf 16712122612))) (node (node (lf 10256777044239291965446) (lf 1116992772206690358) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 532509) (lf 123152013983784) (lf 532509) (lf 532509)) (node (lf 123710025162911) (lf 9150620994035402981440) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178785) (lf 5460866824533992112136) (lf 3178785) (lf 3178785))) (node (node (lf 10671579287) (lf 1144034160575987723) (lf 10671579287) (lf 10671579287)) (node (lf 13960265924) (lf 8043735273822407524396) (lf 13960265924) (lf 13960265924)) (node (lf 6913040425) (lf 1144031961552814166) (lf 6913040425) (lf 6913040425)) (node (lf 3342673) (lf 765688908372852748) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221666949) (lf 105562176487435) (lf 8191102056431446442020) (lf 13221666949)) (node (lf 26941055131685) (lf 8043645193033766928412) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353681) (lf 1080981565829988404) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124990128) (lf 1103466581033435156) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2214731785) (lf 1035922479140667403) (lf 999907975236354118) (lf 2214731785)) (node (lf 1080969475564880016) (lf 128649974415400) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1549304248956297300) (lf 9371999931821271629878) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 17114775774) (lf 1103490771497566246) (lf 17114775774) (lf 17114775774))) (node (node (lf 10067542152) (lf 1053947874981527616) (lf 10067542152) (lf 10067542152)) (node (lf 1581240) (lf 1144042956669141032) (lf 1581240) (lf 1581240)) (node (lf 1585320401457315920) (lf 9371927886321861476428) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195179) (lf 7674584199774221926408) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 136347495727115) (lf 11208532131) (lf 11208532131)) (node (lf 129207314784459) (lf 981879283478380588) (lf 129207314784459) (lf 129207314784459)) (node (lf 58830516477995) (lf 9150639022727563657306) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391835) (lf 6051225691885624573972) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188972292462395396) (lf 1008892084880637963) (lf 792724799788285990) (lf 1188972292462395396)) (node (lf 130304007577765) (lf 8043744272225569259548) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569923) (lf 126450683117620) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 1103472078725873686) (lf 2023635) (lf 2023635))) (node (node (lf 3422724115) (lf 117653515960331) (lf 3422724115) (lf 3422724115)) (node (lf 34638307581975) (lf 981890277923356712) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867162) (lf 954868680830386240) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227913) (lf 134701986283568) (lf 3227913) (lf 3227913))) (node (node (lf 14698143899) (lf 981901276059746388) (lf 14698143899) (lf 14698143899)) (node (lf 8338874188302428700867) (lf 1144008871808237612) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 8265123246295321624660) (lf 15772475619) (lf 15772475619)) (node (lf 3424567) (lf 5682263784414951669772) (lf 3424567) (lf 3424567))) (node (node (lf 88253503491431971867082756) (lf 1144050653854679160) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724082885) (lf 9150620983040286703660) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071985919098699946) (lf 1144040757645852772) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3375461) (lf 7305649325995941199894) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 828752501724708890) (lf 1335429)) (node (lf 1035927981061849222) (lf 774704904525938716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 1035933474257109044) (lf 5436465227) (lf 5436465227)) (node (lf 110620845065368920025317422) (lf 1103478674856214536) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 774704907479523460) (lf 117656804573224) (lf 909820589123387434) (lf 774704907479523460)) (node (lf 11879702695) (lf 8855491083462813499420) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 9150449851752004452406) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130791) (lf 134701583253536) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 918834384642424839) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184567) (lf 1008923970718318632) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690001951) (lf 1008911876358930496) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162391) (lf 1103512763743715396) (lf 3162391) (lf 3162391))) (node (node (lf 120956816359564) (lf 1117010364392734806) (lf 120956816359564) (lf 120956816359564)) (node (lf 12027736550504384708614) (lf 8633941012189639344172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805726941383) (lf 981902373222563926) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195211) (lf 7453178237092054122508) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 107758045659168) (lf 4630618117)) (node (lf 10994736874783114616842) (lf 1080949679992504348) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12396716465226540220432) (lf 1008922871206674484) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1144045712696983726) (lf 1103475376589717516) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1187975) (lf 94561490010123) (lf 114361558040656) (lf 1187975)) (node (lf 91882494649641645491159056) (lf 1080958476085461032) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 999917328870719638) (lf 1008906378800791606) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007261) (lf 1103489671851704356) (lf 2007261) (lf 2007261))) (node (node (lf 14429642899) (lf 954868683179196480) (lf 14429642899) (lf 14429642899)) (node (lf 35738356211759) (lf 1144037459110920232) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202699612319) (lf 9150666030031676768320) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326241) (lf 5682263782215928414216) (lf 3326241) (lf 3326241))) (node (node (lf 35736342749213) (lf 1035951066443415563) (lf 35736342749213) (lf 35736342749213)) (node (lf 13960265864) (lf 8634031084182186917932) (lf 13960265864) (lf 13960265864)) (node (lf 8121098341) (lf 9150666042126304673878) (lf 8121098341) (lf 8121098341)) (node (lf 3473749) (lf 882806691430170636) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 774704900767711243) (lf 828759099465662500) (lf 73735)) (node (lf 24741897609229) (lf 8633941003393546321948) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 119853479051316) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 1103475377126588436) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 1080958476085461003) (lf 1071967769371279434) (lf 5436088337)) (node (lf 3691405347) (lf 864791188308672552) (lf 3691405347) (lf 3691405347)) (node (lf 1558297154224275482) (lf 7822338327135587500096) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3252619) (lf 1103512761730449446) (lf 3252619) (lf 3252619))) (node (node (lf 12349243528) (lf 1116998269764829248) (lf 12349243528) (lf 12349243528)) (node (lf 5033730115) (lf 819749693805723692) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095056) (lf 1080976068271964236) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178801) (lf 747672309095251976) (lf 3178801) (lf 3178801))) (node (node (lf 11476983971) (lf 1080990361923141643) (lf 11476983971) (lf 11476983971)) (node (lf 128657491853515) (lf 9371927868729675431980) (lf 128657491853515) (lf 128657491853515)) (node (lf 1630361895557480490) (lf 1035951066443448416) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3162463) (lf 999880487445200916) (lf 3162463) (lf 3162463)))) (node (node (node (lf 106507) (lf 1035913683047514123) (lf 891813892429758502) (lf 106507)) (node (lf 1062946280693907620) (lf 981870487385358364) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972369429) (lf 139646433263668) (lf 48933972369429) (lf 48933972369429)) (node (lf 1728691) (lf 134702523662358) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 123154362794036) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 1080969471201902632) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 9150539929242110165056) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 134703329247300) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236565) (lf 1035944471588290644) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021381) (lf 7896026213243641315372) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442787) (lf 8855446078252865290324) (lf 15772442787) (lf 15772442787)) (node (lf 3277119) (lf 6272559594774731063308) (lf 3277119) (lf 3277119))) (node (node (lf 94569074278532) (lf 864776894657396764) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849541) (lf 9372062976718496792620) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177933) (lf 1144046255204073572) (lf 16175177933) (lf 16175177933)) (node (lf 3506533) (lf 747680005676646422) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p39399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6b403182f723c10eb603683aca4ab46cc3be52538bfa0a02928c6250db1493e8da87818fce1e023d0c7830f41493622384128e5720fc395475180fe034c131803d01151b9600c86e50ea1492e0798130a49300ac1ca524783724822922c02d0729490e0eb8200a483050c261523f898616342518b231b62170c6dd523d8752130a91dc2a50c7d1c3e2a681ca817b1c3c05e523982a20c6a904c0ed01951d263a4808e8e47045c38dc8170e351c3602f80bd00be1c344188723241204c291bc647087d48d61a881c4a467114432e5231854e032c073819ea45f020c8e0522d819603940cf522b8f221bca914d1d903950f461b083d0a35f46bc05e51838522460a913c7930f3f21043cf5225853a032a384c05f00eb02f4384883f0de601d40038204a4470b2c065522180be48828d8c0bd236204ca3cac0bd0e121c3441f88310de61e54910c07300120e6a90fc0e5243548765a68b530c2a2d6a90dc06b053e032a90cc0792386072a90bc2f723254856019808ea4271bdc3ac521180be0e72902c0d9085a1644902520f8f5a10fa906c2a50b5a18fa389c7130179482e02f813287a317541e8520985e2086a886c5532219481e37b87b0a40b08dc36fc05f0dbd480e38480bc840b08141084829908620a4335520180be089c01b8070a3ff1bdc3b151fd81ae08ac1459192a3f7017c01c8072a3f30d4415f51f78aa611028fac1a1018203243638621069619041a782d6a327017c8da87e70ea2083c0098007232546d602f86fb0e4e46d28d7d1af04251dfe40b877ea33302f48cc81caa3e746cc397519d803202f48ce86dc8eb71f9c3ad51f1854218fa3c5c8310f1547be0ec82808f371e0c3cd47498e9202f28f6c05104de47ae0ec81fa8e171c2c05e519f817a467c0b1510d817a11048868708a3d30a8432a51e7a38607128f2c05f019e022c03991e38dee1c0a8f0c0f90261477e232851709bd477628b8de4904301ac41051db88be121211dc083047547668d9873aa3af1edc3c18706a3ab039413a82cea37b039413a91bc8dcb1f9c37251d3853e086a8e8c3a9098d473e3eb84de8ddb1bb43e04821853e20828e6c8490faf210c3eb5125a3661d623f7c5590fde1ad241bc839106d1c4638880bc8f77210c3dd47558eaa449415c51cb8d2614743664845908e21148b647178e2e210437a46e781c61b9a8e4c0c122f91d5e11e80bd233a1d5a8e3c83f0ea947165bb833317491d36418874ca3871cec37bc8310ded470603080bd236204e23b0c7570ec20aea380c8410e0146fe8c082baa31319ac8c487f6a37b014404f51b790821d5a8d7d1af0e9946b603191b68e931c2441f86fe8dcf011c04f46db8e921d4436d86e70de61e648d651bb8e1a02f236fc0bd0e121c3436d86df0de61e548d6d1ad00e946e64188794a36f074c10851b580e20014098476190821d82371c6e3017946ce4188722a3631c8c8d7c8310e191b8e371870e8ecf1b9c3b351ad80120e728d5c61516dd1c7e41f871ea353018401b80d7234f01c48bfc0bd22fe1bca398c8170e6146960f98da68e4b1e4439b46e38dc61c94098518fa31e1d228d1c1ab0261468641f87488e5b21043964791907e1e428cfc72d233b2104385519b8e6e071a8ccd17f0e6d465e06082cea32b1c9440b874ea32704c403891918e3e463e41f86f2a31b1ce48c5c8410e2d46264238826a30f1b9c3a85185909220264218808840b1d4405e86e70e2107f60fe801f0409460e0e9820ea30302f43af917f907e1c228bec04f013d20860eb821a8dd71bac410517b804200b40fd51798866104a8bbc6290da91de6342838f0a1a124a377c6ef0ef145d60f081e30d0145ce1059002a2e31f0435a86ed8dda20ea378c6f1108945be0a28316a2db1a24366476b90861daa378c6f110661ad28b5c6890d6945a688d802ea2cf1ef424341ff80a207fa8b2c6950d991dce4238772a2c7155c3dd88430fd945860918198a2bf119426f515d8d0a11a428781230929456e0958156a2b32e6c8abc33316d945562198654a2a70cec50f515188be121a8a7c6a10d6d20ae415866a8f7b20e43de514d8d3a1b528a5c05503fd45263dc87d5908e1f5235bc6830d6d451e26f91458cd61f6441c882a8f87211c3e1514386560cb41738252a28344ec340476d90721db289fc359227b0b3416280caa27700a40158580a273079c1528252a26f0a8c12951358aae1fbe41b88390fdd44ce34a834105f544c622e8484a25f076c0ec832ea25b12e4258810ca2570db41ed512986da0f8a6b1cd630b6616fc6b24d639ace16d46b151278e92449641f875ea24706ec25c85448ef720fc3bd512180120014000842109460e6c099911f8f2e447640b8724a237076c0ee8680a233195432e91178542032a88ac50908311f7e41f87dea227142420e51118c061b0a35dc6830d75443e21e8791221b20fc3d644c5854218f225fc4c50cee12fa885c55d0d8544261b383f707b5441e3019104896712cc0ac51058ce2440e28886c2a2030f242ee47f990861fe287fc60321fb142436150fb8792138a87cc5a321c943de22980caa1eb1b2c879c83321e3211c42250ef821605ea876c67b0cee16b42d382a7043543ae8758d7f099636b2875c4cd099e35ca874c68f0d69439e236846f005d43960ef82a30445438e28b846509b9) (ReplayFast.packedGroup 6 0x1b5a4aac08500fe1414281887f12da0cdc19e932907e2255446b89df08664d06164865ca64f4ce44ed930f010a020c9935339a6724c6c99fc6c30ce6241c19c88d7267b092c1945339a61e1b5431289df26724cee99a887ea6730204042850f0a0a14444c089ab12da4c1c99493378f521f6a99ac33b120d4c6e98d89df2667180498f5331854a4cbe0ec8252a6374c6c992532d8bf64cae4ed932113954ca6042807f26314c9699289caa64f177430386d4a64b4c84991c9db0bfa4c7a990c08501064c2298dc08500fe203c3d5931b0c064c7e46b931d8672241a98bc83710154c3e98786a713321a744f184cd0d0e19e4040808500fe0cac98b89ab02e621fc35a88350f4a202498589df067a235c301931b92da4c6621c83f0a62f1334989531582e60caa987c6a713321a744f184cd0d0e19b433c8081261e26ac989d1df26234c343ec530f93320cac36181730a0221fc4c0845d0d6a20d43dd84870226241a986c8370d694c2e04280830bf2272c4ed93098ada177a983c45f09c54c1603187992372461c8dd800f04214c0e042842b0fe94c0600e81faa5ff140c27d52fd80a60282889c3df07c60d9c88952fb80aa080297cc7010f253eee06d80cf01b23eea97bc23725eb0d84979c39d25e348ac03852ef8076018406892ed105e1c7c37f52ed830e022a975c28d06a20d1a974c03901b208dc03852e78aee17ba972c7110f020d1a971c0d307d600fc04752e18a16067a96fd22b00e54b7627f850902f6007405052db808e028296cc2a10ca218e296bc5310196008c0bd441b8c06106a96ac4ef21dd4b4e321858d0c3d4b4635386d4a523022c94881c6a59f0d440d3925ea59b06c417b8130a597035401f83ed011d47de14881d305ee47da964c03700e1496e2bf925aa58f00ac07f8101075a4b162cc859f0d0116062c08680a5871434960c6850d850dc628786c286df0dc41b78680a33f020c149919ea57f463c10851e185ee47848ca820ea4db09e493652bd894204ca95dc81325731f6426e5125a24a09028fbd1f704814ade22f84dca403073c900918f041d4ad621187f4a5671a9c29a86d6a56300cc1f692af80e64ab68f1808ca5571edc22052a98bf617d28cdc71f23354a9e2fc86250be54a96212920ea547194c36152a189b2059a94fc1ad02c54a7616b860105054a6e39e86e0a53311a43bc52978aaa10f294ac35d07354a4e07d814aa5231c0439c528f8422005c1ce528d8e321c0a945c55500f2470c0e350dfa1be10c486e528987da0232943c555038d4a1609991950429102e099911d0dc10656073819508160282941c6830d8547662a884a1038e47640995281895204e293fc7f52335483e3fa920ea4fb16140fc527b8906046218cc255063149e609991f302c949de38d86e0a4eb0d941d65273893a16241d6527184f61b0a8fbd1f70eb107de17681f6a4df0d741ce526d881a028a935c6a70da549a6223865c8ec30a243b0823c83bb07ec0ee85f4a4971eb421e52378bf61b0a90cc08b23fa1c0a90ac6f700f148460d1817f006a497a335c6ef0cd5482e073840901451d56041825703a21d521b5d21300e10da61b583690d011046028827b0822028a902c071240746448d151fd8dee01c28fcc7f30aad47de3a69182863305f404f4311862219e418c470d80d61c328fac43123e9479602f92188eab0a243aa474980fe1d22102c063040946be03191aea353038491b48478516481236dc0650db5210e0d291a89083036c21e483f884647da41cc28d23f10f4604283d0906301fc8f2482f834a492a416c06d241120ae0d2920a904706948fe481b8842484240cc07f242901c602f807080ef017c03b407380be01ca03cc05f00f1058e0408162841f018c107408f80fe023a11ec08304790596040816482cf02040b3439f80ca0e7a1cec0650739022e03f808a879f02141e7439b80ca0e6a1d1c06507450e8603283a0842b018c10a421180c60842109c063042504e6030813882670184099413580c204d209bc061026d04c60308130879b02141e6408d80fe023240bc43907dd09060418240847f020c11f4813907220aa3e3c8390f8d1dde41c87768ff720e43fd47a590861e92400c83110011f3e41887ce8e8b20c43a2471990621c623fac83f24051e7641f88128f0b20fc3ce475d8f0a1d723f9c7f50fe51f763fa87dc8f931fd43e447c18fea1f023d5c7f50f552036411880c8f53208c3d447fd90461ff2374c8470dd1201e42388068f071e0c40d48058f0620123f4c7830fd11f4e3c187d28f6f1e0c3db478f8f061e3a3f3c7e71031200e3f388028e8f1f9c3a347e5902e1f923e8c8170fa11cf640b873c8dbb210436e478990821e223a1c8410e8519ae417866a904f20b433546e9904e19aa00cc6e900311b8637080188dbb1b7400c525f81ae017c92f5267835a0a4c1a3518380c6460a8d1c0f900c2468a932c50f22c149760d1925ca3a701ac8e950f980d643e210dc06b0435088e0358222843f01ac10f421d80d60872110c06b044112563428494829701a40a5449b8d0a126a24bc685092d124e342849289331a1424c46b98d061ae2931c69f0d6d439603590e4a4c31cec0e247558eaa08f292fd1e700e1497604080f502fe058a90cc5552431496e2be802ea4b30a3406e83510571495e3018412a3c3)) (q (ReplayFast.packedGroup 6 0x802910c6f90f2e48822f6c5eb0bda169a975c1a725d51b6e36d821083d319ec33f81e8a8570b841955429839e0a6410854278a1e124aa12c43d23fb47f43d85423880250861b383daa83f03d40c18164a83b1aa436a541b851e034c8dd5419a2ea086aa0bc1ab01f204e2a0ac3750d01504e278912aa8230a4410a540f853e09ac0ef8252a81b041c25a814aa67306c409c4cb5a56632d288ac333181d44062af830121ed36f622685629b73179c6a9c37507b932d63468687196a4ce46d14cb58d1a1984343868f0d1636e465a86d70daa14e430386350c5e0b846de84d9133a0ca4195823902c244546a990fb2202502e40687daa22b032c226940b04a602543019114a817032c014821702f60c6c1898093029e4b8288ad1132229502618e8356a80f01a40338156a80b18a4a01c6a50da5500623493ff8d5e1a029fec3ad07794fee2858562a7f31aa436b53f58a324fd4332866127ef17648c286c8a7eb146499993ec890319942408586a7e71b049f8c19b0332013c05153ef8f561ffa9f6c51909b94fae30485730bb14fa6301809d0501492600e9248a57f4afc03853e78f8612b28bbc6a522ed4f9634f86b8a7c711142b353e186fa209c3e08484a7bf144420c523d8d5648f29eec50726ad4f6e7ed81811ef54f661e484dca7af0f242ef53d584020a0a97ac323278d20f621392f485fb1a3c17e86b50dde20f29e9c7c1107643a29e8c51909bd4f3e019807323c620629e6c81310954f2e155864aa793189432c53c78d421ae29e2c2a303be08729e1d1fb2783464409853bf853e4ee29dec0530145079e0f281e70d014eee04182890e214ee60eb821ca76f15249dac0c108b14ece0768458a763165c1d048af87ba0f8c28188aea75f021421487f4a75b0a5c0da91baa1a7013c9d550418a9e14b281fd03f0a9e1554820503fa1a6154c81f5045a08a43742a99042a08b153c2aa9044a757039413580a2908b211441953a988be137a180c06906014e9e238931aa74b15b42c352dfa5be0e6a331d1cd09bd17de2fb85fb07b50c0603684be85f30be43318300a74700cc1f4808ca743168c111539f8baa0f3a9cec0f902c54e6e8f1808aa4f7010c93d5399a25244ac2fd85f0a72f44247c553958906134238bc4830e2e01ca9c9c0f301f23dda38bc7170231103620680a30c0211629c8c6c3081a4dd28d8c06123614e3e0d5816323e604ca909d21304754e3602c802ea71715e43568680a7130b1c301809505014e1e14481d104ae08f29c2c42f0b1a0e729c1c647057d4e060db810302954dde14f82d2a6cb176c99dc23906514cce3ee884f0fb6203430585d90cbf197c36442d981ca028a168c2d901860b42996c2e106514c8e2889364a617278c4f3c9e715b6170463e49e78b8a16fc56949e3991e2b642e18c7a93bf43c436449db86461aea4e5c45d0992121a4dfc45d0992472c24389ab8f7a212a4c0c50b0ac125b628386c291af141c24948af88e213da22bc4572675139630586ca88af235c272880f08ae4c2c4ef445789ca203c46b845713ce0214041932289cb22bc4df850b13b626ac040808500fe1eac3ee9307130213943bc849312da0de41f948d7915e26fc2859376915f272c4ed89ab010a020422b89e7266a1f6c3d4880d11ae22bc4c0807f26ee14449b5896c91af4c2c99689df265225b2457c0850102115c4f389db13564cd43ed880d115e278c341850f11ad4c7e235877893b722bc4f185050d061b0c4e5933313be141422b89e7010a020c98f85fd0c06276c4b69351101e1eac042807f07e60de41be898126ff11ac24953338a0a4cca991d35126454cce45789e30d064ccc361537d8bf21b0a9bdc0e708b14c7633b86b691af272c99089db263a235c9bcc5fd0d854dde457928313c54dd607380a2a6e71ea41f953718a3215629b7c50108d612529b6c83522d522be45789caa6d70df41f9536988ba1eec242536788d612629b2c09d033d4d8e30386c8a6c31abc18a5343a6864d429afc469092d4d762288566a6b71ef42425359901a177a9abc469092922be2e188aea6ab1abc0a28314a6a7092c19753518c1617729a7c32b269b19cc361534b8a060f5c27a5347899e45aa9a1c8070f454cfe3f68556a66b146427044e58102021422d846b09c94cae41d86b4a2cf459c3ec5327906a1ad2992c505263705cc27b5223899e121c087819e920f11ac27a445788ae1f6c406890724464cfc995522388ae1f6c4069324920f241c4df850b267521fe161922290b319b436144e589c626aa22bc907137e13949a28081010a4d1c4c0930713564cd443f9343120e26fc272931b10b213dc0b684570da619b499344578c5a032c22b8562a69318b406553478d0a4c9e9a18907137e139498d86c3264e18044d588d709ee0cf40b9887e9333048c24a44e58102021428a85310a6a26ac4cc846509c94d0e993934313554d1633b86d6a687277c9a1869d13c616fc4e55343920e26fc99cc5310dad4c9e48389bf26360204042930709c2138c4c0851508b611944cc86a7097a157c1d78492a637020404284ff0a0e26ac9838980a61f0b241ac4955849617c2483d31b0102021499c89db12aa1b0c3428673120e26044e5833b264221fc407832b0fba05cc98389aa92ab4c6c9878081010a4c9c40787ab0fba25544d584e10a2a) (q (ReplayFast.packedGroup 6 0x25ec46e81730d82066c13cc27906b1228e21c855687e321dc3ae86c1010a01fc3ed87a926520fc445184330acd226e41282670bfa21ec28a88770d820204042833912f6226c3d187a90faa1fc427088cd02e62324463846b09f617962f2832c919321dc3ae83e511ca228c21c85570992133c46492f511c5239636085670336039c9f9489b810a01fc3ae83f1086621dc994889b11452096133882510f721ec2fe88a786660ce4460487b90ee0ccc4ac482584ce21dc3ae897111464ca43d387a30f7a1f544e68825114e4f2c47286d7067221ea9e5c6c102e6266e27b89938cfe0caa453c6c1010202142fe88a713060df498389ad02e64e9c27b899b08b61324242482590ee1d7499489cd0f5620943d187d508721b0404080851326269c47285fd13de4cd44d648e58672020404288e5266a23324e6c87712f526ee33c832893271b641ac8607279525ee19d8339110617f442f48cf8676233a4b8c6c10ac1233e19c885e914f17f44e648a3938217f419c88ce90ef21dc451808501064c849a889d891471d74042807f101e1eac99483f10866226c4dd85c1114d226e360856690f71a9434e84570b72238a43bc33b0eba0204042807f010625c42ef880f0f561f7499483f307e210cc44d887b114621dc27184650dae1a9c4c9487b90f64fec4dd48778d820df44518877134a25ec4d3c173296d228e360856291370204042851509c2226c2e088a70a62228a4b8c081010a020c33285730ada115c35286d50dae181c2ee880f0f561f7499484e31137226c4dd491183ae086a3aec75d12d6180c19c88d2913714c44d3475d8eba226c48885ff11bf0ce446f491191360ce4461489b8c02180c4b8475d86721d7430185c111351d762e0888c856b0b8418942678eba244413394dd11de180c15a54dda9ba240c3ae891104ce021403f83f10f46201c990890d0bfa0ad2a6ec2670eba192448842b5917e0ad44494811a622438a3aec6c10102021403f85f90bfe243447789032642203c3d587dd07e60de41be88f30eba23f4271845b09251d7636085f9121a240c990880f0f56021403f85ff11de0fcc1be88f306f24dfa133c07f0106537448886010bf222fc4868903264220443ae826703e2224aa6ec8930b82240aa6dc6a50da9536614f8220a9af00a400e82008f2b1e54001801125bd53560eb821ea62f4c5c35a54d38cfa16b22fbc5f70be1534606c86daa99f464403954cd86ba0e7aa65d29302bd532607380a4a98f095c92c52f3854a17ac31c46dba5e61b6aa08c1d32821531602a8128a9870df49d254c186760cf45ba54bf81da1592a5ec0e905ad48660199218a977155422054b9a32a04da96dc0e325b552de23584f6a96b15ec01754b386be0f9c1e654b18bd622ba89bc1df226d48660679218a95f01142c28384a95b13c42a354aba95652b450881f3143d52b60f781f1147152ae4fc8a0703ea27eaa54c2cf0c020b5aa53c50b28dd0c3e2d585a7061e1aac0a554a583ae088aa51c24b04fd528614f821ca3e747cc0b3549f80a6027a8cec08101f206ac8ce4979a93e25e42668974a93f133c2658990a93b14440cf548d830e5232378c6f10d91526e26c8544a933188c2d5549789e205eaa4ac23b0eb64eeaa49c0c7017e0b4aa48c89d10ba044c448548f836612a4099548d84c6022aa45c1b128b9522619b82b8a657140c20c47c98d1a12ac3e4932aa90f061c068808ca90b1abc18d54838602267aa40c3eb01194a3601d80d1251951fe036806b0d5616b2411c2f7104551f635584c6a8f7098c04754798d1a1ad2a3bc6ed090951d63798070a8e70cec439547183a608128d6c291235948061139200a8df1804361546d834a072aa35c62f0da951a60b9942a90eb21d419d88fea8cf1e5c8dc911d237600340995465841622d2a31c67b0cea130aa30c8890382257aa2fd3030de5517614b9216a8b724542d7c33b111116ae2d786750b554a360c3928ca8b31a24364545787ae17baa1cc603013a10727a5c6a528713d0601394569e7f0d841e64f3ba20605ea79ccf391e823cdc0c08f3e9e733ce479d81831e953ce60c3817f1e714a36046928d0231515e2ff85f907b94bce00b800725e5515634e86b8a8a70f941ca5451807201cca27c3850f121bd2808d01111394be697c808ca89b1a8c18f86b89e8f08bc7a3544b80da019c1df48ad915a277c35b54478666243a48ec333123951168ff82baa887031403680690a92510c2a3501192fe082c49149df818a1a844ef48ad915a01ac84b8069203251147b79011064208bc44a90c785ee433a456d445218e01a4036901300d640147b78591045e498c45649bd925a26f410588a4a18f01ac03694450946424c7b790110642511c44a82f7218d512634e86b6a88f01ac036822f21253dbe036806900ce3dcc7a484a31edd5116808832300d201b425f944192860ccc47a5011a88201a403684bf00d6430485b9011210e128c35c869f0d46265c493820b113d510e23884c2a883031435c93c713bf1a742a447eb93be1faaa1fc6c9287b47e4427543b8a0a05cc0cc543980da01ac31485aea86f2264a1ac333112140c6035806720623d3c1148f4ca06308bc11b9030a867151436b4f459e8a08bc7f0505385c20c6a7abd053045e3d5aa18c22b044e417aa17c95306662412a16c01b004a) (ReplayFast.packedGroup 6 0x542628c8dd6a28b19e41954a59aa4654241424a4594b20b7419d8a4494b32964529833b14ae298c5328a5b08be1a242b6914527d95496070920e9fbb294ca3d95251fba0cdc51b552591020cdc5209525145551eea3d8c1caa4b0d0417e552390ea4c3c11c8161064e5464a86d50d06660cec531951d94b6170c4ff550d87865474a8683371482548651c951f8b8627eaa8ecad72a3731e42e18c8aaa330f8c1ba83730d065374941868107f21a7c91d8654aa2f544c1f15515864a0552a89c02104015436a868c14a227112c889551186760ccc52c8a5714ca296c9ac9334aa1f1f54983550b84725094529950d066e28d4a858a38aa1b306460e950ba60e4d662b693590fb55426201934e90eb441c43a5507a2e2122aa82c4cf0915532ea65815ca20f140c0b9910709ed36463048d90908b211435a487590ea540e281950189ee53fe33886c2a9fb28fc19b8c22a9f7203442686caa9eb16fc611488194860cdc6134875910221d2442caa30226365a440c5030d8619b436b832729ea13cc11c83c31b7a521c034806b00da0c6c26394f70d0640fc19d888110f2222c442888910e621942b693510d12117416e94f99026202aa7bc44b0ac553d6279850304720f0c361866d0dae53d46de9486a9eb19b4341806900da2404485891511e22464263856d0d1223d42ef84cb262d53ce22782cb23f3107402c8284a07b40f452cc33b0666296281eca37066e306a42cc8590dad21d68fc903d10ea1124a43503d848e05e48fc903d0a060f4c20e8875072200baa78c31d062129be19d8a6ea9df133c2649482a9db4c9c3dd8809090a19942ef54eb854a196aa74cc1d29cf0cdc51c54e584020a12529d4e506760ccc52954e594620cdc60a5425947a0cdc610486790ce5092a71c2a50cad538636c86d70d4a4bcaa6fc7c11395537634e86d6a96703f409454ad83b208028fcd03d09e6140c1e9823904aa05e419382470d8619b436b91f9290e00bc22483910839528e7268e510aa638e28fcc66d0d060f0c1f2801b00d201ac03681290636131ca51843307ee47e4a56886f867621baa56c06d00d6019c02e94ad29ba044ca5954dd9ce239947338e5d1cd238440da803f052e10b40678748a95b01ac0348e451c6638d471e811305ee21928fcc8f112022464a46890b11ea15b42ef851d23f2203aa51c06d00d601a4033841d06f2528ca56833b296701ac0348067106221947118e1b05ee384aa56ce451c1e38cc7248e4d1ca238d471e81b501b610b407984a9052e46c2a51c68311e22404a46890b11ea15b42ef845d26b74d6c405503d88020ff404a903c95170cec5455487848605dc06550d1a90e153c2aa8eb0a07f21bc19d88f090cf0cec199886694bf0ccc19d8a5ea07b090c0bb80cb00ce01b41dd4fdf854a18ea7eecfdd0a9e155481f84831fbd3f767ee90d10aa240f2a46c4cf09923162a43ceaf0aa63ccaa3dcc252873170c5634ff1864a3c1a7eec4831fe215447ee542590c20cdc475541b81b6509297bc42725ed4a460689290a3b306a48ec519f835a467a945c0db2515479606d91e4a803036ca5d53f581ba52329e5c6bd27a9488606d9220a76301fca0d538381c24e0a9d6c06327594e9e06b81c6a083108c82052d3885e4b4a96bc1b925ad478614b91e0a74317f4a51538f807a51ea9bbc60b27e94c6e3429400881b039c20652ed885e4ec2944c0d525114b7607c938ea563142c96e526d80764bb289cc5ff24d1416e06a92b09f5f0a4c11d483f81be20fa41cc0dd10710f4621383d0906300cc41849cd883e52ca4d3c1b92959261e0dc949692e300eca4348c98a2250e2443c3230d7121ee074937690ef0a9c9d0482f86824592412c505274d2066073926c8ebb018441745e9819e20621f8c1b925a90656027819484e317a489c42679136269a053c26707e2029c2fc85fd11bd029e1f88267104a029c43b887b11be01fc04180851f6a1d7413889d311923eba43dc0a710ee01fc042860104ce21ec0fe8fae90f7180443d487784ce21dc3ae83e50d82221c467c3df07ba0dcc98d488784ce0fc443b8887119d23962cb86da910f20943ae83e50d82021403f860113a64c8440787ab07e60df44c3833b11ca221a053c26707e221dc05389cd01ca20944b88359114d27a68fe883e939b20944b8875d07ca028c02780a5277a1b0404080850672234c4e69321119a203c3ee84e3260e116c24c88c6939b05cc27c49718eba1b0435e808500fe020c300927104e6274c82d88c9a642203c3d5858507e5029e13383f110ee1d741f288c907be0f7401089cd113625c405349cd8c02024419d888691931d741f288c9134f028c4bdc02107b925c6360895982e613dc33f832e90f721ec0f981ef11a52326412875d07ca1b04042807f0c02274c990880f0f560fcc1bc837d130e232405088e5934e0f7a412c33910492326010804f26ce0f8244dc0c304a600b41ee487787e2099c28a8876911b0a94065487b915607d4446487786760ce44128877110e180442f48778eba1b04040808500fe21ec4699321101e1eac3ee83f309c20de41be88cd10ee231a43dc75d0d820204042807f0c02274c990880f0f561f741f984e106f20df44d7898710ef11ac0918498904b27a430088dc87e3099c040808510ee209428a887b11360fc427089ad0672)))) (q (q (ReplayFast.packedGroup 6 0x203c5b587bd0f560fcc1f78185031a3f642a7848aaa2f0ceca865511867a2dc2a86c33d2a172db42e18aa8aa070ce45cf5501866a2dc2a76c45b090d539619e8b60a7ab01440504881815227bc440950129ca4a0c275832f05ce4f541ee802710fe032ca768280a7ab03041ee802101424f52a79c5b5183d539644080a913de53cca72550181860b0c1ee828100420282a79c2c904fe0a0402880a129db039c32e54e593de2a944f79487a9ca521ca9054e981ce0282a72c337067650e460e54a38c0e4552a43c3332a394e2ea6193ef07e54d6e01583dca3f30ccc52e510786ce0f72880ca2f066e304a81ec4ff0d853e9e23c817909ed3e9635a88350ff21eec240c4810909216642c86d709d64512549c4712a75220698789ef11025014a6e8a9306660cec52d8a5d0b6a298a549ca9329d216d4a93488193de294c4408239015227bc1e18a5f06660cec52d8a512612202c3fd94c303e627fa51bcde3099236d2440c881250613ac19586790d6d28ce1be913091030f0c05489ef0472294c1218a93110213fc4cd81772202297c51983371826307451b8c16946728bc51c8a33146f0df4984845d09964d6a440c3c3015227bc11c8a9314a622046098c1d183628b4610837d2612133c405880f0f7a1eac245818d07e522065498a5f11020cdc3448a2f147228dc1be84cf29d93e8e35585a69f430b849c54d8b9b1632327cecc791f37170c56b4d9386da0f72545c4cd1af529be1db804d077d27be282887582e65402054c0a910ea27bc201828306520b9ca8b49bb93761b5a4f7c0a910a927b622f845d1b3d27062658a7890eb02a443a41db83b60ca2441c09b050121d628188558d86214e33983288153214caa580a890a7441c054ca8b01520fe4223928313dd02a64299129048621d4040807f1382220c4f7868329ba18ec42a80951f423e9c361864301512156441824310a627bca6e863b0d06270442a912910ea020403f86c3080602a47d08fa70c8e0b5c7cd48839382214c89488750c82220c054c0a9002202d4040807f07ca100c7ce8fa11f4a10fc3d891b90736127c7d149c190aa214c12382432ac6364c4e089ed080653924f7c85304720f0ca708a6e93db08e41e186c329c21a0c53749c190aa214c19388750102546411c950c9107215443a808104720f0c94188592a1654444e089ad13de220c4c189ed0226459a6c9c0c12acd215642983c304724c3ca708d9314dd214ea8181790a060f4c123887500fe21541fe86c30cda394472286d710a6219c017948729e603b47ef8e391c82394c1a886c712c9214e429948701da0d6242ad50302f2140c1e9824710ea2154433802f01361b0c03f94a320792156a8181790a060f4c123887510a600bca43809b058e47e2429c8550676214aab8c50d07ee124c236846b07c555be35585b0aadb0704824556ba1ce124c24a8367023e00baab4c52309b92a965528a92aacf05ec01583e2aacb14746cf556380420f8aab0c36709254cfe344930c948b1f5c99f4875948a21d4aa5555f866616fc68a555d86663452aadc3331a3155661998d30aaaf0ccc69755559bb21704599554b848e090caa5809d0a224c8c0cd8121023605ac01783671192554e22480caaaa30ccc69e554f866633daaa6c145097d4c5e2b693170bbd552e01383e29a3b0ccc68e55498666346aaa3c10f2645551634a83410d95550e2df8c64a6b331f4649935918e555062e18aceaa7f05ac0cd522388be1444a9187d90f7a488aa9ec7dd109e1b22a9dc6ab09791ffe3e087feaa731a942d855378d12133c9889522aa4f28ec19b8c1ea80711d40174e0b862a37560db810302f5362e1a08c0c951b181ca014a459b16291443a83c329c22a32552c33b0666298a549ca41066e3092530ca6129f92a3611c8a6f15171424222855e95070cec5504a75aa624c1a538c5bf18bd29bea938a6f14ea0cec5388a6a94eb29d419d8a8f150e16fc5464a7594ea0cec5418a8b26ee16fc54c4a8b8b7e29fa541ca8526ee2a9a53ac33b154a2a0c54a4a6f94de2a2c53a833b154216fc5494a759c16375453a8e0922cf548c22f84cf22cd549ea9b9539187a549c6255539aa7231ac63985bf18e154e6a9c953b0b7e317c9bb8c7eaa77319c9bb8c92aa7331946488c7b26b34d64a915537991654d663c85bf191154ce26790e894cb2994440553182c20caaa72c2d729c954be16d832aaa5b1a4430686c8aa4f311c9bb8c3e950715b42ef833b101e549c5414d938d061b0c1ff9129076d2a7e54f8d92a84b03b416b4d8b90ea291434186c308060fe44ed83e300420d9c12382432252080414282d701d20eea52fca5f2849295e19d8a5694c30cec1998a60953f18346c54a75953e044c6c94a578666295a532c33b06662992538ca6914ea4ddc5384d8d8c1618546c64d6b8a3214746b5552b8fae4fb2a93c7dd2a47117c9f6520d88ea1a027eec45f1fba4c1a8a4d0f123953f768a4848494b301641004a4590ea4c3c1f180272a462964135887f2226549c1fc920d148a3f72a84d5091bd529161e1832b285619e436b8a5f066629127eec3e3005600840948367065650ac16d86790dae06f40958fdcaa530cec52d520d87c60dd4a6e9129048e090c195942b0cf2086c9068654aa4f0f8c1b3826b088e107252cc24710ea0f8c010820114b1) (q (ReplayFast.packedGroup 6 0x322ca9b8c6e92b325640c683df1f420fe49414fa18d0644a432a91e90c7e0f8c34f802d06e60dd47d0821b0b5928c68a993fb14614d8e199958a94c70cd4531495992b2285e50b9317831a0f7a60dc84f1439290eabc8c1a943b185434886c892b321640c683c3222625645218a1d145e441422f9317067236f298bc56d0fb61f744069309067208e49968b8d05ba1a54413510586722f72517c33917e5287689483c30d124d8c517845f14ea0f7c19c8a1d220a1444361866d262e132c25e8bc8a62f15b498b8b832b230b74ac7c829264d28be51794f786722f52517c3c3099e0f7c2b686890d6a20d44048a2ea6c7488ca9b833917c1488e19c8bd6948725641e18a4318fa319c63993590ada117ca9182390fb24cb4608869529ee204a521c3c307be290caa0934514eb117c2b686892a461f643ed8813101a0b6c99d930894871a241e18a3918be31aca91851924461f741fe884f26c619524acca432b222564514c33917fd256622f83c312b2564c2b683391452144436186732b1e29d24acc3c32b260ce45f58bb3099e2562ac9c33917e9564619c8bdeab1b170c59a4a438786290c63f8c69192631d42b6845f099e256461c85110d8619ccac6958f8fb62034517558d98d20f0c53a495986fa25643df8484ab170ce45d1558986660ce45cb5583866a2dd2abcc33516d554ee60c833516d15466a8c8ba586660ce45d2551996ee0cd46134b2b8b862caaa7bc2db06514e2e1998d269a270ccc68953458b862b428d5c5c315b9216688988592af146260168252a2a7112c1ef5113831a02a41ef4859867621627d3c161065936f65ee952317d128c61f180210a12444c6de809e913719b433785a690b306341e183df0152226c2b6833d16ee2164517c5d91437181ca864859867a203c3ee8859142f1424a7b489b831a0f7c054833d16d921665b4952316d5063644d818d0bfe4d1442c8a170c02286250bc33b1137063430085ff268a2164440cb65067a28c242cc18d11021b0442c85ff1e82180436c89bb0c5a226c0654a1384724c2245ec4510ac922060c685ff0c024d14440935b0c0255e2440c881067222040c686010bfe4d145179153142e46ac514818d0c021af47a085ff0d823e9c45e8a130d2a0b742b68d9323121fdc374845b08ba54ec50d5189831a1804a8c4fa586fa15b41768fa5298611fc8c451ab8676220250bc18d0c0217fc9a28a171101454e0c686010bfe4d148a98880945f18041e18a2f27160cec51091ab14510c7e170932d0d460c7c89b8312aaf707cc561538b8bfe180450bc33b142d28be3009152910306342ff9345078622046a98a2f06fa0994984826104ba4e2a132c37d04c946aeab9880b0ff65462517c5ff067a28ba508c335182522f6356942b265a13cc4bd81e71f4200ba440c18d0c0217fc9a283c316ee22045088695117a0cdc5b091ab16ea55de34f8886aa1716ac2bd91d2a3570634300950a917b18045b6856d16ee46ac5b785d9101a21342da8b75117a453c5b58b672a2f147436453458d82233a6a9c33d147122f63609576910317fc30086bd16be0b8444086ad117a36e41ee83730d0122f635685ff1b26354c2d348818c022db45b785b7155121660bb934509ed063642c818c90eb0b7434c86e8831b545c45e818d0a06220443a957aaa2f0cec44088bd2a2d47a68f4865ca3e347c432e4a2389e61a0245eca23117a0634440850310ea560aac3cba32b0b0ce461255838a06560c19c9283144d560e9418a40ab030ce46455347866631f28a4c3331471288e45e818d110245249a3850310ea288a9a3c18d0a0653dc8a488bd031a140c44088750a060f0c361867326764d1a98bd317265954ce19c8b9aa4d30cd46105149917a06348a4850310ea140c4308a2d0d8619c427b8177227a49a298bc239262d452645e818d110256048a4850329ed452619a8b7714222d7ca998b6b104a0d04419914916cd560619a82e1262a2842abfc6af028a130245ec881031a0cec281833d13de1b0c45e867109ee05dc89e9138aafb324c30a8c84aa672d7ca998b6aaa1b111c32a51aba3562dda50ac33914294fbe50883351459287e1f993ef0b0d063642c818c92b315b43d4880d07de528c2ec418d831a25644408a1f2a1a55ee50c8a30aa432efc19c8c44943f06344ac88812a1a548450f8a2295270ce45134a1f910206344ac950d2a42364c50f952106722a4aaa5c6072a892a4eaa58a26943f0ce44ac8a17143e28a434485b5144255ec41a86b509962a4c50d557b8ff25462a90d5211482552eaa5928292b314144ac557986765442a0ac3732829543619d950caaef11442af55758996133c6d355738ae618542ec550d831a5434aa5c4eb06595436a86888125065302a8ec0ed059d5436440950ca9cb114432a49ef866e53920c6c881031a54744f7954aaacf0ce45df49ef93de286619c8a18aac70ccc19c8b92aa9728c428288ceaa3b0cec440818d2a2f0cf45b2418d910208e41e1818d13de4d6c4f795171fb24c2440583390ff6285ca8cd4ab2985545e5178a1114720df498482659016203c3fd87ab298609941f9535b947a288e19c8a22a68f3f649848339101628a450e8837268d3f6619c8a1e831b22049ad897b047205f40949517067654441e1833d29822db45b1928326120df427f84eb1016) (ReplayFast.packedGroup 6 0x599e467953aaccb455c28895a32cca471428895a3066a0ccc5b95665acce0cccb324fa78a3215b43058fa70d91599eb3385c11559599e19c96658b82581ab2ec3332c094716b2e8c22984f0cd48e24ba5974a309a3f5c7eb0ab1368e28c851d1b45574e28c95d2a9f753ecb31c56d0bb5585eb3195f0919f14140b994492c2e233c350847109f6572e6c983dd098600841b38199029a0ee49ba819a919f05ccae588ceacc7048404c819cac2f51242828683250614140b993150cfe19e433e92ff264a0f4c202961702420672b30c1732b964c92b2fc3331a59597619c8ba0acb70e3cadb55bbab7612b2a0ad41507c559669839657a8161762b2ac06d0195594e016847aab1359049d4553387920fba8abd1572a663072509c3c906fa476c7ee87bf02c22034509832eaa775624a9d5651aa0649a28abc33522ad593e1998a10ac9b2e4419c8c12ac971f543fb564986de0eb29b9d3730fb5591e1539418ab97572c2a450f5a1ea1ad2b22c68d262545e61bc9178a9471fb442494a2ac87462c3c94bc79a060cd45e356418fb21ef48ed54a38d261474a51563f86465152b1ec51d2a5958ee305954498371f7460d563983ae16b2467c1730a0a233c27c56378c161a54364560187ba13ea600c4cf08be30048a2868f02c21ad441a87d7275258a4b0056358a2a155aaf2c161033149de16f9277022d45168a295e4ac571aacb155633828a578ab18c31d26a958be1d48fa2ac5b19e436a562b875216b2b14c5152c4f1a9c36b55fd89ba57f42714c03a1d2300ab12c7a90f7d588e347917123b51b860b187310dc144d689a86b4ac434cdc1f75485828a5212b0fc45f21f5587699691370d52573a9e8c45f27a1585629d8824984b4d8c6125563aac65852ad5d5ab1891586e1738328ac330b7434782faac2f1a04a2195f0ac2b2d94b09c33518295846af88328ac1f0ce4af9560d8126032a054c0a924993346344868f0d163342ae8c5192ba1579e34e86d72bce1512522d1df0a2e2912508ca1116c557f60b095fc980b1a3c3468c04ac172d9c19a8c16ac135824634851718b5582628e8519189957161e495c4ac0f2b1c19a8aa8ac0b2dcc19a8c22ac0330ccb008c2cac070ca41ac829d01ca0b4ab00d1df21f630aaaffd5f1065557f628a95eaabef143c24a86772bee1b5aafac6a92bea1b5aafdc19f06b203949de55f9abe200bc0b7832aabef57b40cc55f5abda50aaaf9cbdd23be2f42af8c2e705d200baaf7c19f01c6055a817d02f06a2418264ac6b50d1e1a3464a55ed82d61512af5d1450dad57a614e8252abcf06e4ae555e5a2860cb415286d4abc70b8435495ad063557860dc8544abbf0ca41388680abbb04648c681c6abb70f249bb55d986722fa29b2c5730c2a4d927d3c6610bb6137c11c8fa6ab6f143cadb55d7a65a1ab489b95ceabab048c0cf55d38a3a340aae8c3c92ae5573e18e82b4ab9b148ca2c55cb8192450aae4c2a70b59571e11c832cab8b11942919333a6661372ae1c5230d91570619c8333173156fe0b084e2aad31194ab455bd8a3a155aaddc7c70fb15386a7089baab731a243478cd6aa070ccca8155b78246126aad1c5ff25054c5e05493172b45559619c8bc6aac31464ab25317815211ac28093172ac20f7298bc0a90a024c5aadac34123953096ac18c24ab671ab42bd8680ab6307d40f98ac0ab5f148c28c8daeab5b44dc19455a3a3120f7aa60c33917394c5e2ff92c0a31317fc9614f3b8a46369a625c67d06512ef6a608a4095270cec5494a3183e22b72507c5c3141d286e2e18aaa90b307c4568418d80b2015424c40a990b2063462280a92acd063605493170bfe286c0c6912923124a0c1fc8a3123d20f8c0168375177928c62ff928307f2195431f83e300563cea054c0a9262d286ead18859262e286c98795ab031a17fc9879189225228c41f1802d00560dd479d95ad07f24d346254f3b81920a94194832d0ce63ceaad6c5ff0c7e2ef6129932d0cba474c62586790b5928c60c685ff261e21648948bbd07f20f8c36183750ce619b419491371461312e1298328977b17fc32a4a318b622ef250dd3170bfe462442c818d078630f46248c4b188215b40548a31187e146450d95acab570ce45e14bbd86722eec2da8bbcab4b1954a54865aab472164ad195a5066656ac67f55ad8bb24614a2c55ab90b256a62e18af2ab4f0b8419855a590b2553cad14811899a2042ad1c8591892310442c95a18b862b2aab9d573230a2872934d26916e1567e16e93e0a31306348c4559d88be285622e8da493df28544f753ef83ea07cc55649ef93de4fba8c4d3170152462250ac333067628527ecc33b1fb1462636c89bb0c5a46241f14859831a216498b80a907c600b4ace862d04a626eaacec6d910b102a62ff80a8ab370df47ee559983260a0aacbc3331721216642c818d0bfe0f7aac5c7e70f3155e61998b9697db0ce45f6535b983e444e19a8b6e9bd715b45d68b8306fa0b743748fa50f72122250bc67912b3086c2d84859831a256450b868310b2444c9ad910307bd285e50b8959031a444c6f54fa1990216f456b4deb8786562cac98fa12b2e55e46f55597ab2a1a24a918519099e1f743eb884f0fda528e36494a30aad3e867d09592ab2b0ce45f2559397b20ce4631558b991a0ce45fd5579aa6e454e19c8bf89f43))) (q (ReplayFast.packedGroup 6 0xf0c1798265186d0bcead68c8f2b8e20da096c25d148a0c7c00c93152b020c7c5c3856d025a4cb489b833928560584996823918ce4f443ed880d0bb655f435695ce825b0c7c5c383390ada0c7c0be8c1118ce1a5422f8519065605849e8812d118a1f643ed87dd10262034427832905e60bd49b296370d9208e489b8c85191e181c9ac83c9186e56b43378e791dba12e4ab74bad8bfe54325c3c33919252de61d483b684bb0c7c12e8bc691ff14140b9867f09f6450c06380c307a60f7401080a30335231628c93d1239a459241bc60b2c6e46142ed4019803255ec41b8019228a05840b988ff118a133c5bc8bd7170a1a3c9898b872c522f2a462d61d11892de62678b790d4e1b5c28a8b870d1e0ce46044b87899e2e049114b7996f232ecb228cb096f31a3c911931316d70ce462848ff8032232e5dd83391881231600c915900320cd419c8c1c906f006412cc31f01272fcc19c8c7c803300643539615012609644628837228a1b5c0b0816b0a2a58cc4658be516d62f545c1856d08be1a3c16e9146919716fc5d6913f067223fa41bc09314851bae8eb843c81270064b0a86a7118a096426780930dd6451436b963302c205ac28a88cb27521f6441b85b50d6a1a3c2df8b869197232c89f8b6f8b7e2f6a375cb6f0666133cb1986ea96df16d45b785bf22ee2dca375cb9f172e2de42b6845f05bd024e12c8093066a1baa049c8c504b20064b0a86a70dae58cc9688515067245140b58161099e30bc22f93a92b121f641be88370f7a3004243810f06b2527415080930d6a032c34788e6985f23ec89f95428dd70ce42df960522ee53ca12cc31f04b22dd49b188e1228a05ac89f8bfd0b822b0212cc25904bb0cd46314259918a0064617845f063e1a9c8a286d725a205840b5851509be1f643ed87fb101a1bac3038339191624542b696592cc644fc1e183c904ba09646478c370b0e192c2d9851106f210cc64284150c6a5832631c31f2b0930be18f9615180f0ce46334bc7a6c62dd25c3cb8b22ee2e1a5c0d31127512da62e08b0084cb0df413285df04ba30ba462ca452ac645140b58b69118a44fc2df8bc096d30ce42df88f1227e311a443c5c315c52046144949486f716d42e18b388033006444388112c3a00641bd8b69099611745c08bc706722e0a5e3c2df0ada56525c0c019268a2da618f88f997d20ce4639437b80322ee407bc339187d0066408961d228a05cc5b48bc7099e006407b837b06722f321bdc56d2aca117c16f833916fd0b7e347959081ef133c8a2817302c21a34989959308ba1a342b6959106722e0200cc4cf2c3a45140b98161180a006462a8c4d0ada117c99387d7101220a426f82db0a2a0ca436c82390c0e176a00cc4cf2626318c603856d08ba133c47c88fd21d220d43dd88091052272c24282db05be03dc1be837b06fe0ca400c82390f42176c2ef842b07992f1e5b488112c3a45140b98161063e05f40968bc718070ce45e84bc788ba244e489856d22a5244e19c95f3178e2e32096cc5918ce245c4898c8b1822523422e851723be15b434d9589174a1f641bd837f025a1ef4409927713952da6408961d228a05cc0b08a4518062da2a1cc31d119d300eaf395670ada0ce45db8b7d08ca477c5e3d66b0fb12da661e8c3b08ca145c34684cd23be2e943ec812b106e578c6014a45863e56aa408ca43148a0cccab18a45287253d4afa9501180a53d4267833516d22d7c5b390e910222f1c41a83c9021e1f5cb2791df0a225792a7ac333099e49a40b9942b180a15b419a8b5f16ce43a422e88330dd20b6c98a5439948a0c7c9b19582948b50e4ab19587099e53d4afa8a452a0615b419c8b9516f21a3422e82dd105245e641a8c94948b133c6108c05182e306440883c30792304c28895ad0bfe19cca988517148a45e4ac4543982e650acab19587099e53d4b0b943906722e545cf8b7917221a3422e856d2b3d53d6a7a83390b7e2e82ac3c31f2b0d585ead686732629579e19c8bb4a8ef0df4a3b55bb87922042ad6c5ff22052f1e26786b5106a1eec4e5848708be2f1aad1c7ff29852e96add84de863f2e9418f957b97c253de19c8c6a863f2e9418f92f597ca0ce463752b9817a1f942944c2f84c2287a18fc31f25ea59b25d6c33918e121660fa8858919f0b84ad682b4863f233c5d2966d2bce55ecb0b94f7063e221e5e48339189d0c7e18f856d08ca148c5d68887185d2eb62328339175a2e0c1e4966b257130be5b58c2f187e0f241be84dd04ca1f6498487fb04ba4e92abdc8cf2cda579c18f8ba50a22568cb0b856d29ee59c419c8bc9170655ec5f3567198e2170456854f7a9ee3172b0bcbeb067231d2abdc69308ca148cabd55c18a8a537204cc0992939290eae08a4287a714140b983d32c2d59b65d295c12cd959be1998cf4acdb2e9452148878a1e221ab35c2dd0d36204aabdc2dd2af5488e9118c5eaccf2fd419c8c7eaaf74f34b1b4887910e19dc4cc4a31aaf60ce4518557baaf62dda5d2c9db174959966268c3d185a59362648a32a9f31444ad14c27a9f2598a32fc65f0bb52e968ab94492cca599c8a78ba52c9a309c28c8333066a49a41e4957324c62dbab26d64f174b2e9428c964d2cd62e7c1e4957324c62e72b35c33924d2582c2b683c90d26119487187d90fb6204c40682db2676177ab34c1612a5d) (q (ReplayFast.packedGroup 6 0x2a4170867306fe0ce45dc8b8317aa1a3c22f8deb2b5a16fc5f3437f863e0ce428280a90cfe05cc27d83c3003219e499294430a2a04b42b6826705c219f45c18beb0d1e4fdcab983d30c0e2f8c6c985a6863f04b49a28267815219fc13382f58a1e2662133c2f5025a099c267952084cf02a4170812d05ea0064adc817d063e099c19c8bd917f6237446c8bbf1712117c28c82df0d6a15bc2b8883510661eec3eb90f123b6121c9e8916d06fe04441f0426781520bd418f867f02e6141427d833911b60cb40cd83d304cd0f860d686e0863f0bd47ce812c85eb0bd48ae831f15920f8426783390b862ac21f0c019063e0f84564856d01520b8433982db067216c450d856d0d12170c16f85bf1562117c5db8bdb17ca56b45d5431f85ea4574564831f00320f8456480a905b615b48d586890b862b3c565845f10524db21f0c1730a0a02a433f84fb05ea2094b0a867928860f4cae5431f899e568217acac901520b8433c82db0cfe097459f831f104e0ce455a83e10ada0bd434485bf0b86223c5c58b7f231211945bd881307921f64871488f85be119455942f597a6119417a4827863e02a4564856d05c20ce448985c315562acc5e38ab08b6316c45e2431f815219fc12e8679167e0c7c1708ac90ada0b6caa085c3104e16fc28781230332058444948278a1e30144478c5a863f02a433f825d15920b8433982db063e28a4602856d174a16fc50985112b5a209a509cc050ada306c22f958e904f30145098c4718ae058422f8199104e043ca6f4ba58ada30f462685bf08ba319441395ad0f8259921f0c4cd07c22f4a564cac922ba04b25c0c649237d2b26096850f0ada02a417082db0cfe0c7c12e8ac9171a2f445ee869b08ca204c3ec8c012be52b2618f80a905b60b842b6812d0cfe097419c8ac8967f4514af686d69593143c6088c590d36319c447c46510261f6460091de84bb05cc8a296608153223c12e80a9063e576255ec6ab0d022ade2bc94b491f317fc1c7924c911f097405485c306722ada26fc52309bd13862e18b3e84bb0974054934484bb02a418f8c72815309740548abd099a133c2708339179a45745df44e184ba2af426780a917be223c2e1833907c2457455843e18a321b1426684d91226150cadb81232cb60de4932838d17520f840b083c909c20bb47f6488f84ba2af426680a911f20ce48ae850f2b6e048cb2d95fb111d2af6054825d15920ce42e18abc959302a45ef825d0ada170c5c08ac906724574558845f05be2aac3579438970315b42e18ac906722acc23282df28122aaa564c5c314eb0ccc19c8aac911f0ccc5ca40a984ba02a426684cf111e31548ae8c44911f2f7c447851904ba1b1405484cf063e29d48ae95a094eb133426c8a292b6e150c28781232cb60e341c9819f18560f849ba83c9208a436a447c25d01522f7c26c88f922ba133462d81232bed211622f84df906a1f5ca9884de815309740548f9c86231a3444740a981522f7c12e88450a1e048c8ae819902c20c442df85c311271a244498a139586315a188c50f024606640b0819f22ba1364509932d063a587446791372c12316c343831108ca04ac5d24a13980a170cb018893a3122b24add8acc911f2e04195484597be097447c86890a32170c422888f15892116a1588451595223e28c85bf0d12170c5658893111e29d450983cb0d6a20d4419883b0fae43c43f993d122da15642ab81a3068a30a606f920e983730ecadd8c28982b1eeca514b8182c24c4a054c25d015213342678b8116ce45745b24b8184ba02a45c0915d099a582a5c0c25d0152133cb0940a9a4d2306c8ae8bdf04ba23e4344851901520cd45b288e9865621160b08b808c331a2442240a98a3216fc3448c1511d223b46118a7514260f2c609851101521fb442485570ab245b436481a701be186490740a9982a117c3dd87d70152121260dcbdf04ba582c1958c0782c22b0a601cac3180305848b04be58d6a20d43dd837d1f4a122a5efc25d262a550455ac5c306722ad25e3c45d05bd2e3e8e5933f109528a6266948d1875244e26684cf1769177e9f3883284bb04b48ae8b8f09b20c7c12e85df2c3a4cb4a15913702c2573c3568a290a32244c5e387dd2c1d2f1e427833917f228745fb49138a32322c62c8c851836477a2efc25d171e04b418f832b02c2177c0b08c0309b2119448945df8a1e322c62c856d23be1f6c194880d024608e42ef819f0792580c8c48c36945328a46494b8f863e4c545c3cc0717b92ddeaa48c6695871334b2244e1a74a0f243fb87d509c129161bc95b691f304b400c82f28b632f7c22f82f481530de405442f596ee0b7c5c742f38b862b7419c8ac2815317fc22380a9082614541e184dc825b096418f88f9063e291400c825d025a2ffc5ba8bf90ada0bcc33f86730cf219f41708b8d05ea2f7422f82650fb2202c4258dbd1f4e0f245fe95ad17610bd618f8bf90ada2ffc0b98505264a13ec28a83c32ae62fdc8a1832d054a08e489b88370b622ff4ad68d9285e70c7c5fc8bff262a2f7422f832b02c24f443ec87db101a4d945fb82652bae2e32132c2dd0d2a204a096ca45003204b4170867305b619fc18f8b8706720c7c6458c110ada1a541328c6708be146440987d91016212c26e8fa70792323cad68c3684cb0c7c645856d02e6141499284fb0a2a) (ReplayFast.packedGroup 6 0x4e942ab49c78d0e01b403580690d92181c2d594f10d6127164528cdb0a3a14644c74995a2e622e24a5c8d1114a01b40358069129622b434e86a30d3e277c46a89950a3a26f44f288b90416519c80149958cda19dc4d089970a32263c28084f50d863d044ca85b3133926f6036806b0a3a12a425089e5117226e610590909297252c034806702b616be09185ae9297234445a894b133e26e4036806b003600944ea820103e641442519054937326e445a88d1114a0314036806b00ce0c741df89370416278435285ab0a9223843288de6937319dc4c8c0bf00da019c3bc8459077d252e035806900ce006c01289d5040207cc7a38ff491c327dc28e899e91ab249c28e893891a31a844a588d1122a1a8435386790cee031401392990602151c19c88e10676264444448d192961a9c35586790cee0314013890111a24a6418085470672235419d899110f923464a586ab12021a9c06292990602151c2da86790cee009c19c833b11a221e44c8c17314360cbc12583dc920324142da890092971a9c06283010a8e19e403480670046006c0ab9315025124b62de889c8fdf133c3f744c78d4e01b403484710a76131a452c8a5137227142eb89b9138a1adca4a894b125a26e44e2914f132222b4036806b00d21a7434f89c7137a0d0484584a91ffd52564dc89db1389519e24f9000a8ab0b8499e54398c020b2432b5431a2d64ffe9b48834a7eb1ab4934867d06354f9e4aa93e18496312a4aac5fd12a94f7e37b8072a74b0de49c7c433077526e62e189b8a70712744bc8989099227129bfc5a31b794db601d93f4a6cb0a3c9c14fbd8bf23ef220dc09d0835286e2828a1a91f3143447c535981a64e3a936c0d124d905c62828170a68b14049bf51f5853647d2371c0610dc5105e0309466882b105c3608414a5bf06948b05221a44244744158015000a4b7a99fc04b22d1334e5db801899370ea41df4a4d858e0b0406546358d4a18d436a48dd949a237464d4a4da67e0c8c66a8aed149a11442e28cd2a67f2934228945519aa334c2e28aec949b159c2858a4c981b090c1964a4d981a0cec5265327838215628f8d1f10ca9459628c9164a627030c31d53118cee19e4086530181c6028a97ac72d0de94a262d08680a4ef117c24452698d5a16b208fc50f023e00ba6b5d5af1ad63722906c3331891426e2f58654a0c35904a91505d82464dba7dec6230be13ede355920c9f633ec484d8fbd04be41827d8cfb104ae098c7db4fb19f62096c82e4bd99bd649a20b8c17117b149a623893fea49b0a7415085f0a32f03248cb520b807e4a2284ac02926013dc684a8f710456429a8e2c7d5266946fe1b3802ea3572c441058d7c9e930a6c36385590aae069c06f81c50e761cdc39e91b31e9201848c2c13322df00343fa4f49a02648847a4516181e604ca8acc2c90509451e2ea823ca1eb0dcc1ed50db8182152a856d443060141e60c7815ea0cf0c6c192416982d2066250ac5051429416623a810c9af342b486086c72185285623c81712c01097612e8a151af141160b684f6823f047c0b7819897df05ac5f74fed8d5a37ac3404fa7806a01ca7d2c1a523612fee5fd8f552862413a7cec3131bd70b8c6f54f6b80a6482a7b2c1bb02b934f609e815697f734f45fd4deb85ca00ba6f3cde720f208dc7b14de7845a08bc7b54dbd854e08726d2c68921e91bc634486f09ad714746d24c019ad630026bbcc9b0c2a326269ec231044a3d7266dc9c7136a145c4d04c63931613244d04c5b95b630f61998b00987305040ab4c2f8d5e45ba615c3331871306e04e93de980b19fc1894c019ada148c6bb4bfba0e250c47b2479580ca1e525f7c14103792fae285928297cf17f494145b18d1216c25e9cbd320e208bc7b2441b8a22106a5f2c8990b7a254a5f1c20b22652f7e59e820b1bcd2f76048819a97b311e427b4bd586662bfa5e9c22d046e3d725e7c5330ac92f361a088c49797471c39b4bc782d60cb25dfc5fd176f142c3614ba981220b1c1404ba58036009c033806d072a0ee25c5c47707b92e2600d802700ce01b41ca83bc97070a741694abf8b7e2afa5bfc5bf179d2dae2e18b16957f170c55f4b3f87f61b0a175c2eb09112b2635585a8956b0e941df4ab18d121a3c66d4a298b6a16fc6414a1b82e613ea509c2632431266633b849291ff416483385d520c523a62b685d891bb0ccc60648dbacba471246cc5c315fd232e22f845d1a05224e285935c911f043c12c482786b2193c36a46e190965512331c52f1049197e28585668baf1a8c35b45d38032142c9f145b18d261a5465b457186722afa2b7c6930a46119433186c8889b05ac19543e18c5a1b521e9c3351a790dfe22e93e0863f32142d98c8e84bb117c2328d74825b113406540a9a81643ea00cc0a92af602a400c8bef067231e200cc25d22ba0f4c16d812d01520064b33831f06fe488c465851908be15ba18fc8ff07a509761e9867f05ea02a41e9867f04ba04b433c8b3f2cce558418f922305b6232c1f0845d0adf1a2435a9537106a20cc404882921e2175c2e9865e87a70f4c8ae9315025a02a42b784cd07c115be911831107c32dac5e543d3a62a006409680a92cce0dfc91185190d1223a4465437f899e232a18fd57504cf13346b74259810e067a096c2590153099c97a80a90cfe0bd418f812d04ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4540ea83371111075602e86790cee031423381d529064c542a3446780ba19dc353899f03ab0bd49c1405d804e017408a81d5115a0d8e1998914862319e498a41c3884a070c90741d5804e017408a88a500da01ac28a81d529061a74351869f0d4223544cb89a1068243142c8908c83ab075402e88a5093a238435480270d4a278433b8325126e229428b89b30a2a01b4188932528c240ea188c06b00d212a4a328ffc83ab229428e869d0d461a7c49c851d13ca01ac03489bd13290456452895f115a1a7435089630a3a250a02ec027022a017428a867703aa1454452806d00d2251428b84bf12850456199805d0a2a22940138677022a246435388f50a2e23ec0ead32510cd045628a88a500da01a428e84bf11e9017645280270d0e19d4062805d0d6a20d4419883b0fae43c43f98115093a075417886ad0d521524188885712a6258c50e952d0c321bc44ab895b0c0e0a6c30d85f90bde0f0c871894507ae24ec2ab85590876069c972431186661a1c35a883b0fe64c9c33c867710c24c941958c0711f50bf607984670959075645286870d6a20ec3f982fd264e045441a87bb004e19dc188886103aa0bd447841d58d660752188c33305fb045445280270d0e19dc17e893f05ea219a17ec6b30d6a20d43dd81d580d2019c4e5810f2a2904560138679018a01b403494410d4e12fc2a3931510cd04461e185ee804f1ac428d88d1018a0c442a482fd0b26229408886b3069e1a1c013885b11421ad441990f1138e1ad441d87f310661f0c41a87d70f7601744d0898b136a22e44e5845d0fde438c8ef8557022a0b7c25684ab01be06941b0842702c20d8c0ea82072339228649c89231142249a437c92d219d009e06285490cee02fc036806b00d2019c02e80270046006c3bc909720323dcc86b82f507b602840bd90dd1fa240a40428361084e00cc06781ab00e61bcc3c8871f0fea0e7410691a28d63164c4688111114a133433b897905ea51ca28dc593114a044446886b1099a146a358c3110b2621bc358936f1117048c44546b191a20c4417e81110d66216c35886f100d601b430385aa925b01ac034909705ee4062495c5eb07b921be46880c50622152417e8593114a04444a5885b0cee24ac992886e925719dc28f88a18d661ac42c4834f0d0e1ad422e8835106620ec3dd90f10f861fcc4e5913122da516425585570ab2044c1ae81a7085e037c0e287250739216e035806929e10c46468866d0cf20314188854510b60cac27486c290b70d6442d85fd0bf2524a42dc679018e0094194825304da0d621b1c06b00ce3d8c811807302fe479a188c6a505fa044446886870cda19e445280c5004657ac4dd81610db20d8c0bd885b1142143c4bc8977062225d2450c0c70d86178c31c887da8de006242dc06d00ce133c35a883510761eec3eb87f32752155c4c7843322620de41dd4363abd60bf42c988a502222344343867710b64c94280850309d625e435a883510761eec3f9855710de51cc00d80bf0142272c898811310d60fb41f38fcc85fb164c452811111a20bf449883630d4a145c28a88a113521a9433b9325067621f2450c6870d52133435a88350952145c28a88a10cee031401195eb125605ec17a89769257216c280892c90b719b433b885a91431eec26689cb0226228433b892b264a2192450c67700da01ac4dc847d29224c9445043638d4a0d8a498c8d112fe271428a89310b2525fe45288d10a3a271428a8593129719dc4bf488b8676222a17ec5150b262294468867705fa27144a5851d12ff0cec992888a929723442c982fd138a1454498c6770a3f4c94a39451b92f24dbc252c12328e50bf608888d10d4a0bf41b1c9970b7a227a17ec6a90d4a1b1428a8593114a044434384cd0a3e145c28d84a5126226a416e947905fa20cc3b982ff06c611744a5897e86c70d3c14b87c3095e1ba41b1839d0f2e1dfc1a445958ba218e2252c8a50a2e044426685150b261a1c25286b510661dcc3e184af19b60b7417f859505bd336e354892b0d5219dc992833b10c9129645285170d521a9428a806d00d601a422e84a52002336c4a5901099b701b4034806b20021aa4495820b1141252e33686770a02216e27a86c31e8253822c9c59302221a9448045df88ba12aa2c9c111114a234447a84cd018a152448c851d0b2601ac036909300d2404c30c90b705ee0c744734593914a234447a89190a3a03142a48111099a01ac84b86870b22241435688e7025e129c0349018825f186417b85df28f1044646888a50222245447a88ad0d3a147448c411191a222944a589db133e4e0c66d885b02221b4409786a513c21aa449b82dd13121174343806b00d2019c84c85930dd21ee44e5810f02ad216e468894b13b6336c35489370d4a27844cf938300da01aca3290908aeb035c0e28399a38601ca088c94b13b623444cf811119b61aa449b86a513c2262434384a9025e162c16e845d10521dd417f412f8d4a27843549465126d04464a589db19b61aa449b86a513c223444cf898908ba4e0c34388a500d604443e284ad218e425a088c2dd08ba216c1a7806d00d601a4033805d0f76272c0898115022222d410590931ec6401481b8399025e20a406b81c50aea4a6a66dc8d11296276c4cf898908ba22949c189f711c201b403389c71092213c3dd87f3090a) (q (ReplayFast.packedGroup 6 0x1a0c34286bd075226f470194b728ce14dc88c455f8d7e1a0c34283a9137a52dc2af52e58ce219b425e84c3037619bca4194b5295e4b94a5bc6830d0a26f42288e02a96b11542298de0a95f01a40655483837601a435f86bd077e159c6f0807d2231363e337866d0d061a1435e8671296e363c6c3897d0b7a17146c19483295e36126c7c66f0cda1a0c34286bd0ce216dc2e185c11b1e2624a5a8d96a96f19bc33686830d0a1af4338889d16262c642df85b5162e2c54a5ac3a9295f130c2d384bd037618ac065949588aa197407483bea9071a141d48d82a8e71a146b785c3161d519e35f84530acd16be02185aea8cb1a1453c8c4f022635b2792c4a309423c925b1c0e116c55186356831aa89f15dc2f854319322536432b53dd864e0fc4aef53cd8aee18bc2f853a581fa261a9bdc09105090dc63428370a6030dcc27683e2a5ff079c12952f5848e0cba973c62f0b4d4b96ae485a6a5831a9c2a086d6a55f06e4195529f8d4a18bc2d4529b88e243d2943c55303914a0602f80d9051202f2914c025003e58428ffc1d725f53dbe7a382311edd47de2df8a90a3cf11a48cec6af028a130a8c0c51928b145ce07981a52bb945b627f850b02f5459e0239300a2c301449ba50dd899e588a86bc46527b1288e511832ea19f17f4125832d065219f408489870be93ef62bb8fbca18f0ff40279374a18b03f408084f68933143c24c50938c464b9a836c6bf0331417e14b8212980b19dc6025055839a17ac12948e5885e2392829c03906be0faca279051819e01c2824c1a701be1c4a81dd03b046608a4838503ba0be08b482750378a1a126a747d0371d1e061c71b5037830605fc71c4e03969a380c5a38b590b662d3a818cb4715b607d45604b8583de07c463e4b4da0622d345a285b916812d7e5af8c0903de2e125afc1f303e22d7a5a6c5b50b7e2d32818c5bd0b8617146f94e039c0637f42dd8df49c0716dc2e08e029e8f00dc7a35029846e01e2811c03700e540660e4873d0ec9404e110821d061245d2808c0330115401607c8132a003141c9604fff81f205927fac4f128413f460d285749ee713640bd4f6fa3fe0ae27a4c28d23313d1e11880709e83164436d4de78946134266dc361084e0e72631c03300e50e661cc81ca975f4f74283815f0ac2055c24a831d0376041e083814a971f1d9c41c4b63851e46049b24aaf9f0a3dd47be91f71efd2a260d29229026129261da8566943b1e3c3834a05809608024f2c0df250d277ea6b814a938f2924502820b151127160ef82a3043526f66ef8d83099e37d24dcc36d075926d6982839d1367004400b82049353562c30f49a1886210942ab499780c2018c17f499587ae4bfa4c8c2a70441263e06c944500e11bb689886ed28f1262e31485a692ff0164922820292eb2ec44ba8aae92af255c5574977883e10fa4abc957176225d62e18bae92af2d8c35d83232b2d252e2668b8e928b4f34366493b8a0a4a0a3f0c52902ca1cb43f049398aee16a2498c475098524b62d183bc92470ff49bd491d8992205cb1291309233132ca18490189b6408247dc28b29a123c6176848891d70cac33991030bf6180c8a148e7849e090c00c4319a53e0c647d748e180be469a46ac03501ea05fc06b816525ea01ca468c3e7295d22e60d984a122c122b6216929491431084251929491170db489493990aee0eb2444c2a3019521be21383610735219607a81a302c9215e1f592ae8e2f15440d493a68d63040c4c346a3806a1c5a30dc1b3250116be1ae859389060e0a28fc6250cad146e31285f0894f1404a5b44a581b201c2233c91d11cd07ee37c807283ab15dc4aa4163867620c202ed40700ba2464445805d1342043c45280230036318c4c5812913961f0441d89a1018a1524a3c89f7115a2714992812f82e6264a02ec10f018a1524452806b00d2008c00d802500ba04a40be812f0a3a3dbc4569383212e406482480d702c624b414b8823240242a483681fb04aa09d44188fd082c7147430c89bf131104be011801b00ba04a40be88a5021e03142a4802711ea25d4097816303aa1adc47041d5899e1a2435a88350a3e1eeca764163914a03142a4806900ce22b4a778333128621bc493831d02b904be45280c50a9201b40348067138a263c456845f29de267c86b848706661a248b387b90f76109c87887ed0d9a3d24a2c405d80ba129447a405d80ba2714062854903aa04bc45685ae825f075419d8693114a1334035909700d2406403690d7094e04bc0628023024605ec81481ab01f2468c390872d02c5075634988ad114a01ac48a88fb099a119484b812f11ce0754091886083ab0314011817d02f650aa02ec8a5018a1524036806b00d211ac0ea88ad00ba1a4c2338915099a435c84b9019094e04bc47382f510c2216cab688ea88cf22b42358027114a119c19d82f51111119e349806d00d601a426690d7212e4064253812f067601ac235806905ea414c432405d88d601720eac46b018a1524452851d00bb147c47a402783aa1a8434e88ad138a19dc4ef932500d2019c0ab8027114a075434e86a1115a271402e85510d6604543368677018e02fc011801b004a04a42808991040251bc1679031066e21720eac02710ce229402e81d5099e009c33b851b08ce457449f451b85ea25e2233c1d50d560ccc48041d5804e) (ReplayFast.packedGroup 6 0x2d3c76b49c7829a04f40a8810326463a4c7518ed11e0a3c1c731817f0aaa271a73cca8b0cda1a0c342867109862c8c7938e791d122d3e1148b151672133c5a74f27804612a42518f331db644640dc81cf04523c4c8f08e98964736ec2e18b229aa3535c01180290cde19b4338865107660ed422884470b4e032c10e813b098635447418f171d7e3c6c76a8edf094608a45914d518cda19c4261866f0b4e535c34186851e4e39dc7638ec11dbe128c4de855f06fa3542793c66f0cda169c2c28a8b1dbf3b7c2c785911e4d3b7e76f858d1dad2a2e3418685168226f41148eda8ac70b2400e94d701e200ac01486850586190470c959305e204f470985631c5619447188e17034a04c439391871006114422383951c4a1614545821d1c36163c1149428951719bc33686850b12169c2e383a91c5a55d454595028ac7385c164959305e20b2c07886410ac603ec07e8e131c2a06ac09887290f6e5522ac9c683064a3882aa4c11b2a92037c22185551c595526015801d0d0a0f941ca80a11c4a0fb4707456388660b2416586010c82567c2b14ee9827604322b1ce111c2e037c21986bf0ac638bc41f85530f621ecc8d9873d0352071c0bf8ee91d26040c0ac4ee9a9ae1a0c19282f1027a1d7473b94f50226552474489e9899631ca0fbd4d703ee00dcac941f781b6535c12a89e900e61bd437e87010e861edcad08eb11d9249b411a8e5104d63ba40e881f6ab43108c015801d0d0a20fc21f83e501420e5471c83ed1d4d27a606d8e5b1cb239c411a89e8ab3f008c3398671223206ec0dc810cab2f475c21f559587d2061c7555593806a396a9e5d3c5277e0a0a826c3fd1b2540b6016802127953f8606d902323f63afa49cc62312713d6e8d884171eab00541cd4f539ea608bc1148f549ea7413c11a8f5c9e9f53644e28fbc9e9b40b41178f4c9e8b08d41148f4e9e873d147f0822d1e853d467ad904d1ea23d6c8268f52ab232b1c9f78afa9eb708cc11a82291eb53d461168f50ab1f17e492686270cad562e957854887ff0ffc2739420931719ec33b898aab1311742658486a7b70e3c20a501d8792595c26e4fe1845e08dc7f048058cf219f42d345cf8066173c82888050df93f6e22883be9faf4f6c7eb4fa99f5240740c18fdaa09b08bc11b82352099534e33c94d2ab0f3dec2c28f86ab0b52a432a55838302071a973c6a50aee4b9aac0c465079259ac40585d882b7047409f815aaaff180c881557daafa091cb08557d805e05e4aff557b84964e84ab7c2832adb03940505567864e1a02935c53b24d5559613586e6aa93096474492df1d5d17a68f185e8aa8355046245543945231dc2dc8c7aaa830df461b55218d061a14a908c3aaa6f036c06c8ef4aa63361c0f98b18aa43523462751a5a34a2c7aa8ac27503f9543606b8072aa071a145878d6f03e630eaa80c7910f9553d63428d7b162207cc61f54f3949a0d624d4c9a9074148ae915886ea9e3073ca77c28b0421537e86894df1d5953b63c88786a9bf15442aa8f2ea9a310041ca54b7877a0efc33594b588124bf2a57c4b91371363e3418d8f152d4be606a886f07d24be2a4ac68318fa044c54b5473989e0ccc68252e581b647ea918c3e52491333635f85370ac133164bc899e995b1a0c3428cad199e331426785bf198248b46664d8f8d0a29b42678a8688ff19b4338806900da130a12cc6830d0a09642418d8f08fd096635f868304b2157c9188b271642133c2df8b1f26ba2c92918c10f0d0637d462c8db50226170453e8dbf0d06267c62c906d06720ccc5e88d0f02d621fc1ac522d8d7e4d726fac6bf099e17142e18da726ba36ca2afc6830d0a11fea398d7484b3363c23f8259099e157c6c786831bea044c9858ad3246216d456a4df5940e16fc2da8a0b246228222afc6bf1bea159c59b855f06f537d6341855f1c0611441bd8b3684b311fc6c7810f0d7e1a0c56d8b47116a044c5068df51c062d3c2b592e504b21a0c45a8b4715b61af491691e90866111c58683f50f4e1fec2c381eb03ea2b0443f8657054a09fa916c6bd245a032c22a865c9beb1a0c6c78adb022628342afc10f0d7e19bc33686710752130c2d385ad028637d223fc55f08fd48c6336866f0752169c33884bd098606ec35e862b292a52ba2afcd8f0b6e170c2e0810f0d061af491894b523d219742af8c8513c2044c54e92e5245b1afc916455f8cde51fc64d807d0abd52d6337866d0d0619c44f88e030752326c26185a70b5a01f40a19483854e032a918cd8f0b6e170c2e0810f0d7e19bc33686830ce2520c4f88e0326160ea408984c30b4e16b455181432461520e08786730d061a1435e8455088e2e242af8c8502262a7497294830cae489419452e58cda19c40a184c125ca130aa41c67301960a94194455f8cde19b433883a90986169c0a1855e9dbb486c2d4458b8c56195a2afc62b019511fe6c7847f021e1afc337866d0d0619c42af8c7d02262a5c76e84c3097a04ac0dd81450b16169c2d68df5854e52bc0cf866b81ce038c1df458b8d0631f466582dd0d7a380c6fa943104161a6476b82ff0b1619aa76ec6830d7e1af433883a91c0637d49ae8de3290655fca188ccb04163b5476e83af0aa2153c81a54838d06275425c92e58d7e57bc35e815720da0ecc0dc91188abf363c26785bd0b8a4b942af806d0b7a))) (q (ReplayFast.packedGroup 6 0x17543d7879f079d05a6135885282770b0c164813b01ae033c74d91d51c7104ee09d81690d0a0b0c16482550ac63b1478c91d504d20164726902d28a64f3a2b1c13b02d204d434282550ac63a3471b8ea71c8e20c40be8187298a399a71bc269205a1afc342860104aa01641ca83e5083238dc9e78e389c6f016410081d7039a00943428269205a0e541f2813504aa190474994c5279e38fc71e8e33052200d403986f30dfa471c3db823d087e39442e880b91c6e0f8c26c88d49d271afc12a817d033620c471e8e510f621bdc11780789ca3190441f8e51037221fa746c6851d363afc71d883102fa061c72d8e8b80ae04a22b1c13b0d0a09d475f80530ac629661b394d08ac704ec13a8ebf00a609ac75b8e9b00be04d434286411d86107c2b18073000a00d472d8129031e05f4748919f1d79158e20f86fd0f6e5004763413b82d20b0c16482550c820de401c8563027609d476280730dee1bf43d88a5912ee3b0a52cc27500e61bcc3958ec504d604d434282c30c821e6c3db883f1d92296474588c9013604a44c38e5b24ba3a4252cc4d909e229647484e8b87b644ac1ef802d06b63b047de821d08420e74740c5911d6929660d1868500e6235437c8e5b0e7a013c094817d13ca3b1a09dc25505920b0c0b4856300720de409a86bf0d0a1804320841d0276393471d8269205a01cc37e87b7107e39444bb8e4b07b613642788e370336068c46a94c51c6525de1f38976827704d412a803914b204ec7624a5980721a1403988310dea05f40c38701298a4b2c736456380723a6c75691d51c7204ee09d92ca82d3017c33782c30592180432881690ac63a6c75391d504d200e48168e9f0be2194475982951c723a9c3288eb30d0a095422383dd171221fc75581a108560fac3a4456382d21944337866d05860b2430082550ac616a42d3806b10fe296475f91d503ae080472380551062061c7334a598342017c337803914b209ac13a8eb70be23b2c14a904d1d86517c0394a59807201bc52c81d71042080402a8c3894b3068403582551d8e0a0c71d89c500e620c417886f303021c7c7488141248e39dc76484a1026d1d5e72a926d1c69158e328805f0cde0b0c300856300d64efc10e93c5005a073475b85f10ca23b2c14a808304aa111c1ee887f1d8606842ea842b0ead158e32881690ac609a442945638d0a3b2c75a8ebf0b1e08bc5a08b15088e0df458541698ca219bc33682c3088e0ebc2d38169043a29647658ec11d6a0a6411788e482d31a1400f924482ab0a64117870882774f7c38141358d060b2c1648641003a03c4a6b8563027603ec07e8155064a046c17881351d8e39dc7488e9b0356468c06b8729223a1edc37c81691d8a318c9e18e3b1d7e1024050416981ae1a142aa8fe12462110a09ac5630d0a05a4924844729be1a140b49249088e1afc09d8683059205549ae83e5064a0bc407d856301e21904740902313d21bcc37e871f0f6e04d473a8e870aaa110a0b4c563006e0b243418155064a0bc409d811b01fa03ec00e82cb1d1a3a2c11a81689d1b036c06b80cf1d5a38e422380a09d171a0c2b186bf0d0a3a049ae82350b0a2c4c5a384cf166d3a06164868302aa0c94178813b01fa03ec2b18e991d12480c81141699d2a48147414155827603ec07e8e9329ae3aec2b18029058639fc3368673062a3bf410d8ed1044e073c8f0413b8ac601bca6b80f10d060b24a7a81a10276055419282f102d2396c73b8e9b006a04c406b94ce82d30b0c01494f50ce619c409d810d0cda0b24341856300de0554192831b043a162417881b901e200dc0b486511d021bcca324e8183421dec38f879d02623a3474091f51d1505a6a7a813b05921a0c2b1806f02aa0c9417881a101e2537c0b4807327823a1a0fbd37f0ca905a6a7a86730ce204ec086856303721afc0b482cb0c8207daa7ac02310fd537e06d80d71d59519611a80769fe31a0c7f8511981b6110490380729daf3aec7318d5193d209624e3c9c713d22a2e73b84a31d8127a63418685151627a426484cd189127a6545868313d253d2545c683151653d42658de303e62cf2545c6830d0a13242669530938f0964a908e5b1cda39642aa91a48ac70b2c2b182c929ae008c337866d0d061a1416186011aa2271c065813b1dae16b454583b107520c9475d8eff1e0e3b442c2822921a32c4c5a38f2789962c8276bc655027600a435f866d0ce619c42d191d3245a130c18a81532b3e05a476b8f271e5a3a247378f3321a212a4a324f27a9be37d4251849f1d1537d634186851ada2c7c6fa8dae951719cca3049c7858600a410e82cb29ae00ac011866d0ce619c454589c71d6a164476083ad01963c960a18b4fa55e13024e3c2c9058600a410e8a8b0c020b2c2b18d51169e39e433686730d0a48b41db9249138e0c6a76bce851e4639a479282589cf31a0c1928f010b223b425a7c029043a00ac011866d0ce20eb406581430982567c0dc81531cfe3b4477e8e93039e08a48f04a8b858600a410e86010596158c6a894d70056008c3368671169e0ec41d680cb245a050c260959f02a63aec77f858515152d3ea6b8b4f1d820b0c014821d0596158c6a8866d0d061a14338922d076e3b1c92489bd138e130c73b84a316452d3e91682c30052087416585631aa21a0c3428601076e49244e38e791e46) (q (ReplayFast.packedGroup 6 0x38569bf8df583c20ca26c7ce1f06a2388a6a8cdeb26c132b628290449947119480e4a8b99e6337c86b8cf093bf1444209463f8c7e3fa41f58f8c8c7f0fb41f38f8a8abf4b0431f416981b647f44bb413b81aa0fa420f9597011504d609d81351c2e04d434182c902d20c94751416982d204d433686730abe054472c8eaf15160c6a2afc1351d450c667638e771d823a6472d4169826a054c7514135827604d43418685059219040b482f1064a564c0338319009205340948e7f02fa3fc40d2855f1e0a037c2aa89e50e7e1edc41f8e710882110c7848f01084a107c1f2887f1e163c0c6c9912b06da271e311853d0759157e7f88683064a39fc337866d0ce219441d98f0b1e02169c91f4319859204ec0b482f12b261a0c19282551cc60c64721926d0e0646e42af8651076a3c2c77f83b31e021d761ae93848abf0b24341816905e20c9473182550632390c93687050e7a061c35f8f050abe39fc7f8856704b23b5c4f2849d0342277a2afd26d0e0a1cf40c381a513ca3fc218cc2c90d0605a417883251cc61afc13a8ebb26ba35447f843178096490a0b4c3170cde19b433982c302d20c642af86510eba0ecc2d3831504411d76328806b0cde19b416183b310fe169c0a082208abf1afc2b3816906320c5c2af814d1e0e01ec9218ed68abf05a418c8317026a19cc3428159009204a42af826b031e0cba2afd2430cda19cc3008283062a271218ccca302b905a618b813b026a1afc33686830ce20b243008325060e0c647098e2d02ae388c8ff8e1902d24f2c10b855f0ace38ac0fb89e90aaa130c8d2952082d31a1412a826b1c6e38740c781d102d238522afc13b0ca2386471686bf0cde19b434186012796169c1d4935d075e27a4712855f1bea16142678db486330c5c337866d0c021d7418c8651138e4f2c1d985a6938f054c1da8e671cde0b243418325060e1afc336867104ea396c1d9935d13d21614261855f2aea36d218cc153062e0b243418325060e1d7472a81a51cca39bc03581350cda19c416586011cda271c24e84c1098604dc39091b310fe46dc396873b0372279472b818101f238cc13580471c72397c0e683188ebb054c34182c9062e0c94183825515163a247228f130eba09ac13a87211dce3b1c8db81d11f5d2a2e0a982c90d060c9418386bf0cde19b43008259093a271c32883b30b4e4efc9ae8d511515271e35f856700f6490c4e386550eaf4dfc2d1802d07590c5e09d866d0ce61a0c16483171c363b4491c8324862f0c5c3ab8ca380d20b2409d9593028221fa3abc317029a0544731831705920534651815105861d5c7834ca380d21afc2b081bb10fd1d5e35f82551aa23aec8ea8269033e390c771818724da363c381874d230616dca0843179cf2328c71a8135059209543208317195a3a1c71f87571c923a149778e688eaf037c73887b10f5e46cc38087571d1f069425181369d0f1a140a98049025205f47218e7f1e023c140d2855522424a4218bc66d0ce63fc47228153062d32b6328866d194619cc18d866d0cde16b476f8cac9cf3328c71a813b0c82384c7138e0f034a034471684a3026e1ca43cd87b71ce238ac32892ed1c6139c621094ba994738d433686730d060b248338ca29c8f15446d44e459c9e3a249778e6e9c7f393473692ef1d0d328e09d86bf0cda19cc1648601062e564c7218f0726ba0ecc1d88f05083a3bfc2aa83ed194538d609d86bf0cda19cc16482751c6a38fc18b95931d7608a49ae83b31e0e2b9c2aa8f049c7f19cc33686830592419a71cc06d0d7e011c0a983b1005e41b41b6841325b538d633982750cda1a0c16490670cda19bc2d68673062e39e475d822915d505a671a91a2827705a409d4e358e4246dc7d7413b827600dc1648e3f0866036c03986f30e3e39147218e351c661afc72782590ace27a271ac683064a0bc435f814f1c9e38d42b38e8f1c71391671f80db027600dc03986f50e0210cc30081eb050609549e792cb07ca0fa472382c904aa20c40be8e3f01b604ec01b80730dea1c0496593cf0de61c7c219860103d60a0c02f81350d7e1a0c342832505e239c47228129029e015c2b38ea71e363a0c747c9e9034a04da722c2551c7e036c9e783e907ca04ec01b80730dea1c0496584330c0207ac1418e671c8a39aa738c17d07ca01fc0c395951d1e3a9c4c383671d623a941ee8423036a17ac3fa829b1d65391e3008eff1e0639161b3909b07b938fe300813b03d60a0c09a868505860b2412a8e711c8a04a400d802100ae391c06793cf1062318c37983e5019e01fc02f8e951e223ab471f81a703020f7474b85eb130e3cc4797829b08621fd274ac0cf00be194474a82350b0a3ade57d8e9f86662b4a74ac07f1e1a3c7c75381a7053606043fa8e950862491c78e4e479c8e08d42c28afb1d270cdc5034e45806e1a0c0be88311c72035c03986f30df21c7c39e8e45034e071c721854d064a053c1788e4f1c6a27a409b4e7180be04d412a8e931cda38cc32880cf1062318c73986f31cb205f403f81811cae39940d3829b0fea4c0c2188e6b130e39c2749c06f0d7e1a0c16482551d260c940cf8c390c0204ec0f582830d0a0b2c912823529213a6625182589d27390c41881871d453a3602c83949ca3033c9e74e3f9e320fac7944e37809e04a252cc0530d0a29622b1c3e712ee) (ReplayFast.packedGroup 6 0x75c48893bf0dbe0c2418182f10b12166c7c486810bee3e440dc8f772726468c9e18729223a3e1c3cd86f920da01cc23c800910360e747c68427272d3b8e7b781bd1f263cdc06b8f850342032402f8e331dc60bc44108f7b006e264410d89c500e216242d085a3039a3dfc37986f722ea3e2414991a9238e20f42168f8b1f224c042e882409dc73cdc06b81a11dc63dec01b920500e23ddc37981b90e3e3e4409b90f989423e3a771c1bd1f263cdc06b8f850dbe3e242fb80791f221bcc0dc871f1dc53dbe0de8f931e6e035c7c281a101923e0411b81df05e246d43c092ea908706e47c841df9e6e08dc7c28351051a035c4888f7b006e3dbc12a82571efe077c87c90e504a63e242c485eb107a3e2a0decf3701ae3e140d080c9278206f47bb81b91f221b1c4218f810c8a08dc1a5883905e21d8c48886f71e8e3dea421cf3701ae06f47bb81b91f2210c49e08f8503420324062805f1c66210c11a8f7b1f06075c48885f7277e0bc418483031f121674340810b20da3e1c8fd93c322de1bca421cf91086247d417888211ef6210c4e280831efd47d67c28f910d8e10c430380d7034246d43c087e723ea162436c93bf1176210c7bd434b81ae0d4411b924f06951b7e06485a3277117de06b81a101820324254842d0f2a488414d828d05263e347c98f811efe194413482d2837b4f040d08f37010206f47c4858d085e1b7c9e7823503ae3dea0dec12b02c206f404093c10c0e3cdc719938d005a078c0eb81df1c6a3dec1d682350b4a210c8ba842b0bee3e2a9c6c0f92782032479b93cf084a3e34a06938c857f191415f540d8342032479b891105e24f0c9efc3af1f0d4f3e07c80810342032438653c185363e129c6cf7b006e08d4902936585e2086a2fbc4ed0bee4c029b0c28d1f024bbe076921a83ef3dd40ac80e9053e3de4178831d05ae52a47c781f7076a0ecc3288f871f123e4c1ae8e8f223e4e120fbc6411ef23e3497781f71f114bbe06f8e8f1ce21edc39452d3854e18e295fc2f723061d4c3cd84a329994a761d98f8ca50b16241518f7f01060a7c7c082a71f26018414393bb0fea1f9c39b92850c8a1882942c0c90d8a1b1c7c885490a9a3de492cc35103951e0e1518f7f01060a7c7c082a71f26018414380c901c2109432387130e161e0c396861f0c42175436286c71f163e442a584d909e23ddc9c98166a48b06c403082f7247e46ec8e0874d0026085291fc00d001e4a1291cc287053e3df47c281d305ee08548ca9416a137191ca9247438b463e2406680c101861d0c79b80eb23c23e347bc8f810c920a2412b823305761da43db8e711f1d1d0e0e881eb0b463e242c480cd006e08d4038883d0de61bd437d8f8b238e426c3a187671f020a2412b938703f20aec2e895870c920d9c7c683f707b9426e0768f8d213610842128f890b463e4a84dcf79019a020c84d923185263e1284dc05f1cda1fd2742c0e91e6e00dc0768f8d019a030471980bb083e108421184251f163e247c88f93097226e474285a305e2426c7be820f231f463c0385217a8ba3e12744c0d91d11483e25c8f90a21b108c8865203819a3e3407591fda0523cda8c2c7b10f5a46cc8c251e180ce03a406551d5a5c21ac28d7c1a7051a1fd28d4c083052646ea8d2cf9d2349467e8c782129f3b3e747c6919f1f093e760a8814500d2108420f84251f123e2c7c9836d13721ab42d1807b1f39469679b815f060e3df41178f37028a0bc40578e3302be0c2c1828f85233e3e342108f8900f2592437985892349467e7bc8145028201a47c7919f018603b40758f811e6e057c1a88307063a0c847be822b16022bd426690f715f1467e0a2814100d20bc40578e331cae3cdc0af830706160c147be919f1f1259242c483af1f0e47ec11786f3234b468482f519f815e02ec2178f9301960a941508f7f1f02074c115820f2243463c03c509b844e3e0c1838f7ca0db0da49c6506781c21ec43248976a09b395c7ba4859884a3e4a13ec1df03ae09f4074829f25391d060eb8f7b03be0ec4ac38f87008a3dfc0e6885904aa07e43a091c71f5e3e1270ac1b9065d21660eb81df1ef60ec4ac3902d07663e347c7887b157238547bc86550aaa1b042b38858a05b3dfc7bd8f8104fa095c816504583be3dfc0f580e91f0209f412b83b12b0e40b61198ab8a0334a541da8f869fe3036c0384fe981c219242204fe1854a17ac97983dd07be00b4275946f04a53cbe1838f829e2324447bd4f0bac923e22771d1a31eed3b7e04194709daf084c8d791a1000651d21a1c3431f093ace1fb91069d5b17fc32b4e9989e244a20aac58f1d2a055274bcf8725d20ecc79b4e958006003c95f4709810a107c3844e898de640a2743c0791e6d3a160a5940d020a4b1273fd2171ee91e769e28f7e857b0a3c32380e1084201947bc8f85034e0af49c2835b00220d84389920f1f161e0c1f292d30ba20f7215ec79d1cfe4d947bc822d1efa3e140d3864701c20a3c15e8255084201943cc91b90fce46ec96980830ba244dc7bf4e7f9ef239e61a88f848f3b0a3c21087630ebe1da48dc879d0f6e4e1496991a906b60d842e883e507ba3e2a73bcf791cdb069c7c24e5782a23e0a72ad25906a2069c80c4e4584ea3daa71fc091033d38e62ff93f290b3216459b4e35896212dc8ba476181c21d8270ec5a31321)))) (q (q (ReplayFast.packedGroup 6 0x4c424e800d002a1d947c987571f12108440d91a90b121e727a4c2bf00e52f660d88061057e000c0048005006e04c47bd872923664efc3cd858910363e242d18f930ecb109414d91ba8ec308ac25244ed8f363e1c2aa82bf09da3e2403284211ce20d743208647073a3e4c2c492f31efe3e1404181a706a23d22276c55509da3e442118fe889db0db42aa82bf086638cc1e086491fd2110c21283e51f26364c6dc912b0eca17442f584ed1ef63dfc3b083ad0b3e446c5024761809619240368e33096e2f6488d887704063df412a822d03a61d823b4c2bf08663e2c31f841f08791d963b28e7720311d9611981eb07623e1cac38f850c92155415f843306a220e43b187650ed2200439e87b70b9251b422185891eea52bc31f50199e6e08c473c91e49edf051c771c2a123c1271e14a914691a3105c1cd455f828e0a1c14791e11f010a4617b94b920bd09f68c39410828f3e3c0a38f7d04fa3e3414884231f223e140dd8f7505ee3de40dc93931ede3e2420f8f8b06da10947c982bf0aaa4b3454487291dc61edc320844307ca364c4e3912a85233e1413e8f8d057e0a442af8f79028e3df403181a1052e02f439e88d11eea06ec7c88553221a19040e58ee3818203241a7835105ae3e02468c1471efa018c13e8f8d057e157c0d0829723761d3417b821500261b8a2afc27d1f1a0afc0a38f7d010202cc7bb81b703723dd47c28f9121f2491215fc0df1ef10a462c48f6f1f1209f47c681471efa032415f8f371ef20ec47c38f8f0b1e15547c9855f1ede3e2413e8f8d028e3df403181a1052226e424e8ee3017a1fd43f287ad087a0f9489584d90a7a14a47c8429184fa3e340a38f7d00c606840648f8b0c7e0d7c21e87b10f5e1eb43c5879f0fea23441e7829105163dec2e88f7f1f0207641348252857f0afc771c14715ff3b8c7be42bf828e3df41178aff00060afa2afc083010a3dfc7c589b90bd6157a7b7c27d1f1a10847b78f75036e3ddc04081a1028e3df40318f7901be3e1414b80bd0fca46ec8dc81bb1f22032488686411f1e127c82083a125da1b142c4863d1f253dbe7c78f7904fa3e340d080df0aaa45bc4dad1b30e76279419b81ca84fb09f479b8f791f1e26d439490191eea3dbc8b7c1471efa1b7c747501984fa395c79b49b58f3609f479b81471efa0ecc1da8f8f1f123e1c2c894cd093e128c4da8f909edf0ecc7c449b583763dd213ec27d1337035c7bc427d84fa051c7be822f0342266c7c48591136a3b8e14b8f849337266c7c5808504fa2bfe0a38f7d045e2bfc7c880790dee4eb47c2499b828e3df41178aff04fa06841d78f87007205547c982bf05223dfc2f5899a857f051c7be80630342469c0408f77036e0afa0aac22f053205524cdcd9322520fe40bb899a915f15dc2f585a884fb051c7be822f115e3e4c0578aff1f2210b47c4827d1c2b1bcc03c4aff828e3df40d081bb242e3dd2457c0af0176051c7be81a108623e440dd82bf9cfe3e1213ed1a10e5602ec0a38f7d04fa16248d6821104263dfc00982bf10873dd436fc2f71f090afe0d081b703763ddc7c884291f160db42f592a107c509f68e380af028e3df40d08f8504fa3e440dd945d1ee909f605780bb028e3df40d0851508523e2c1b689b91cfe06dc45794b10ba23dfc0e9824083c303747bc41bd851e0afa0a3c1bd028e3cdc79781e0828f051c0de8f7901ae017c0dd8f911f0a09f40d080c1019201c437986fb0dee471c3b386df043627140e681d71efe3deca6391a91f5e3e04218842304aa0b4c7c986511f191b7e79781bc828f06f406480c51c6600dc01c8f7b1f0e075c10e821b0d5a0c340a3906c837b1b7c0de47418846238236fc1e11ef209f40ac831d1f0a1b7c3a08ee31f2607dc7c0864506a22bfc1d9865a8dbf3e3c7ba81e105e23de413e8f8909463a3c394879b0dbe3e4425f842d0aa240642b28b1e8dbf0784167c1b928550786064821b138a078470a827d138a032410d81e10e823e241678f75044224447c784a31ef23e4425f855115ca2c7c36f856524c611447c98843164e2c942df902c859f06dc198427d84fa3dd472b8f6e84fb0b3c13e8f6e859f27147bf8083019208840308f6f1ef20b3c2d183b31f263e3c7c68f85052a109432180df0aaa4aac82442cf8192086c7b78f79138a3dfc04181d71ef606847c482cf04663e047c784a310863e3406f842124623d6a421c0c904363e3c25182210b4227147bf808303ae3dec0e6858900c20ed43288f8710f60d7402294cd0f260a0c36e85fd272618ec0dc86d6859f3e24064821b1ede3de44e28f7f0106075c0f182210b1206847c9842f052a3e142d38fa30d4a3e3c2518f5b0742037c3cb8f8d223a0ed409995872726210c6db427d84fa085c09581f71f0208cc5028f7a84fb030406493b9043a08847bd82331f063e0418e827d059d3dbe79b80c9046a3dec7c18911060e06f67ba81bd1ef13b8e064821d26fe3e2410d82f10b1206847c781411eea128c09b8729223a1e6c37c839f299a0e840048f87084201dc7c683b51e6d210e36388428dbf0bc44e28f7f052a020c064821b03ae3dec0f182210c0e06840de87411f123e3c21784a31eb6037c7c683b51f0e3e8c2c28b208bef00447bf83a30b124f120decf3701ae3e140d080c9018a38cc0de8f931ede3b8c11a8f7b1f06) (q (ReplayFast.packedGroup 6 0x3c40148e330bee3cdc7bc81a503ee3e4c82f847904460bc437141f785663e248868029043607dc15e8f808bef44347ba849d03f645bc57f80f1005217dc276870c8bef14947c881671eee00ac0a3808500063e2c03984f107b61bf42a283e50f6e153421e41fba2de0acc7c4910d1eea008c0a38f8d1ef2032c0d280eb1e6e21640fd45259f0a0acc7c480f1221a3dd436f861b0e521e6c8d985251efa06cc254806115fe1c448e091a90bed1c460f08f81053e45ba36fc5251efa1d647c081e105e244347ba81b3056614540b38f77021600a410f821b28fa4a12292d10d1eea1b7c2928f8105663e243888f930b2e1ccc8868f75036612a457f80f122de48fc8e0473385663e248868f7501e20a747bf8f8505ee1df430d47118a4a3e048868f7503660acc7c484a915fe03c4150916f236211e60b38f77005611e2292cf7905663e248868f7501e23e1417b861b24aa4baa23cc083010a3dfc7c585eb02f20f8a1d1d30513660e8a0b3cf850a4a3e0423c8f7d221a3dd417b81668a4b14947c984791efa44347ba81ab01020acc7c48aff01e2008c0a382a122de032c0768f8d08421b7c371416782ce078423c8f7d0e220acc7c4910d1eea008c0a3842101963e340758f3710463de20b3c1e10a4a3e4c23c8f7d221a05849888f7503560acc7c48aff01e200ac0a382a51f0a3dfc17b87330e22059c216842709b23e447c583e30c6624c42a5452588f23df48868f750f023e040f085248f031e041598f8908f23df42cb910d1eea0a747bf923910b3128c7c747818046051c8a3910d1eea11e47be85258dbe0acc3c08f8888f300a4292847903c252847c0447982c2149423c80291f5e1c4223cc2b31f1244347ba80230052051c217842d08423e4c7c88f8d054e482411180cb05ca03ac0868f3708f211d41a590da8f0310bc388d10d1eea02040d580f115fe1b8a292cf8502c20acc7c4910d1eea008c0a38859054e45bc292842101963e3487c80ed01d63de43798f810e3e468c17881de8a4b4434159816110b20a9c8b7859b1eea06ac0408f8900c22bfc078802b003a008c01481471c661c4405e8781223a149430d94171f2212741a686c50a9611e47f6821a90b34c4440285a70cf604321e5c10902161692159c3cb221a3dd415986df1ef90ace1e582f10052474c4e28f811efe07841598f849037486c7be4769a21a3dd40a380ed1f0a486c17b8f7c89db06c47c241fba21a3dd457f80f1026607ec8d843cb9036447437c84ed1e6e1da47be83cb1f021d6e0f09028879700a40a383cb053e1d6a3b4c4ed1e6e206c88e86f90e4e461c57f888b10ee3e0405783ca89db206c39487b707660ec47bc8f8d1f0e3e3c2aa876909da3e041e58f6f10b121de57f822f10ee01c2445c22b0ec221de003820e90373e148868f7501e206c409847e7845e3b5a1e5d10d1eea03c41e582a1053e0a747c98f7d1f0a3dfc2c79411230e1c9c966477da32a50421e5d10d1eea2bfc0788023028e032c8f080cd1e6e3de40d281310dc607ee88e800303f50ace041910d1eea2bfc0788029028e06c41598f8107963df414f87590dc61d6e40d8f930b4608723acc29f0a4b00a49b243cba21a3dd417b81d305663e040d8808300c22bfc078802b0eb61d643be91bb04820d3430b8f9305423dbc79b91b523250ace8868f75036203c401582b31efa0bdc3ad877d0fcd0ace71983cb1eee042408585a505663e2c041802b00520eb482c849d085614947c982f110ed0ace1e58f770216042401580291c660acc7be85a5075a12747d78525a21a3dd407893390e4e1e043f342b387963ddc8868f750362020c0308aff01e200ac0e982f70eb61d643be91bb048208ec1a3834d0ba20acc74c91831f221d3c292911d26711d6e8d9874d027249cca0843cba21a3dd40d8823901e23a5c0b384d90eb63df41e58f8b225217441168aae879703c48868f7503623a5c0b38aff010613643ad8f7d05ee074c015888b075a12748e0941707964492445c58928221d3c3bf87e7a5d63de23adc08315fe44347ba81b100c208e40b0888b017a44749dd87e7005600a43ad8f9320b216242ce93991f1619142ea861ea0b344347ba81b115fe03c40158029075a12748e08faf85e2087a3adc2a70b461d6a445d10d005600a444588770b460b9482c83ac91173e4c218842b1f223e2c44593990cfa44b274bd10d1eea06c4041806115fe1cbc39886f7236602f43998f7d1f5e0a9c7c984251f1a0ebc74b4fafa21a3dd401580230052051c065875b0b463e4c21292028eb7088c1d682f1093a505a399c7330f021d6c397874d03a60bdc7d7820f0566499a8dac147045a08bc7c091a7a3c23cda8b7c023028e451e06680caa21b040c082832a8b4b16742d28680a1f33e3407680eb23fa3e02820c02904392bfe57f93c11f252bfe143802315fe00ac00e80291c6657c4820821d20bf166c94450418056008c00e95f12033042c1954f498cea17ba293cf370a9e3d247c082bf0a4e408c03c8f7b045e4efc7be452788460afc37986fd0fbe1edc220843d0c82190c1f28f932256131426c86c50a4d3d2679b854f08460afc81492071fd12f660d4910c903710942178f8d105a3e221a5c6c51ef206941788f81028e01bc0778f8526c20d2a3cec1b100c20afc5ec8f490de61bdc3c8871f026e) (ReplayFast.packedGroup 6 0x1e6c7ba839f093a1c3a168c1f703be3e4c03381470c92520c18741f7857616240318f8903be3e4c03380ab1c66030c07480eb1f023e3421082d11efa16840fb82331ef63e0c025891103ae0c0c017905f20da0d6c1b98f87073a3e2c8dc906683ef03a47c080eb1f1a19240318f8908423de436f8fe903ee1ed2168c063068e3e2215dc0631f120aec7be82d1068f030c07480eb236a3e047c686df0e190b4615d81df1f26019c0a382d1061e445c7c0430f9efa019c0a380cb045a018c7c4859103be3e4c7bc82a51efe3e148d6912710710b460318f8905763df42c881df1f263de40338147057e3e04324822d1f1a0ed40658f87054a3dfc7c283511f1e2bf495f82d106a50afe0ef8f9300ce051c88b42bb83be3e4c7bc8067028e0a9c9e293b91cda3dfc7bd80cb0106018c7c48065019a03a40758f811f1a0a2412b823308422e0214cd20f1ee90a56017836506da3e1c4bb8f8a8477012c8f5406380fa077c7c98f6f1f023de4033814701960a1c15382a51efa3dfc7c2822d03a6018c2c482110e9a1d8c41c86492539018e7bc81df1f263e140d382a51efe020c7b78f81054e3df41168063050e07841d98f8d0c9220e43b1875f0e9a1fd48c1841f08460bdc7c58f91295e3dd20efc0670156077c2c4858f0b1a3df47c493c51efe0ecc7c682bf084a190c11d8f7b0096075c017835b06ca0db47c385631f1508ee0ef858d1f12163c7be85890476030c822821c8477077c2c4858d1f120ecc7c68643084a0afc2c78f7d278a3dfc14a8f79028e3e3c2aa84410f6a1d9c90d8f810466085612b82ba83bf08547c681df1f1210bc1da8f8706ba0e743cc918704763df414c830f1cae210a187c0eb00ce051c1099411045a3dfc9128f80847708ec22b81df1f1210bc10a8f8d076a3e1c1ae839d0f3603ac0328f79028e4f147bf82951cda1c4c0f0921b1f0108ee0ef8f89085e08547c683b51f0e0d741ce91b900ca181c7bc80670156051c2d5823b0096075c01785790b4e0c3c3568f75104227140d28f811efe3e140f091a88477181c0ef85ab042a3e340758067028e222410a8f8d076a561c0758147243640b210acf8f042a115c0ef8f890c860afc21780651ef239c43d887b723720e741d08361093a128c7c58f750dc6157c389421583be3e2415e8f8101d2181c0a3921b0b55077e0ef82151f0208b41198f7d062e3dea10ac55f1ef2019c0a380e9244a486c7bf8f7d0106074c72b8f8500c63dd40d383b305ee3e3410a82bf0e9a1d920efc14703be3df411d8f8101d2486a11dcf791f0a069c1a883b31f1a109432282ab0c0e3e3432d88b311622d8a0efcf791cda157c7bc823b1f02078432281df00c6019c05587630ebe1d34981821128523e2c0e68f7b06da012c017423b8abe019c0a380e9244a3dfc7c2823b05ee4132168c1511ee908ee8d6874f0efe0d1c1a6834f235a1d2c8db81d30476090412a85d10c2e17541688edf1f160afc6c984471f191c3e7ce814a8e1b0a2c21085911fd21ec48dc874d251d186e21081a50946186c0088f5a8dc73de40a381a903463e447bb91d509e2151236fcf790aaa3e3a30dc1a5094623422fbc42124dd14960a385251c663e042fb83ad093a12e471a8f750eb61bcc38f821f05e213b409b45f7857e00b41ad836506da3e1c7c5841f278a36f47bf8f930c8e158a2f3c1470a4b486c23cd4d901da3e347c183d185e20c1c7ba879d1f090c2606193b91ef61bec3b38f8506123dd418383d086131bcc7c280c327723dec37d87670e3e38cc0d883d105e20c241818137093a128c78543d1a1ca3dfca638f78874700dca868f78869708ac0f0921485673dd40d88e7e84fb266c79b427783524eba0fbc76703bf20e47c241398aa24962085cf791e6e042c09c8f810ca23e140368f89084e3e2c05780bb00d63df406380bf1c660bdc9008f7b05a609dc361910b07f21162085c1470216059e1509208827301ac09c410b9ef23cdc7c08167015e02e40a380cb02163df47c2835103be0bc41a581f70a9a2a240e5800503f71cec37b950c83ef0bc47bc8f3702ce02e40a385490a8e07dc24e84d927263ddc8f9813683bf3cdc0b381de83ef051c7198549134e3e2c2138f890b4638d410e4167854e04e67be810b90463e12055ce3300560acc7c481671eee042408580ab085e10b421384211f263e447c58f8d09e20f8c1ed85e70d021b4422289a681573de405581391f2611e48b781fb221a3dd457f80f11f4904e62928f91015645bc0fd81671eee0acc7c4910d1eea008c0a381391f02491c7c68f792442469a09cc2b31f1207dc7be8597015645bc0fd910d1eea2bfc11684ed074502ae0fd81f71efa0acc7c4910d1eea2bfc05585f707a23e4a055c1fb03ee3df41598f89221a3dd407880ab057e07847c68f810ed20a8414e81391f263dfc393859704f917de0fd81f71efa44347ba8aff01e20a947c28f7f03620bdc91743d18b2e49147c241fb85663e2488688591ee907de7bc81f70a4a3e441518f7f054e3e4c0418aff053e3e040f0910d1eea01847c281b10e261e840fd87f50e6e03c40a38351236206c424e870f0a8907ee0b38f7705663e2426c84f107a23e2a0fbc1f705663e248868f7501e200a4820858907421e5c88e821b05e24ce47c241f783f645bc0b38f77021604248868f7515fe))) (q (ReplayFast.packedGroup 6 0x149c2a98f568a4f415c1178f588a4b3d1411a82291ec6154c7b044ed8c4a1b52270c5f921263ef489585ec862b0504170831489bf188c0ea44b58c024d0223cc62701950eae23983ab09850f46301828487470d9c1f1439d8a0e159a1b9c6010cb90d365fe8be908722ec21a5c3fd07bd0d1e28b8dc08687371c6d18dda861b19dc33f831486170b241aa43098792588486b4305871e40da16ac46509bd0b4638c8118857f03e493c42b38cee09da14cc5c3163d0a562658a3284ef562c992421389c23792107c5fd049617d2106c3d7255108262fd86030031081e3018c1a83ef19f433a831283c3009c85641d3884606d43fa41bd8542194416a416987fa25ec9ba414781be4ad2085c35f273d01d61fe80a480c7018c03a915b1ee901d6085814500e902ae2a9852c80eb051c085807500c63cdc0558f7d08f21aac0b440ab80ea051c7bc810b037a3e2425c8f91035203b47c684231f1e15540318f37297e02ac066805f03a60ea459c8cc108ae081c3fa41d380ea051c7bc80ed1f1a042c0de8f891f1e155425c94bf1f2202ac24e80cd00c63cdc02f85890a4e3e2c13b8209041a2b9a0dec0ab0f2201d40a380ed1f1a042c24e84210b220e820b4c0ab0f2201d40a3810b093a030c0318f371c6611e441085891ef650648e984b5039a3e2474283a08157042c03a80631e6e051c0b48f7d08f21aac37980cd017e02ac71983a323f63dec7c3882103ae0c3483641698de6018c79b822f00ea03340e9414780c63cdc7c081471efa0d2c39d810b02d23e2425c8f911f1e3e0403a80cd1ef206a42a88e79039505a67c081471efa0a2c0318f370456042c24e81690de61e448d085910422005c1cf416980c63cdc7c081e1028f042c03a80c31c6605140a38f89096a12eca0c4147821605147c08075019a030c0318f37028e1bcc7a38f10828f042c0a28f81093a01d406680c300c63cdc3c88f83122203bc4378f8f1ef63e2c1188f47061216241d094cd085e3e1c7c98eb30e8617ac7bf410b9f0a042c7c480ab028e052c8d282f102d23df42c88075019a018c79b82971ef2069c3f341698156051c797814a821702ac0a3814b234a0bc403a80cd00c63cdc719810b1f1a03b47bc815f1f020c1c18583051efa3e14b24822b0516069c2c48ed6821702ac0a3814b234a0bc403a80cd00c63cdc719810b1f023de40af83d106160c147be8f852c920a5c0d385890fcd04e626684cf19e1042e031843300ea0aac0774075837a01d42768f7480eb0a6409c8f8d021601d47c4806d03ee0a547be828b00c63cdc11580ab028e052c17882b30de646848c1820f04263dfc0038589137249d40658f8b1f0e0a940b48f928567018c79b81f7052a07867be822b03c201e214ccf85037a01d47c481b1036a0a620dec2b31efe042c03a8f8900da07dc14a8f7d0516018c79b822b03c2017c0a381bd2376032c1528f93057e162474a42bf852a3df42c784568567042c0fb82951efa0a2c0318f3703c2017c04191bb037b018c79b81f7052a0d2c7be415580723fc209cc10b00ea3e2403681f7052a3df414580631e6e078402f81470272032c1528f7f010639dc8dd86f725d24f7a09ccf93021607dc14a8f7d0516018c79b822b03c20d2c0aa8763102a19142c781bd06861882085c1f7052a3df414580631e6e08ac0f0810b05663e12085c0b900ea3e240318f3703ee0a547be81e10156051c8d2814b09723e3c7c8834b1f0a1cec09c8f7880eb02ac0a382bf017201d4085849d234a052a15fc2951efa16440318f3703ee08ac14581e10db5042e03a8069028e032c0fb82951efa0a2c0318f37045607844728f93054a16447bf91ad0ea646843cd86f3073e00243b04075857e3e340fb82951efa0a2c0318f37045607847ba80750b120b447c986db085a042a187d46328fd0b460318f3703ee0a547be828b04560784472407583ee0a547be828b00c63cdc11581e100be0b447c98597085e115c03a42d19eea0afc7c681f7052a3df40318f370456164422b88fb108e042e0858f90857f07dc14a8f7d0516018c79b822b03c210847a042bd89d205ea14ac2bf054e3e4c0fb830f1f1a191c21282a31efe020c7c2828700d607840318f370156051c1688f7b03ae0d1c15e8f89052a3e442928589075208640a58f7503621e0a14ac0631e6e017c05581b50e821fd401887ad05290d1e0318f37046e07da187c2bf03ee018c79b8237054e3e4c32282a31efe3e140f080631e6e0c3c70a808303c2018c79b805f235e3de2187c2a71f263e140318f37085e3e241d78f8725d21bec3b388391ef10b4601b823104ae07449098070857f01ac0a380ca842b0a2410a41f783ee3e02102c9c510420a0a0b4c4330c7e05a41af8ff10c121bcc3c283ce83f3089c0e780371fe207e43a386fa83ef018c79b82050b1207dc10281470b1e16447c98f8904fb0a84b2a420584fa081215dc037231d09f60318f3700d63df4117806913363e1414b82b2840b018c79b8147040a08bc40d420580c63cdc0a382051efa48947bf827d043b44848d64205828e486a0fbc5e71ef9077e8ba821c83a73a1c031c1f700c60afc7c0406383ee0aec2c480631f12077c7c98f7900ce02ac0a381e105a23e341da80cb1f0e0a1c15382a506ba3df47bf8f85045a020c0e991ad034e3e3c1028753257e) (q (ReplayFast.packedGroup 6 0x18263048b569e77120c3a04f3798de125a797c46519e50e1e2418043070d3c2e0be89869dbf48f42399402962f133c58b43cb874e0f2c017410d8cf604325f1ccfd0666311a516c4cb099e2c7a46cc3591b151dde69688d91a7d103e20792fc8d9727bc1258c4b0d9627bc12589550a3618bc78546cb93de28b41258a651e5e28ac1a086951e6e255430386cb10961ddc19482db1dbe137c51d8be313f53b7ea7e8edf14713c2e78594fc9e6f4f844f74f2fa8aa27ba788c05104013c2e51d85bb13f53b7e2e089fa94a344041998a509daf43ac6f68dbf0992365a74bc5fd0afe09242f84e9580e22ce401a80629d0f092c9294e85894225ea73fc0d9046e51149744709845e1c2263acc750a46313a6f2cf3b1bc92a7687490f32a89282654e8a0d0b6a282254ec5b70b862a7273cc35913dd39de02683949ce311c42604e6d80c63f9412d8fe69caf109484d4e079c0e38342d98e009c732fdc5fe85b317e538d6251886e9c67447c4bd4e15806a035c0384ddb81060a248dd4dc79842489c4374dc18cf219f42d44dbd8832527c20946cd8d2214643664bad8c462eb2507ca0f15311d2606a87489b170c940ac4cc1805600840944c8d991a1cea65cd12b21ea130a646d1b312f51d261f4841f0e9104360868ab6852306c41484c139826294619d8a5085270a5c149906e991718949354c898d1e1a2465c4c818b621a6c66e4c799ad63772637c11d024a00ba4cdc1a313352166280885892171dfc48548d58346235262ac03903f5186e06f861a988b037c7384c338d26545a617c083250130a606c90289843109c79f4c1b88a615925d8c42125292e062d192d2837b03b40de4b718aee4a7a5b1c0cf18c52ce60199050915b127c456486582fe219228dc5f90a352bfe300915895af17e48494aaf81ce52d2544c067267d28f6287956a9467036497b4a1d8a124f8a171c2e32b65277e2f7888d0be926ce27895e0934301548b4499b81a2560a4bdc1ab200924262848566920f096c808481b806e08d47f842bd837203f40c882bc8fcf13c41f14629854a17ac997461198f218447cd8c8a8aaf1d6c14244dd8aae137421983c313bd1846a24890924c632046468691103618a4637851d0c221f9c64486370c1a43823f3c62918de241c52f87e7103653e430094a318660dc43dd8c452c9a31e24bbc50510f9252e98e82f4921b18041b8490baafe006240dc81b1213453c62a481b8c5231bc2648c45120e308435b867705ea206a483c9db1916241ca9a48838c060c9c44195f0920f18a498787e691cb0a9c488411788ba1a3426786b50fde20d4419883b0f761f0c3f99589226212b417e85570086069408b80df0e324982421c07d012203ba391c3c124ea0efa308c62911ca12742a18c8d0e4632244218c8b0c5231bc266947910761fcc2ab862918de1334a3c88330f861bc4309860d0c22252c484890d087230cc98f8c4508ba24643f784ab20921e6c2fb48439086276c61048438e46322431488e5093a150c637834f1216212442787bb0fe6241c21c88431865242e646862918de58f48e58c811b160c849f24843869e18a46378843188a13244e59327021e28f49919650920f18a424e854318de210c62284c90aad210e82e8a5e8e4718a4472849d0a8631bc6468909121a241c35b8c8b099a252ca3c86f1108620d4419883b053628f43dd87c30fe64174622845d12321fbcac48557134212b40d380f30086037c39180bc920f18a4472849d0a86323433b8679120e31144bb8c8b093a18a44ed8c21066e242a4bbc62918de13243208909121a252ca3c86f10fde20d441d829b034e1eec3f98c79052a155c4d08c28921709dc51e48438c5231bca3c86f11076181c3f9884322aa155a483c629093a150c2808677268a1de41c683dd11f713ec0dc854891cb315456b914f2a3522ce0928393092d22c6a1c84b50c0e10cca1f488ba78a0ca243bc2e106524f14a42462990ee322c3149263190118a63148c890b762b5a083c10725261252444c38d092521de314953490b34d147598906908f53fc27a462988a218a42b248438c0254423f5c5070ac118a622887eb0caa159c30388431916141c2858c45108e315426588590c523e8242ccc8b0a2a1bc464648478fd6242c29b865d227a297a421c84328923232421d2630fd61b148f8855d2505208e22891f090370cdc51e47eb8d824d723f3cb71067a006451e47b58226122a3d0c53d19591e7628684928f334254a6247838cf21e064e2832881530f2405485d88eff17ec881453b8a761b5a175c7bb05d620a23bec03f07062874046476986424f1a0fbc1f70b511d9626694788ec706ec2a4475f8a1e067a3adc1fd040218048f74759a29e0c923a9c1a5038d1d3e32786c2821710ac085474b883a140c1f184148e8f182cb31423b84d208ea3a1c4d10f961f3c3c8873b073602e405781c68e8310b42a8849f0736540426847338d4a1b5a389c231259d07ee0fd87168e2327948c6927a8d4703d4351470f8336013c0cc470da5e221ba0adc3a50d5e11a43428393076237ac0ad8c2f22ea00ba371c0fd02f51b7e02794e88db7013c050463f8c4a4b42310c5190fd5185e6b58df08bcf05cca1d90d3033517562fd94568b43180471c4563a25222bc7de455f8bfa092c141452da2da1b0a292c5251e9a) (ReplayFast.packedGroup 6 0x37326f5c5c50d664c2c6a8c33315f5331654a833b18f531be19b833b1839312e0a080ca97cb147426686f0974b0ea48f34b89a6160cec5c44b8b9bc2171459b4b89952a17145034abd9b0a17145894ab79a52293619b8a90921307543188bc70195112e2258908947b0274288819a833b14440ce49f78c62032a31fc465257501ae31285f90c7e13b492886790cea01ac195452d8c7e14b23f5c90d0d0a143c3f549f18a7215824f5c6250ca914ee353853a93c31a944be868084f30d6413c819b13bf05ac48a49dd93ba277c1f483e71f7d277e85783ed1f8127767e190bb07d642c231cc5390c721b624ead3750acd14c607282d680bb14c402e49d181ca0292446c01913dd006e00d888c8797006c1e5410d803604324d0c01b1e6d267e00d8ede933b006c4d04989803631ba4c2c01b13bd220e00d888282b7006c0ad497d80362ada4bcc01b1579258e00d913e88f3006c23c41678036059a4afc01b1aa124fe00d94f2926f006cabe493380363fb2493c01b2c21245600d8a4c921f006c9a448f5803657e208fc01b023d22d600d91be825b006c09648a5803637aa44fc01b2aa5227600d95f0912b006caff4891803628f243fc01b244921e600d887e90e7006c923486b80364822433c01b2279032e00d80ca90c3006c87b402f803600ba42ec01b21cd216e00d90ec8da7092c15e452d8c4a2554125867d0cea4a9c19789b30da5147e1f39134898f03144aa447fa2221dfc2e9441b971613e2187c66d09d9067604e841b033a0f0cadf43018c06027414142bda54e01a428d42258bf218942f7867509d90626014965282f31a94a35412f8496312c1074115825e286a063c681018b006c92d40bf89fe1582036c62f03a901ae4d985ee80d315f41ed40678bf2147a02ec6d70cda19dc39986d9137657ac0bc817709fe13d429694e10bfe3f8200dc11500360c8c433402786ba0e0a00dc01b116a006c4488867003601a40338157004e019c03683bf0866045418e8b8900ba1114452405d80da019c44a889d077a1a3c26783790d6a44d441a85150f760c04898889e804f048c19d885c804b10cc89a401b861e006c013850100ba131c0128867022a0c74282945b124e1ad441a87bb018e140c452806b06f2258c81f406b924e031c35a883b0fe602fc81f86b5106a1eec22e89cb00d6121205fc06d00ce4e3c2ad406b80d60cec435837d10f101ae0c48860804f006c187805d004e0314a19806d00d2019c25f815709860af44c9401b80360c3c34280bf00da01ac03383bd077e0e3c22c942d25463d42011c2251c35006e00d8022818f21cc19d88f4804b4e0c662401b804a262408a830f00ba009c45280bf06b21b5400d84c9133e11fc485874f127d009608a830f00ba009c1ac86d5114a006c267897912fa11fc2df874f1309006e08a80c7017e006c361895f06b20b4cabf893e803701ac033801b004a08047168edb044e3b1a3f5d37d00311dae2fe85f0861f3dd408a885b061e24dc2e28932861f0c3c3b58115143a031c05f835929261fac194832d0cfe4b5c17a8b888fd709b48008b88861f0c3c28a876b93021fac011430fa80e0c3c091945b0b8a170c4e8430f8ed620d4424890f0d1e1ad42de85c513ba261418784cb1339243e08a89f113ee1a54a9686c92c6e278430389eb06b20754a49476ba80e043c3b5890f122a0b7417781f313a9243e3b59407021e171448782dd05de07cc4e84963a70644c24afc5ff1711008e011801b0252501a4adc50126cd2416210839a88cf13641ed436389b20592187c06d00d20c3a0f0d08f0b22432208ac115286a119c0f0811510ce0c841b141e192b607842de890492b701ac03380c7017e256c16b8025003608047a8943692b701b40338f4b1fb601724a1c517114524fe22c8ba488cf119c4a18115288e0adca1a43d1813a0f4202ec02700da01a402e9443097d119e4a19437127e119c43380c7017e01b4035806905ae0c94931895b285e082c7fd84a320e9256e03580671ed208bc83b493fa882453c49f4953a32225ea4a7c4cf27a654124a1c86700da019c19286b7077e1144013493f864a219a44cc1a9038d219e034806702b907861998115822a219c7ba895a822b07844af81150d6d0786433895b03c2258c7a58be490cf250c4af81e12892258a0f0c1e110ce1b1402e86c500da01a41809463288624fc08a486790ce078444c895f128716fc4a748998c821b14063806d00d6498c4a9863d0c1a43642c8909890cf07847bb89431132219a7bbc06d00d2518c49f914f12bd24fea3f85b912a522664c0849d0d8a03142a5893f12be078493189530b76226249fc4cb20ba24fa0f0c95b0d8a3ddc4a18f7503c13dde4ad86c51eed3de6283935c9eef127402e8f7588a2512a7b7c251065d354e2fe934d26a52dce7ec8d5316d92896512833b16e5249e346868f124d3d8633e86790cfe16b4b23880497930f0c871449b8a1e126a489c9131792132c5dc4c7598ea3f5a7adc6bd0ca931d67d4818702fe3e6262ed60918ea3172680cdcf0a32378a468cc011a0100467ad801111a13d6603f80851f3d357e6fc8db31b9a435c6af4f578792566a7a6cb0d1ace17046b04c898d1a32227a3c41f07d210f48eb808e9e8b18049194f418a0e126a79fc4a3094242925abcde31c0237f46fd93771b9d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170c504833715f9233e46782f30a3a1492467c37b0a3a0bf2452c51510b321641bd87a12269216635982f3226a210e26784ad1379166e2cd87a18b6a170c1bd84cf16291d8e69485bd15f512b62de8b1286170c2c256459d9b62377c4e58d8285e70bcc59b459b8b6a170c1bd830b1f022cba2c5c6b30b6a170c504833b15a9149659085bd1b6112be6f28dc4895b2d242de8df6862b170c2de8bed18ed0c2e2da85c316a10bf635985b516450bce2de8dde843314140b693f083ef11c43d040a59bd6029418e86ad062a0c2c0fb88ce842f219c2c580ca83ef17e431188670cad05060608548827b0bccb33411da3020bf2086cb1f0b86369a052c0a51bd62e948bb810d028218ac25781bb027a4fd40fb82170b36217408e8918828345dc2568219042e047432d8525043212ba08ec45108f6150c0dc846b0a0213ec9a2936f1166047445a410d814a37ac5d2810d0b3a210c0a0813d14de0edc9fa838d042e166c3b148439bd602945d2810d0b3a22f4311862b019601f41df83c1074e16641c98763114a0ca42ad824713dd1f0e5958dc48b3b188c315844708f621641ef8141027a4fd410b859b03ee2174421876283ef01ec1c983bc827b0e9c3ab94610cfe22cc452410d814a37ac09e821903ee0304ad28deb014a07dc0a0813d042e1ab42ce88050b4e19ec2bc88b3131225f40ba810c8b3b37ac05281f7028204f410b83a7076626240ab41f7827a08640fb865b0b3a47841df459d842e08641d3859d131221e490f91e10ec607f41c9805a827b1ab42d48dc10cf60c6c459813d12f907de356847b043216a42d58dc103ee19ec18d814f0f85262eac68dd092331a141db8a6f071a24ca421c38d06ed1c261c9870907811f0e1d784968ec71a1442e89328e13012424b41f78d5a07da2d2cb030866114414c86f1226a084a292c0c12b0902966f59177131602942d282190a4916966f580a5131645dc256862b0a4b0b3c257c5491eea152a256cdc10ec63e249ae447b88aa032a1c8c6230aee25544f7438b8bf2188c32a4131a6d22122052c131014a08646f5898b0d5a0b841c59469072215dc3118ad70b4e3e142d283cb89e60caa1c8d40516061c2435a88350f764c5c1958177019601f41c8859b0eae0eec1bc83cb08b6121452943cb89ea1afc34043919f26196a1c5c2e10262029410b82191bd6262c35683cb071615dc31185a71f0a11ec80c85a4871750145818709117a1ad441a87bb262e0cac256884306f20e2c1c8802f02ea12bc2928b28895f05843e184ae90871054194940f22711f0e2ff80cb21de01f43e183791232294a3e1c41307761afc2d244af90761fcc41a87d71f1e12bc17e851927a24c9c53342fd85fa367a257ca790676313a1e5cdeb02620b844c5940516061c2445e86b5106a1f5c3dd832b02c20f2c59484af0426477c6ab82951ba10f2e6f586ad09c20584a0282e113162c0c38488bd0d6a20d43eb80a5042e08641e58bef02ea2c6c3038f8508f6169c4be807b07760de43e1891905aa29a419b8cf28f873e3c60087c3066e299a3e1d3d1066631321e5c8bd0e125014065807d0ab62c6c0bd8607003a49247c283cb0775156e00c80cb10f2210a256d317040e006217ec5c3163904c66f580a50432115406581a1088e1144219898b0e12501435682f105c22fbc0988177065504c6270832b02c2299458186b510761fcc58d855b02623174291851d1a2504c635a88330f8620d43dd8a532b12117489882fd095612b4098911f0eb9156e7c78c010ab63e040e08a76980336746a78da71b563d5c6b64b1b96061ad441990f1106a1eec3788c0118ba0ccc7c78c13052a3e4223dc3a708f61692384c8bd0531149689884af9636170c6c440a59bd61ab449c931705c2262c45e8299014a50145818589056a0c6c0a8814f027a050435a83bf078230e441a8833074e0de4303862b0f761f0c06580cd0e124b1422d847b095e50ec5948f8f1b4a14942ff85030722106449b80e503fa40bc7a894ab161e1ed4566452586f20e5402c84851ada149458747099e263ccc76d8f2b1c5a3cb40da82970e110a6614c8c4b0b86099e1338d7a98972c3c2668b10987324e42d4865b0af60ca443c95e8814b37ac22a86ad014a16aca69862b18960c6a052c2e1014930066009458814b37ac22386ad12720ebc1d98455117a0c4c18d813d0282053c065862b0b5219bc4be8c390ca621e40fe805b19a6029261ccc3905510a66aba84cb099e0a6261cc8e7048653240fe805a93170ea40a28f7b2a9a48f4a31847508e2262c9348547042e267c03d8c39077a04847454f93865221e489b47638d5a45dc3b1831a9f23347c8c08d149f171af432e4b038d123e2a56ecadd06662c0a7c7caf50b86341a7c6cb030b8634c27c5c68d165336dc2e18b289f131b042ae86549f0f09fc78882809f0b3d6c35e865725de3e0e09a91969f031a2428c91349eff1b0432b4deba81237aa705c2e11c1650aa08bc51d022d37ae6f58f7d8b7e3da635987779ed21dda7bdc145247a0ea433d954d24d214dc10c80cb10c201f464d49f193e23dde43085669eeb13fc2b385610a66218279bc38d131112be356845b0cf619fc934831b072e04ac2574c1ba1b6306a6f5cf37281237aa7b4c33326153d2e10b92689e6f31ec19994091a593b7e0b081731586) (q (ReplayFast.packedGroup 6 0x5b425a86b3021a18040fb8135176e029443c897707be05ac192864102fa0954052832b065a3d8413583a7113a00c485e90bf02763f1214cc9c51bea086a0fbcde506e605b66f2930f08a210cc6f2810d02da136c43c85a505e60294668830b10b2146446781f70b3626f414c44db88a205b422a8433021a379426d87630b4a193a3b1cde50c0248ec3add61b1f0d1696052844d258219e465988a50dad136e6f286010cad0a662cd8b2c82db02942288de5021a05b409a88790ca24a8c28285a50532136c4108dc102e9169635583a91bbd136e1ef91770d660294192845108ea05ac28983af0766150c85e8f6d20ca409485990c1046a136c2c28b2c82db37948bb8455021a1d6c303862b01961d8c0fb850502da14542d2476388aa3794086875b0c56032c3b1860102d644bc7c3820104de01540cb476388aa3794086875b0c56032c2288601014a09fc4e287630532050c53747638d6602941928de5021a180413f89c520761d6c1ef84550c56032c303917708a21acc0528325021a05ac2898c890b4a1ad462e88330ec643c4831901f1b56136c59a475b8c82180422880a50d660c943d08f7f18721d6c100826f2c351e8612a80a504fe27142d5903b07520ebc1d98a2d0f691d8e0528c890ec61ad42c2883506661f5c5f788d115151d8e0528c890d6a20cc8788da52ab1196e1d983170b5504366f2810d018211544e54369814a0a6435583a906d113f61df83c1074e0e52259c177042e13e433f92ae842f05dc27d42138a721592086cde5021a4c3c8bb855a82eb09a4194411d805600744938895048605d4065410d814a085c6448de50c02043418588231606233c25988b105e5043610b8de50c0202943598763064a04342288f4529ca48b422588bd10f206ec6c5815d198201ec73b8129258e0eda086cde50c02043443c80cb0c56090c32d827f0502111c9ea410d842e1d8c3d08de5014a322435982990d6a20cc87883250426201430394590a2a047498b810d2b9a13f43e1480584aa190423a865b075e0ecc3dad0c3214242cc7b6828f1cfd1e8650783371f190476a2c8515100a0472109c2170ec6029414c821308ea0e9c05286b3064a29943d081b91af1084e6f28135014a322414c86b5106643c4303874f0f6a084c08694590a4614543e18805a62e13f60bb899309f91ed60528c8905321ad441990f1106a1eec5328be528b23e3c08e95450a06221c3da89fc8f431e846e0832a8f43271491491d28ec74c3c6f242179bca085c960864f8c0221e448786568b4319cc7b04475900a1e042d542179bca180405286b3042e0c9423a8cd10616208c259c763014a0dec35a883321e21dcc25985bd0b6a1e8457444b38ec62adc2e18a5288eb0ea42d08b79028611d442d84bf003e04a425945a18c0221e4065862b0b41144e1d48b790cfe144a2d0cfa30b5615ec4e28f868a27050c95784be842f180416494391e8a44e46e2821715c22de428994fe8a4b03042d083590372193a17ec2fd0a49193e32786d895172a2c67d4267aaea099a659c68b196537ae22f93d89bd3364c75983bc8ec71d8c421c5b50b862bf23d0c3412a8a18542c796190c210dee3d086b310860bce1bd82f29bcb27e4449801913f1106e1d383b682db11ec0b6841b1959047628e811c9bbf1944a8585a696f31aac1d4924095c31aac29e81431ce1292e02a802e93fb02944fe85c314952aa6b1c885a94df0a6435583a928c616b24fccddf16e6170c4fc833b15510da65378f6116f20da41ca47b5814a1ed42e1833b18111ed65628ae915c20df43da4ddf86722dcc19e951e910f02944438caa99671a343478cb29b8b48ec53cca7904fd32d630192c2956332d45584daba8b2317419995d315f136966d294591f220d04ab08cbe9b3b039c9ea4d8393124d5a6b6c1751dd1356e19d8ad29aaf197c7b592e097df0bb4a834a25944a2fbc19e8a3e9a9f0cec4ff4d138caa0ebc2d54cd3a8762cb2651cab906722b4a626cad30676281a625c1bb0a8930e60288055033d304e19d8a9a980318b4a0e4bef867228925f6cbd515b12c5e58b8b3a974b032406082d296830a7c597c0ed05a52cae56c833b14152ca60618458964743ac2e28a2d945a312a58ec4cf0996353a58dc253053a53aa587caf906662b42585c5bd1ab52c0e5878b03099a2c2a587c4cf099636a42de8b1e961735f42de8b10960735c42de8b0e94d7563c0654139827234142658cf4938327045354a79a7aa0a0253bc5171bd1293614f901292bf113c065449b8a0e1a14091849b0ace51bc7b5819e92330ccc9ad48778c4a50723f7d36f1e6e4d1216ac5b50b860bf45858b4b165e15b465140a5814a502453b87631bd60b544498b1a8ab724643b18a4d1d250b5617080a5281237ac16a86a927f2507427683e10a2a0b3c23d890f0ab601f443b82f30ec6257c3f785bd156d1fbe5a08a0716261a2c0e087ee92bf1a141e083bf06d20e4c93a84b90962257c809948490ef37ac16a86a907c24fe427682cf014a11ec2ad8a7885ab0b84052830b14ee0bcc58185bd163a21dc6d8876528d20b546e54877814a21da58ec0a5281229dc3b18b1b960629362de8a4c96070294a048a771d3e1d8a53cd409123129de05294090b6a170c534cafd14a70ccc56a49cb8c0221e432e49bd8b7a372a48cc6b30b6a) (ReplayFast.packedGroup 6 0x16aa5adc5c30b7e2d6a6b5cdb51b9e37ec86b8d60831306248ba4d5f913e0efa6a3c5c115453516060854499f72ca4a124cd3941a2c340448ac096774b6c0ab4b319ac2373c1e48dfa964b2cc45928ac31675160688d8580999f18cc0654cc9961a17046b34cc596aa17047044c819632361c2e08d9685b3014416c4a2b8c0228aa63cc5f927912a3e5e18bd109922fa251bc2c11eed1a6e5478d5c8d2f28dc6c342ff89420bfa10fc21f196e1a5c667421f8d321a6c6dd41e3843e27140f1851a98df28b459e8b2709922c62547c4c91aa929f65478a73099229f231cc0c90c7131766c0837d1ab9313e34986911b612b865708d6694cf2f0c6a6808914e5088e533822292b70e4c4ad40698be201a42f94c3b8f42013c2af4c1388f217c25f7c3b309852ebe2fd90fc9657188c2bb962e94c7298c5d18a6316552e2630393f696d7143491b4b619eca532a59ac1730a0a11dc1ec84fa953f2cd46c68a9e96a7163c2c6908a86ef19dc33a83769687030c31e4b359b3236446ca4b2b866e289a58bd56f04fd20164028e0694c70cf45314b0397fa0cf45514805900a16e42df8df695df47746e843d587aa4aa2570c37d1b2d185e6b5861718f2145c6e143438c920d0a55ec6790cfe47421b7c36f09852ade22f86e88a6f14dc4334ab19562163c2c890b8956341fc2c690889553131406285f09537474c1ac4a8b81a2466212fd04f1f66097c8374a7587f20f72537c0d703950d1e33d867715510d0e1a38dad1bde148c1a143479b460d1c1a14a67854e1b52529c665091128ae43c937b019528666a384cd1a891c263848c3b099a30fa465ca15131112b646584ac942b0b9c1238328941f145c26e49fd982e0ce45ca49cb866630fa4e0c247124d26f602a91ea93330ccc4fd4991866628ea4bccfb712f1250e19b914892330cdc4fd48c9a9b2264432c48b5919222d41034907a7de56440f88b6091a30cdc1998a2a8a83150406548cfaa5230723e4c0cf0f9111fe288847e917b1a346404887819e241a055c42301551a3e06f868e8b4b037c2d2485b8056285242bc0811eb1179e28285e6904701848c247e1851e395a3e4c03f10ad06be0d787e08e2700dc38947c381ba46ba0a3c1a9028d02ae0d480aa8f6b037472a47a18bfa55ea347c421252d16960d492868b43270426784cd14cd166e02b8394895f4abc39944ad9e5e33c216fca752c0d067648c94c126b5016e02d80a50d6606742568ab10b36169470187a1095e4c2c2ce850b0f6a28742b3898108a614541ac868f0f86132c22e82df261a1f242b687d9072e357c2d093148d1f0ea428985a10cc721fc194459b80b63da4256c19d00b6029435985bf0b8a12bc2858ae91c062d0c985868f06662bec2cd8b210b3a2af4265930d0ace212c4c084ad0a2a58dc5a4459d904656da2cdc5c50b7e457433192b3143a260455e8b2d16922c2428a845f07924cca23acc510666341a1b9d54f1881067602d819d0b4a221c0cec05b0d66380c02d86b3033a11d42e184af0f4215b4985859b06e61ed416f845b08ba117c5928b31247a14140b9943b143605340cd89231935166e359805b033a11d4257930b0f4215b42e1885b05ea166c22d82de88eb067402d8de1095e31ec00c83331a5a22f423a87c321d23b7c41a87bb0fae49943da9589021e50ec9918dcd0a2e357a0cec05b0d6616fc2e284af00322cdc985833315f622f4590859d28f220d441d87bb0fae1fcc4678abd08ba44c4ac48379021e067466948cfacb641745848943165922f6289893e833b145c0ce88a3161122c642e82f4914b45449b8925d27a1222668f833318d5221e2e285bf014a2ba242dd15d095d21663058c328bbf0e5c2ef421981820862411c1230cbe20861da8bae900b37fc2da8e0485b309d416c47c3964a170c6d947b596d636121b9c373162e133c2e18d8486e70dcc6f047a180b637e42e18b528c9f193c2dc91f68ec70cec50c4709899e132c627464f941616f454d45a5814a33242e18aee8b3b2c842668b368b372cec2668b248ab7304c51444db8d664c2a257c05b0d6612bc2df8b88895f016c66285c3165512b635286d70a7218d443044759bc213346d9441baa4e0cec8fc43738b862cea17ec5bf14c10bce637914914b504361998c5680b704346f2860106e2016a16ac4510fd5016e6f2930f0ab604346f2860100b61a145db87ea80b7016c0868de505aa0bcc0ba867f05ce1c2410042f39bca0b54165805b021a1a1430082f30e9e21e48c482fd01420a0c12383730922106c4c4437390ba125c1c68369913a35b401742fd821a016c1c9807b07810bce6f2860100b6195216acde50c02016c32e42998b5616a41d7899880b711440868de5261e1fac6f2810d014a1acc19282d50586194423a8299074e0ebc1d98dc1065205d4135824700b621744d0405b824a016a16ac455088e180453c824705aa0804025805502bd0b563008447050a1b7c96d815e83ef2274957413b892a22244c4410d9bca043409d844703ee04d4ad6416daac212ba09dc16d027607dc6f28879026a02940868601176e05ac1bd82f32582113432a897719660bf433c832d0c0e1ad436b826b106a065c28a87bb021e0b542ce958909590bce09d8de50c0205b48f841f786e6379209dc16d021a37940fb81350276224c1b4413b9bca))) (q (ReplayFast.packedGroup 6 0x3ecc019807f20660334a8686f3037e421c21881a90fe906fe06680ed01d6039c7d990331ed241f47ae80332a1a06fc37a870120e23ddc8108181110e022c351906f04aa26f47f14f778de603b483880eb1eba017c0738fb300fe40cc7b6842f085641fc8408449282506fe37d87670dea1c0437b9071051e3d7402f8bfb209e4db49ac875104c63f8c1f5817d03020ae48409021037e03f49d889870862421a7b6c7c320f53da61d7907f085e03b4838828f01d63d740738fb3006601fc0668f69046e23827b4d0331ecf069c83d42b78f5a1cdc06c855503960adca004f638d06242a6a9c95f2655323e0b98d52910b22146474d37834e1fd2642c24704a2174a5fbcbf71a6d220e121828087ab4cf412593e7219e0f5433c832d0dae13144414a798bfa092c9f3812f219e53845a184c514f1294e44f82068f83161c3e08a5297ef32141ac8e0305920ce45fb4f618d26182cae14f5f8d321a4466e4a4f949e044c6574f5986762a5a7abca97067631f26b2c51d287a30ca5f9c4f107b50c7e18f8c7c887f190c21f459789b2150a1d0d295074242d42cb907c977b35946b3952d1ad1126624c8b74970b40c45de8b852b622dd25decb47170a2fca549ca9317793d562328523257529f651289de8b43168453e469b8d3635327a3c0d700f13cfe79f8237045e41ca79fcf67045a3d7a483c9072b2230740f78b9a90fb1b041418285053a52f224dc6850a1e3cfc24d887c9e7f1a14287937c9ba717e45db44e189c21ab46b64db78c2e15c40b64aef9ba632f41058b3282db2bbc0b68db68f431d8c3d04f37a6a619f410744b78ada43ec05487db0f52190ca9941f183e22bc2258c4b70962446a797d16104f6442a134c5770be209a40fe45f787da443c2fb4111906a20cc3eb90f102213ba620f83e710813b7e25c938089531c7c3c884a9085a3d54a474e9f807201cc97280d720692bbe0b68aee9ce339c48544e9387f22cfa738cf3f201e127c8054e578192030416b4e5585ca4502703d07f085a421a5abcb3116ad37e62b9901c9a8f257c20c44dd86f2137254cca9918fe044c6c4430d861a380a513cd47141912665e18113144d049e09383930931256e093895a9bef568c2444131826230ca6fad38b18e534de69b8333190937be9068cfe9a7f34fc1998c8e932b31cca468c48856b35a41be8d9a841b1aa415a4141a6961754106899502822c760dc801a94332c7450c4c138bf2304a186c145061a48f26f2d5b720ba0bd41c6867b13bd2aee02d82fd0a22374455d809d1d0e04d4a374abb95763742101d30b06722afa0eec20303b207726e8c5711ef936b68f18b38964b17ec28894ff1b5912061be84812a0915c6592930f00b62c942b882fd0d6604f47018a250aee092c4ef89270a0a05cc3874b258ab615c617e8dd105fa016c59285c30b7e1acc2b8930a823705bc08d81989bbf457417e4dd18a224444339844d127d3716512899c8ec71d8c7434dbb83b24bea6d9ce2d1062393a04cc121013136b61eb8a1a964b14449be8673065605ac4b14a25805a544a2c5ca2511e9156e0fe813c87234f344e28b7085fb0e442ad82fc8723156c02d83910b15026e125809b0abd2af6125885328dd289612889268ab725b42df85c300b628946d68a1d0ab6282c125933d219e0cb40b08dd5157a2c922adc5b50b7e156a512c5bf144a25b455dc44700b6170c1c58aba9b5b0b241258e8701370f5404d89269b5715dc31793cd07522714a9c4da58c0614243618cd78ce64cf246ec8dd19ad28863c2924a8223460408893ec94170f5c097496d92da0ccc4b6805b069e1b2e19b86ca92db282c19d85c3158e170c2da805b119e1acc985896d03f9282e02d88cf0b6a16fc2e189fb0672282c510839114b928865108d9d8c4650e40fe4a2194420b2425a8d9d1d0d344e1e193ec9287082c63b48cf9a26250c09e8d13119d12261be8488926715dc4994d13827a016c4f785b50836137c17e4ca389b244aa543ca87067631aa45ec49d11790f562be83d482b7056c8f342798d8209e25ecc0df17b104f609e82c58d66016c162887382f2380a162c0670c4a17e416286550daa494433c887306551e8612590cf137504f609e805b15ae1acc09e805b2742092c3d082c9058e0084701857703aa277c4fb8bf182ee0cb25adc2e12c612b5e3b193a093bf0f6c107421996b6086218ac685062925b6a1c862315a91d8e12589df06590c562fe896c827b029409e8314843337fc2e28b48827b04f43b18bf10b86016c56b86230bf235b432b833d067208644fd4ad78d662b5a5f8c6b317e22dcc65183390fd64c2a651cb7302fa2fc41a78ca329ee0ce4620811718a1328e359805b16562b5a5f8c6b300b6149c56bc33926151d8e02d8957157e188c56b8fbd0bf22cac1c58d6d0a4e0f0c4e286570866344c10c9345122645ac41a8b730ec61e941be83ee957f2afc55c85c517e10c5618a8ca3157716d455d42198432219a6d1ca99067631fa077c45300fa03ba55dcabb06722b526cccd450035365606a8f468223181c08849a188d2268260dc2d31eea306a6c8c50f2ba9047e128811e9b1b065c13583589103227497a42ff8eea0bfa3b1c7631101361629c80ca8bd317a459c4d798372032a293c5f90c465392114c527046a08a47b14d6d8c463ef456b89c52256) (q (ReplayFast.packedGroup 6 0x30408282e1029503c60048263209e016444e40ef89b210fa045c0090cfa19e433f8ed104b603ba001c009037e420c24e800320fa022c7ae92e50de61be437e87910e3e1cf43db8bb120fe12e48428ffd12f641ec81081b1021203c4819443f939a4202078c555274e3ba40be89872101022e001907d093a06fc84180cd01d2038c04590711f6640cc83f807f07da12e48428ffd0aaa01840d284490fc23f8c844804901e21c0c38291b30f9e1cf44bd84d10ea6408423e817d296503c60048679037e420c768920b259605f40c0825504b640849ee906e8117000c83e80e31f6600fc0df908307da12745d887930f3e1c042944003893a06fc84180030172108420f907f210212e48428ffd01160d94004804d1139022e045903281df559c837408b9eba06fc841855501161bcc37c871f0e7a20ac4bd93a701e23c2c810408b9eba2d8c7a38fb301ca2f4a001d03320f6022c7ae80e906a642140458f5d01d241c41a8828d034e000c7d981bf2106155403f8a8b01de2522045c1a700063ecc03f8009037e420c066805f006642142aa950d0de61be43fa873d0526266c1939020800706fc84180cd01c603947ae907120660d440d3908523ca0e64001808a873315541cc42b7a0f6022e02f81a70f860ada004c0091eba022c7d99033037e420c072907117a6192461486fb0ece10fa432c41f2101022e04590328bef3b44361408b80123d740199085011606fc84185552a1a1bd437c86fd0e021cf43db899b2042219483e888707ca0fa42fb4887837e420c06680c112e2023421e8fe3083e221a432c0091eba4214019950d0dfa1edc37a8701037e420c2aa808b01820fb49058ee912e226f2309cddb1fc50026842808b037e420c06680c101c63ecc8198555001241f41f6861302fa061c0c08fe32042376c37187afa102136420f8a211399184e0718fb3037e420c004907d07da42148198555019a482c38287070e7a1edc21e80b913c9002600481c9876241fa004c0e31f6601fc81980e920e2421404581bf21060334309907d00120f941f4908106ce50845f984d9204206040d181c910ca05947f1873581f2292a0e4c42100ca155439a87310e561edc05e8737188a0ac40e44009837e420c210903301c63ecc842808b0d1e1ec43d791b90f3e1c044b88fe30a5200241cd84a3149705347fe452981c63ecc81989711fc60334060808d0a5205f43f1c18109b2191e37190208c2740cc0718fb3037e420c1f6868f0f6246e43c588a10b5e3ff40a68fe28c1f40842fbcff5210114a606680c112e2023461089bc84c3038c0728f5d20e230a4071903301ca41c437d876704c22f4c21fc83920f509860729071037e192484140b7884a10fa045c1bf2106421c04585532065022e84380b720fe292c7d9903300fe01940df9083084603340d4808b17b246ec7b48f5d01d21924838408b81163d740748528811717dc0df9083084603340198f690e061ec421e83e507d20fb4840907d06ce24ac83782610316022a2fbc1bf2106108c06690890c8e41c40748f5d0bee42041f4860f087917de844864720e203a47ae903300ca06fc8418c630bee20fc307cf690f6117de3239071206606a40748f5d037e420c21180cd0c1e184c2fb907d1ed21ec43f1843d0a560f947bec4d928413da637b8b6298c73d74819807f037e420c0a386f316c5191e03f8065037e420c147864717b240ca525d08701ca41c40df908308463fa481980e31eba06fc84180cd1bd20394294cf8920e102de0df9083210e108c7be8f7f21020db405b8fb301c603947ae9071051e0a24631908920de1ec449586f7012a1004314907d17f6055205bd087037e420c21180b70e061c1c37b87b718c641c40748f68816f421c7be8f7f21020db405b8f5d01d241c4819828f05124224837892b0bd60f94894935912e2140c8278fe3218a076452540b79efe420405b81bf2106108c0668ed120662d8c37986f90dfa1f7c39e87b7087a11041f2912b09b214a4295849d0c2626e484492c5210a13cc38b818120413dfe0df908308463dfc3d886f71f1241c407280e91ed23eca7c4c28d20f53e161d88f5c9eff06fc84180cd087a0fa47d980e51fd241c27bec1bf2106421c2118b391f66038c07290711fd23d7481981bf210603346f4c05f0f621eb437b8147000601ca631c1bf1fd2420a59cd03300fe06fc84190870846318c59c814698c706fc84180cd0de61eb421e83ed20fa0ec46318f5c9673017c03e8f5c937b3f8c443cddb210111260c3919b25bd06fe07680e701d641c47d98f5d037e08dc59c41bfa0663d9c37c873d2066039c7d980ed20e203340df8fe3030e3dda11fc35120f506fe37a8701037e42240758f5d01ce3ecc81980ed20e203344de823f08920f944434ddb82fa060481080fd292d221e37a87010dee3d7402f83bd1bd244242f5906f1bb6221c703818109e240827b6c98720411126728935904aa096c827862920dd08fe1b686f3238e06fc84480eb01ce3ecc0769071089237a449585d120de0a2412d823e937b1bd438080e71f6603b483890811eda41fc1d7907d07d64b8c9ac825504b6413c4de906e9edb1bcc0758f5d00be039c7d9807f206603b483884271ed93dee2a890869eef48d483d41bf837e42127b4cb631eb906fe0769071051e03ac7ae805f01ce) (ReplayFast.packedGroup 6 0x5341e04443a10642142aa80df09a60e04221902101fa06e44c387af02f5110e2698443210642142aa899b1f66058406f946d09623d7483d835120e255941964443a106134c1c084b11eba42142aa80df01e23b4439d87390e7e46e48d987010f6e228421e844320fe109432090890c9241c477181b9174a408412a897b259612747d992c71c6d134e0d29083210a05f44f287390e5a1c049058fb3031e4e7481044b1825611e6037815c889305f41c04415850e032a203ce3317610fee06f855309521cdc3a9438180020f941f683538db63eca1a1cbd32a2a3d4a158c28705620b5c83842e38dee47ea14cd4b3204107a620483f71f66041484041b18e4a21ba09dc14d1eb903fe2aa903281e34214078908308fa000409180ff25324f1c36d8fb302760e944c481e90fa21be45b18f5d07624d148198555036107a624e8ed109a2134c2a788cf0962421a09dd0830002048c94c86db1f6603549e38469210a11f483f83bf084205348198ffd247a15547018de70c821f3c09d40ff82464214078908308fa000407f907f076e0efc210838f25fa05347d990331ffa03542aa84a31bce369c58f87cf0b8204ee3d8844081ff1aec091908501e2420c07f907d07824d14819855502760e9c4c481b10a1a1de433b823f2252158c2fd8b71115e10742a181e9237a421c1a19070847f105492b86e683634b6c89589dd1aba25b46ac413b9372380c84088f907ce2c1c5858d5c81ff048c078908300020e3c2478491071a4bf41d88fb3075a3d745b186f90fa204ec842847d1da20b8c5b090870a9e135c4b68a8681e306c483e80ff21020d7c078847d0002421409186db1f6600fc1f583830f0e1e3c3c886fd16c63d741d9814d20fe38d47fe41d387663d7207fd08501e2000422c81b108fa4d141ed90f507be44ac016802b00420d6c249907f1122074c24e84a301fe3ff20e9c1951f6641fc11290330e82421c4c381bb20423ff40c092dc836303c400083af210a41fc1da81b122123acc22c81d3044a3d940bb84a6844b19042e8907f0002032c23c828721122ac421789a883a7000424e84a3093e3ff484381bb2526152423c941c83630ed47ae80f100020ebc83f90850922123c23e90810362074c8438459044a08fc24e826191f6150a11fced110de1e6c37e8c2901dd074e1b08741206506c60788001075e124422c8ed10362193436141b18d7616ac558805b17ed03c60e9907f036241f43ce93450cee11a435c83b31eba03c4891823f210d03c601c867708d219fc33d83e508fa3ff4819950d01e21bd41fd878921020d7c1c1423f8dae185c55d816c83a742141f2847d20660e3c83e879d268a0d742348741210e15140d081b9037640847fe80f9094604cc39087290f121f4c1c08abb09a506fe4bd90208363101c9614105a4562d8a07fd0330e82312c84340f1a10a14341f2847d1da200e4a8686f30dea1c7c3c48027070641fc00a835f2c9220ac8408299094255c42f59087279a150a077d2a320e1038e06a9597011903361f6877c80070fa421e4001800209847d940018002421c81981a9037e420c2a98423019a038c21e87b30e7a071c0778fe32066000c060817d0302191a071c1bf21060fb4071907c81df06fc8418001210e40cc2a98423019a00ec0c3803d20fa038c375808c81c7000c0df908307ca0fa4004d4212101001e8f192ca800713640018007204200247d9808b830240ca004c0010012136400384a72042000c0be903302fe3f8c07f8e36800f06fc8418001210e108c004907b064e06d483780071f66038c0728f5d20e240cc617855306a21cf45374007801241ec193906f0002421c0da81bf2106108c066800720e203a47ae805f1ed246a2003d07b0002421c0da81bf210603348198553000e4962001d033000641ea01ec3ed0dd6482a001c001210e06a40df90830aa6000c7d980cd038e001e0009087035206fc841855300fe108c06687370e7e1f7c3db852b107e10f436286c70c820fa48449313210217ac1498b390fea019483f4003837e420c0009087019a038c0728f5d20e240cc02f855320f60d4c1a8828d0b4a1cdc0e98565129900060df908320663d9c000907d00fa3d7474f80390dea1c04001920b0079000e000907d037e01f47ae8e9f0df21cf400190331ece03340458fb301ca41c40038d450a9a08fc0e5400781163ecc81980ef204205fc7f1800901fe000400393451c6d03be000907d037e01f47ae8e9f0de61e14003800921060304084817b130e03ba045c00120fa06fc03e8f5d1d3e1bcc3c280072066002484180c1030206c48109081021205ec26c89cc800f000483e90331ece06fc84180cd02fa001c0be800120fa40cc7b381bf21063d7401c905b007b15d47d980e5047e41c2003c0e901c641c47d9920b0e0a1cf47bb4001a10a04147ae80e31f6603a4838800920663d9c0df9083019a03042aa803d030206c481090810116107c6ca83270002001c408906e807b04147ae80e31f6640cc7b381bf2106279439f87b701e200f41b2836720fe42041f4868e81e306fc84190331ece279439c87010aaa04147ae80e31f6603a483880cd25220234078843f87d20d9c840403d81c63ecc00486790cfe3b4401e803b209e3f8c07f8a88820b01bc082815c8363061c309414b91aa4082082c0090006)))) (q (q (ReplayFast.packedGroup 6 0x153476888a1073e0e6c43790830b1202e42179081211240cc3a992910e761ce412a91b30e0206f44bd808d20e240841f2825b1fc241ba001ced1000600147498010811f2d8c06792ac802340cc84280ff20fa000c002808f00021164099815d20fe05f41de86bb029a3ff42518011253612fc26186a7134e4b74810401181e205347fe81a520fe128c02480ff20fa0d7403281331f66034401f807f011e00140018ed118de04dc0c5840b01f240844d98191002203ba0c5c1cd03da0804827415d82fa0ecc89590851eba141462a90872826066a09bc709132904ce0998002811f00140018001011e0ff436d408f8006001407f907d1f6604dc7ae83b3029a421483f8ffd094640cc068815d209e161404784470d76233c0c58a96811f413c2c2835d1f6600fc000845907ca0e143c3878b0f221c0c9c2839f011e42242c492f304bd057609b8f5d01e2000c1d9907f210a05347fe84a300923b440ae81b1037e2c8c35d8dbf0b8236d20dfc6bb18dd06c69e39463061a380ca69834712f1057600181371eba0ecc83f908501e205347fe84a301fe41f41ae80050c82111c35d815d18de4a6c25f84c30d4e269c810897b0e4e1ca43b3879b270a4224328907b20e220e4819415d800604dc7ae83b320fe42140a68ffd094640cc0d890710ca2057432d8ab1210e12fc72341b1826e3d740a68ffd20663ecc0688003076642140ae8011834a41fc25190871c0e12a42a880110e6e0ab40e5415d826e3d7481980030d760ecc83f908501e205347fe84a31f6600140ae9499044a0dec5fb81b90b6e40840c08a9682bb111c66083dc826f3ecc00180ff20fa05740d894d7026d06c607e902116c61bcc38f80fb1ffa25ec24e802b0f2201bc001800501fe41f45e98f530362111c328865307ba4224134875d137241fa0d8c00301e2000422c83e51ca209543cc415d80de03c40ae94c51ea5057600180ff20fa03c4a6281379f662d8c37a87010002413c2c2813707ca111c728935904aa097c5c19070826f116446786410b9d001600180051f6604ce027840d032a17da085c0fb1c6d0016002814d01fe0ef47ae907d21020d7c00187c916c6033c1f586f31ca251443c282550b0a413c02a91eb206641bc0c0825b021640848389089036e0a844164005a10203fc83e9085000a013c02480551f663d748278f530b0a414a002cffd00060014251907f07660572002cffd210203fc83e8003026e0ecc83f886f0f261e5c380911d12f64084002817d031e40cc7d9803f01a25202002c003076641fc4378797223a25ec81080ff20fa40cc0d28133000a06c41f283eb25b63eca0d8c86f0f2e1f443c9878901fe41f41af8dc7070a136417e86e309aa06e47bd41379ffa420407f907d01e23d7401c813700ee1bcc38f897b053101de7ae807716c62f4c7a991bd1f6504de07f907d007205f43e48fb3031e40cc81089532a1903fe00180f100ae0ed41d790851eba41fc07f8ffd094604dc840810510de3ecc3cb8aaf223a063c0df41379eba41fc8428ffd094607a409b40ff8006015c07880ff07ee04de1b3839481ff00040019033075e41fc1da8f5d210a420409b81b7036205f40c780ff1f66421c5b181050de6127406585450a921e149c08c0109b230841f28458836306dc5578fb3020a127424f9381210e08342a44137a10203c40019033075e41fc1da8f5d210a408409b8aaf1f6604140c0849d093e168484385d716c104de0008003206640840d183af20fe420421383b51eba035c842817d01fe421c0dd80cb050e1e5424e8b610a8a141460284fa81ff127c0d887168007420c84280ff000500f61f48fb2800700f483e9085210640cc06f80030762053483f8ffd0946108430d81a5050e02ac39b87ad28da31147f4834f0c8252f483840ab8f221c7c1cd80150265000e841903301be02ac843803d20fa42147ae813703f63ecc5b181b302ba1bf40dd87b71bb6420420f800283f7037c00086db07ca10048408085083e10f43d886f700f2408c82791bd056e41c209bcf5d210640cc0559087007a41f40be81b31f6604dc0ae41b381be00cc5b186f50df21c0439e808d2746266c1f2860e826f05f47ae80ab210e4214841818f2042068c4f2873b0e721bdc396950d000a059426c9123077d02ae84290830a9e108c055817d026e3ff40a68f5d01b640cc0d4871725161cec39f86f70f6e2d8c811843d1f66413c1f282d917a504de055817d210642140d984a105623d7409b871f026640cc00281fa856302ac0be9083007a41f41d8907f07f640ca055c0ab206504de25080db0846153c37987ad0f9601e422085c509a902ae841803d20fa02ac8428ffd0942153c28a815d076241fc25f84a9163e1f2c26a87ad0b8a20fa055c1a92106037c21190850a9e00f483e8001029a3d7402f80ab107e10f432083e525fa3ecc03f803316c60e64379834f0562051a055c1a901be1ec43d98de90dee1cf45b18079204629bc7d982ad209e46f4838403da10a420c22190870a9e108c819803d1ffa05347ae92e518aa1bf40be87b70702210201ec1a901be108c2a784a1089202ac01e902101f23a148ec872902fa1edc1c0843c807b00f41c0843d0f62208c83d91b3068a04da01ec17d031e00f47d9444981be1f943f487b30e7e10f42248752888740cc1bc84431ffa) (q (ReplayFast.packedGroup 6 0x1400184450db63ecc37c873d00223ff42a690331336408402484b91dbe0eb43568312809300447fe800301f606dc8b685608023002483e800500061534000804901fa40840458f5d0072004484180770df21cf422286db2066266c7d9401181163d7402480fd2042009c83f800920fa3b4400892e5084a1bcc844871f258e12744bd408b809203f48108009005600a4013907f20fa42140028ed12066022c841838101be03e496383ad211216245028643016e413c3d880450b0a46cc3c58801071225ec26585c681f3012404580032066420c06f80fd204206ac842854d093a26d44bd408b804e015e1d9907e809304ac013907f000a000c23c8f5d009204a41d9839c807f38dc7d9403d80725432013c009210a0014001854d007a11f428384930202009c7fe84a31bce1f2c3c8871f095221bc4bd90871eda4202013c003007a00249a2847d20fa00142a680011baa40cc810814d1eba00e406b80730dea1be43c4873d004e266c1f28352807b001401e8fb3007e042c7fe403f807e0004002803d1f6645f430180030a124214004907d094611148418413080e408407e89870ac900f601f8003007a1114841403fa10a002483e800500021b6c7d9805721020fac01f8ffd029a3d743e48b63020a1bcc24f8785210e308481981bb0fc500fe02b9081084e000400286db1f66002483e83eb007e0d7484280030a9a128c94a87930f2e1e243e8838505fa135202bc001000a1b6c7d98397210a000c2a6808b1ffa128c02b8e07206603e49d2902081f332344cd408ba10a002483e8005029a3d745b186f30f2222b484386b101f1015e0029085001241f4001854d09464a543cb911d0fa225ec26a9021119e03f4a62403da10a002483e800500061534210838101aa004421e8f5d0f6205348dc88a11ff9002600180570a1213fc045907f001200140008057081e3ecc00190850a9a109c1b0803d1eba05347fe84a320660e6c0d280d10f2e105c88e873d1d1e51b419f907a807b109c002800100ae103c7d9908500062d8c08286fd093e1edc843803d0aba420a02bd085000a0004045907f00ca03fc8418aaf1f6601fc02b9081084e05747ae8b63019e0414379849f0946421c7fe81bb2066032c1438d3720f5057607f80f1876a420a02bc0ff21060ed47ae8005155e3ecc045907f00ae42145b186f30df21c7c39e87d101e211f409480fb01fa3ff481084a312f503c68428005000615346f384d11ffa127c07d80f1210d03fe2198567000500f6001854d01b603fc01e843c81173e1404583af2105022e0ae8fb30066022c1b280030a9a2d8c37e87b7031e0f941f490812256364c0c891190362190c84441b1886615340008fe920e20a845e780ca832300042118425210e4224297853313ee0eb20c7cb630dfa1edc37c873d019e0014001854d087a108c20f9087210203c64c380f1204105760028aaf21060ec47ae80db01fe1ec437b902300f2413c8de8bd281170014001854d0002022c7d986db155e02ac84140ff800a2abc84180010db6000c2a680db027502ae1d88f5d01b604ec3d886f7068601e2045c0fb1ffa03f481083b1075e3d74841808b01fd004600280030a9a0e04972920710810016001865f015641f40028fb32066063c81081a3000605f42a6815d1eba035c00881c682bb0ecc001907f088a02ac83e835d210a01940028fb32066063c81081a30102013c0be800300023b44051815d103209d49d5910b209e41bc843804503a222b43c987350db9057612a854d1da241c406e81c70e7646e43a288ad210e3cbc885904f04e60114837903b03a249f2055c0051f6640cc0c79021034605f400180ab075e05740c5c3b51eb905762a680d7038e1cec39e86f702ba408c827415d9ed610247688e4504de3cbc838906f1c0e30ba055c0051f6640cc0c79021034602040be80030a9a420c06f81c70e761cfc37b87b702ba41fc032842124fe02ac7ae8f47204604ec22082af209e0b6483840aba106057483f84212066000c2a6817d01be02ac842415d9f0a00147d99033031e40840d180030a9a05f484180df038e1cec37b80011da2408c8278411176d04ee1f2840110ca10f2077c0cf16c606cc37c90870e7a2262002d033000a3d7400180cf02fa15345b180ef0df103fe0d58033011e2d8c1f283e90de642043958f7d1ffd0016819813b2106000c002907d01fe42140be854d076241fc21080ab949606943a984a301561cda09dc00502670ed483e4005800a03fe0689032800b0014842401185c61cea002c0051ffa004409d80f9a042000c2a68b630df21cf4078c99b206500460028ffd06f205f4001854d00023b440db9033002241fc07883e507da0fac8419081019605347ae8c5516c6421c37986f9221613c43c8873d07be071c12785e101724cb41d0849d252503c601f808f02750046819803f02fa000c2a6801107ca03c2008d033007e05f4001854d002203c6046870501df1cf47b381c680230fb41f5908301e24202002c005094641fc001803f02fa1534077808d00221c12077c03f02fa0fb484183b31eba40cc41883351fa100160018357007e05f407787970e0a0014905808d20fe420c1f283eb210244ac26c80f1204206ac15f40f182fa504c843903318aa074a077c17d00061534008c73d0ea640ca002c35d007e) (ReplayFast.packedGroup 6 0x36e0018fe301ea1f348c5927b016f05fc819403f80ee3ecc0468047013e421c84280031fc6000483f849f007e02841f283fd0802420c83e8bb129da16ba01fc09f210e421483f849f1c0e02340018fe3002e408407a80771f6605f401f907d08020ed4841854f1efa06ba04fc09f00ee3ecc20284030bed027e0018fe3002e408403b8fb3013e008402383db1eba136446a9032813f027c83e80771f66000405080a382fa40cc0018fe3210a005c81080f524f61c6405b409f80ee3ecc0008ed1277a0ffc9bc910680572274197401780ee3ecc00080db210e005c0be8987003a00ac084809f267a1f9a00bc0a32106421403b8fb301b6421c278942320fa000c7f18483008606e400080cb01c63ff4079927b0e2a1c748e387910f1e228483f912b1d320f941c180170ba20a1c127824120dd038e06d908700ee3ecc358907900ee3ecc06d90870d6240cc278942320fa028c8419085008e038c1f280ef0b161f9a077c0031fc6120c021835b06da0e0c83f878b0f621a3a071c0771f66011c84280a32106036c84390330aaa13c4081942320fa000c7f18483037200048b383db28260f7c1ad907f098e1d0c667849d0a95036e051908300ee3ecc84280031fc6153c04680db206606a407180df038e1cec8d988b91ffa06dc08180f920fa100400080cb01de0f7207cc0df0a9e06a40e3873b0e321cdc0018fe3000249ec005800d082a051a06dc0771f6605f404692db08061b9c30185f6814701dc7d980011da20ff406d84eb014605f405094c900424de41ee40a381b613cc768800100ee3ecc051908707fa421407c8cad25b62abc8198f5d18aa41f207cc0db09d6000c9b7800100ee3ecc1fe90851fc6032c07c80a129922abc9ea802120fa233c1ee848317ce29ca07cc0db1da2000403b8fb30146421c1fe908502e240cc0d480e307ba0234077c5d1050e011c8b3802f04aa09140e68e9720de08f45e5808a81c715440018fe306b60d9c1b6907d20fe120c24f874281b73b4400080771f66028c84383fd210a000c7f1942322560f6c83e907f06b63cec81940a387fa13c40dc8bf3069600842be80a30bfa25548858ccf0a8d01de84280031fc60004043803b206603440c380e3002a421c03b902109e206e488480cb20fa120c06d8ffd01e645cc946854d07ca269c4d986a71971036e27886b101b60f7c12792e1134e0af45944077a066000c7f18187002a421407a81a3016e1c6493d807720fa1ce4884872d06c5038e04680031fc6421406881a9030e154400a81c7076a1cec83e91b9115a015a066c0031fc606dc0a59032811b000c0af4015819a3d7400a80031fc6023407a9021210600ec04783e507d242041b38bf301dd03360018fe3011a03cc7fe80f5204206dc84180cd0c8619248448ee320e10336841801500063f8c1d8907f08424214819803b020210fc071408d80063f8c01d8015011a3d745b186f52316046423e883104aa023c1f280fb12fe0954043800101fe2e0c12f408d802a0ec48418015210a03340018fe3007641fc04683e5020a046438a871d0e561f4c07c9087093e153c26840f986ce000c7f18bf32842408426c80f9283d041604683e5002a03341b3847d1ced0236841907f210a03540018fe30076023438387b70d1e40ca066d08301aa000c7f1803b21020fa404687030e32046400a80031fc600ec841908521020fa40478f5d01aa023438387b7083e10f426492f903910056841907d00063f8c842920b0e061c6406a848324f6005406640fba10603540018fe30076421407d907d0906482c0668703002a0b4207dc6412106000c7f1803b01f642041f4841f01c503ee08290850c82420c0018fe3007603ec843854f084644647c240fb820a0d947c280031fc600ec5b1808f07ca44ac5f980fa820b4214320908300063f8c01d907f0842038c1f4908106ce40cc080c42100063f8c01d80e307d242041f280d50aaa31143d9873d038e266c0d4902117e6421a07dd02109b203ea07fcf5d209e41c45fd8a1281df421c81980031fc6061c2a980ee81f7000c7f1818301ea1bcc395816501f306b483d40dba93a375203bc0031fc605fc07a908500ee49ec0998f5c816f000c7f1872f24b9022e1509071009241ea03bc0031fc6068c4f2908301ae1a8c83e910909b22352024c0dd246900fe456964324f5009e24f9084800b00141d8800521063d7406d80031fc600d42a6800100e61aec37c86fd0e7a1edc013803f084a49d4065908913ee18ac02d82a120e22f4c3248b58807f00042208fe90c8641c413e9088804f15342b2801180063f8c0dd81b91ffa40cc810817f0ea500160018fe320fa420c0009085000a3ff407990330aca0694388818702fe3ecc81081b92562159a002c65f0aca40cc83e908500063f8c241815f000a1aec004ca0114e6170c53640058376000c7f18001030e05fc7d99021008e028495886b1047d000e0018005001241f40088ffd01f6009c8418381073a05347ae818f007d009e013907f001241f4002804907663d7401c807680931bd43c4802720fe002483e8005000600041d9844508a23d7436d86bb00723ecc024835b06da0e9c84083eb1ac60e12024c02720fe000c35d8445076600447fe80fb001241f40028ed1009219fc33c899d209e3d4c4678585168d0126013907f0002))) (q (ReplayFast.packedGroup 6 0x3bc1ee408b8462022a047c033011d01260d3804880eb039c03a415f8af63d2a0aec5f913d50566659821e829711cc1b741478606222a09dc0c1127d04ce5ac8571168904a6164860104964cf41738f8682330f248b291cd2a4504465ef8cc282170f5453c410595a231ac08285c118e10416082810b18da137c0858c6d24c6016c639410b82162b42082cad1020a31b4085c5b718d50416521810b020a4f94639410b820a0c8c6394105948615c4635410385c2577c96a942a8203232400040ff8586220a07dd21d0022182207cc20b000253641aa40f7819e4e6c74a40f580b63092079c65105422cba04ac095171903c65e485ee81df006c1f140e3a49a14c206ed1632c99036ea8e865481a3293c60840cd86520cb4174916c81872d7c5628aab03ea2ba205bca3116922fd40f78c7e815b58b4198401b8a0617fc9a6801b065102560f88cca8037006c1eb809509e24c5a04ac5ff012a006c1eb80ad03ca0caa056c2532bd2538a00dc5ff0a061b0c2ff85030ce2085c056932b089e21fc00d8656815b19c42818217015a113c43f801b1d5902b63388a1b012a140c2ff8dbd01ca39e204ac5ff0a0602b425986c3026a02dc142827f012a090c00d895f0cb102de05685ff0a061b0c2598853048609bc6a940ad815a17fc28184f1269d02b650593170a0617fc42340ab8dd2160c24240a393ee0752050c45f0221027e1058000811b550c18f408b81b24e1c01b836a8023004490e4077812e0a02032cc3f2cde028407b8bb9011632a403b80a3235601941648601013e09fc4e2808c80cb028c0328d7a814701dcabb808a813f027c050d44d0115027e65491ab29aa022c046c3230001022e6c080f717722c4402d85c50b7a35fc26f8d7c80ef272c67a40738a0a323a032cd7d0b6635fa030c2031849015e5138a9680874ffc3b2403f84421a94a0c402786722b6a00bc019152500560ec81da80271a2c7af40118c1a182c5a5400b86662b3a002c0c305423b72000c0012065000e02d8b468003002c00890830aa6037c00290810852000c7f1800120fa010c1af83e7087a1ec43c5859321090006013907f002200547d9800b2106154c0d480031fc600041d88f5d002602ac00b4027802200547d9800b2106154c06f81a9000a42040008361004e41f4842849f120a1e5c8dc873d0f62027c4f24027800a42041b0800b0022420c2a980df08520f9c21e87b1004e46e4482401782fa4bf2008d085000a4204042801120fa002c21481a9007e005c7ae80031fc6120c1af83b30e8241fa01fc00b00ae00fc0308f5c804f009c00540618766009c83f403f850e002c01f80031fc6000484288b91ffa032c0029081036e24040664057815a015c7ae80031fc6004483e8043001601cc37c87d1210a15449ca4057800a4204008907d06be002c0018fe3076641fc79d9084807f447437c80ad002247ec83e4011a10a004400581a900063f8c2a8818b002700d4a8691c3274d00460018fe302fa061c5578fb280170014840800b084e107c83f908300220ebc83e4011a10e0014840800b083e420c2159089210a000c7f180111eba00d4a8686f90e7a1bd43c486f3238e02e4000848306be0e0c1f283eb078e0f147d988d5204206e400d80cb02ce41bc045907102fa4e1c9ea904e80230014840800b084e41fc20f808c8017004c844907b034e42148438005210202140018fe30002002c7ae803501ae543405b86f50df20a3414987010e7a41c400d80a3002206e47d98555204209ac841817f0d463dac83e400b8026422483d908700060004068800b007e0a4c050801a80174214002908100063f8c030800b00ca3ff483f805721060ec483e848307ce01da02bc06500ad0346843800301be0374841907102ce02860dd8158807f421c009908920f6069c8428005210202140018fe3000246ec38587f50f161c0439b80a31f66011c01f817d02fe028481083e50372032c150907106a2072c2aa908307660ed483f85af20f900fe0d380052102021438587010fea1cdc0518fb323761e2c02489e520e2420c1da803f20f9028e0d380031fc6061c00a926d0092071412a9071069e06f2009d07b034e0014840808500063f8c14d801320fa028c7d9803b01a200540c580b780be02da051d07b0536069c0029081010a000c7f180a31eba017c01a80d7016f45fca8640a3802641f483d829b210a0ec483f806501e2069c0029081010a000406f8555209249fc3db809f82fa04ec97e4013a0f60a6c0d39085000a420404280031fc6120c00b8f5d0026018400580651ffa41fc03b83e7011b0ecc8414077800a42041af80031fc6010c1c187870f1a1e1438d83cd023213640be817f1baa4082009c00521020214842907b034e0a6c00b8f5d0026037c06880dd21063ecc838803f0f0e1e443ae8056807f0014840835f00063f8c2418043070e0e0c2c283e505b2413a009c005210202140d3829b002e3d741af80031fc6120c02191bb0e164c0c38c878b236e1cdc1c183e507d63ecc02392db22ce05f412a804924f641c400993ab138e41ba00bc05f01ae45fc01e401580063f8c0c38014800b023401f8005076241f2002c0a3007e01dc7d9808d008e027c8438017204242140018fe3000202841fe8401206e420c83e854f0906036c26884d7093a1acc00280b70b41) (q (ReplayFast.packedGroup 6 0x5fc7dc8fab06a2251c28c894c831701fc04280831f6a3f7c2a38fcf1f9a1b1c0c589f4822f0104282817303350106a248117013a020404280410c02243449d817f032625ac4b4893d12ce4cd428c87db0fba20344279321105e25bc49082e126a5064e0c98081010a01fc0d689a500ca4c1c1be9372835b06b44a3833311f906b6040808500fe4cd428c87db0fba1ea4406884f07e64c841be8941130620bc9a982e11249064e4a881278666240a020c117013a049c0d680410317020404289c9136e25cc0c9932922ba1e8ca87898c8083045c09381ad013a01040c5894c808301040dfc24b06590106042804112ce4ddc4b741ad810202144e1895d13ea26bc99a85190fba213c417942b1269049e08b809d0a0a025c039885b028a11dc09384fa80830204042807f263201043d191c513590316062820e83270204042807f13ea26dc4d19319266e477a0bfc9650666246a09cc091012e05ac0b7824b2742028c55441178326045a093cd9312460d9c1db406b93b601aa053c0a717d501ae48b806b261e27cc45b85c113ad047e66b8bbe822f029c941410da55e032a055c1730a0a4d3a035c33911c50106042807f01064d0c98c402b8ae20104035802b0272043455d8117192a20d4055811f172205fc5c9411f8fae2aec02d82fd0ae2047c03980a119c5047e3eb805b05fa15c40bf8073014233ca055c02b021a01ac55d857119ca05fc032402b8ae201ac55d805b05fa045c0158de5173100ae17e850f021a01ac02d8571022e00ac0558c03172d028656180a121c504362b8804100d6016c17e8117172a04340398d02821b010403585711576338426c810d027233c4256947719290436020806b0ae22aec08b8b9500b6379417e40ab85fa016c55d8de480d7062c17e805b00d62aec6f280ab05fa016c035802b0a1e1a1408b810d26fa047a086c10d04a222c41c995b6821b0cbc086867f024d047e0b08ac316dd043619782e7116102ae0358041022e02ac5bf82fd0a1e1a149be805a81570bf4035850f0d0a01042df946f021901ae0208abb0b8601ac50c8b0505fa2aec08b89570b7e16d402d824b00e6047ca3c88350f761174419868d01560b6c199832f185a301c082411f9a92137c6a5406b8b7e170c2da806b06fa047c199805b05fa01cc0bf837d035a2b946d090dd1b5105fe3468295099645c208fc11712261bb4559406b80b6045c032817f0eca0ccc41990f1162a06b408f806a835b016c26f84da82ff35c46b984df176901ae5e2806b1781047e5be95b5176902860b083c31e6d010602d85b5037e377c0bf80a1023e01041be833318850106185818b0082170c575404188ae33441998c43099e253c2e1916b153a20d441987f90f761dcc2408485008219a423184612266265ca1481cf0dc905fe17e915d023e016c2b8817f0b6a16fc69c8b2b1a8105fe2b881ad02fe15c40d6805b165616d467c41ad8d1202842b8805b06fa16d42df81ad099e45ac41a95070ff21eec24082ed09b62cac60f41ad9a422cac69240a18ae2047c55d805b05fa045c0d68cef19ca2e4400e8cdf099e45ac2fe807319c61464050867d108906b617e915d0316047c55d8117038a30ac17e8abb038e06b42da8d48835b2aec02d82fd099e45ac41a883310761f5c87887f30392329448f892100e632848c093d11f024dc436685b90c3a06b40e141c9899e45ac41990f105fa2aec02d834122ca0ccc0398c2c838f2ecc5bd8ba70682133c30c85150a3220945d541c580b606fe5958dd0823f15c402d81bf0d66047c2b8805b157607140e385b50b7e34d20e3c05b157607141998a28838b322c36941bf8d6615c402d811f0b6a067208fcdab165617f4030402b92b62cd40b9811f0055045e2b881bf0672045c24d84da822f07142b882552a3215c40e3833d0672041412a83352c16045cab141c79ba2016c5958571066a210a0e2c3390d66016c2df806b13c506fe12a89ee837b0c5c000418d866e218a014c0290401056e8ae80c6829747bc14240c7a90e2a9200ec0c7074a007450a89a08293054c1e0413f864a2fdc4ee8b0d013e329a063c01d26be031c0a683bc818f11a494c801d26be4d1406383df09860ddc46540c788d200749a2935f1166457494c8029040230ea014c02d0bfa15fc1248028803b00744ed915d253205241c684691166225449b8dd5119648f459d8aff1c0500761c68469116627041c68d83071a1244063813f003a453c6c54149871a11a445994ad124d0516440802e824b0634100401da3ce051409282e1003a1abc2348685247a0e942c041258ed2457494c88cf024a056c18e8aa4824b4a648ae814505c21abc234868526be124c09286c1162e052c0f38988818f4d7c1c9802e803b0b8400e402987b617d200ec0290d5e11a4342935f003a0e4c0634029a63615f42bf8988803b052400e86af1a7a0ec4498401d829200a400e899f01fa06f41729484837b4f14ad341bb942a00620d9c6a70dae4b443198540836316c445e8dc2835f075c78841ab938a536413f41a583e60df4177876f0ee21ff43e041a39d1a4ff20c8c6a928564cb49fc81b91b321b520c7c2c30c5a195a0c5c3330209060e360959881c3555c63e40d39f7603840698f3c82631324098417f99fa1704579416589923052099cad917aa04cc4ed8bec81df) (ReplayFast.packedGroup 6 0x409c8f6906b0462484405fc14f1fd5021e12a909f04b6095c7e5906b00a245842fd81dc810702bc12a80bf1dee08dc04385d10bd63b9c3aa825b1d8e020c72740879dee08dc783825502d2393c13180870c523b1a05fc42d0852061c28a80bf0316364c4dc84bb088e1b5c31b418b84aa05a42cf818d0cfe064c0c5418d8b32167c89483cb0d0102fe2168429030e09542f585e1017e3ef40d9818a817f10b421481870bc217ac05f8627031a06ce1fe8923207a44aa0c6c255031707f47d840bf9372050c44f80cb08f644ac29d8b4280eb006c0d683350862095405f90ab046e10c486185150852437c05c814f20963fcc01d80351fa601d492f40bf886210b486c818b086206b400d85150852437c79a90c3031a3a4c89580bf276506362188f35031a44ac26c937d09d640ac0a7904b11aa3fca0c6c3f9246d062e21881ad0a2a10a486f8f3503160db46c98a75167d062e218842d21b1006e218901b085240540d6842d04aa006c0c580f32015062e12a818a803706b40e189b9036640340c6900925e608dc320801a8367194407684c503664b620c6c2550319070e0d680af017609542c485a3038600d480181c700e21bcc8d091ad03920a9480441c9a35a084482a9008838f08bc11b80f31ff5070e12a8fd5218e3e5c0e1900d04b6098c80486291ff1070e12a80f283270a940c941ad866a108c80b8423217e02bc05c80bb029e411c7f78fa70de61be43bd873d039614841a490cc832717ac97f418d84b6095c7cb80831ff1062e0c590070bd618a40b48ff704c63e520c5c25504b6095c7ca8ff7010701440414087810e096c0c5814f1cd9062e01d903880370db42f5892b2252006c099418784aa435485181871f92098c12d90690c5242720c3c255010605a402885eb20d2095c84e407582fa01d20c2c6410b12188c02d85cc82ff0c1c70e403b8352061c90c803b066a497a093d33d00b503565fb8aef0222145c65b809f164d02d62c890b681671a743528e02816303240b583590332066c47590d30659022605891db0f7e1ee43d487d507de4adc219851501660224308950906764fec55040b38162476c3dc87d5256e14543df87a907de10cc05993fb016a476c3dc87d50f7e1ea422f88172bfa383205ac45f2bfa37c2059c0b3016302c46ec40b3a3b6117c3dc87d501660cecafe8aa6816757f46494089a3b61ee43ea92b70a2a1efc3d483ef08660fcc7ee9061011204149fd81851481022683091db0f721f5495b85150f7e1ea41f78433101a3f740b0808927f637b4ae3935081131b14059833b011102ce8ed87bf101a3f740b095c70bb902c605880b3101a375c63380b51bba182c4748dce816b02c4059880d1bae4fac5fb87a9102e372435283590dae14e448a910481671efc3f884852262476c33286612b3a375c0598ddd25663724b1488a2816700344d8884d09ca182c2ec86c9101e06d45ad87ab197a0fcc1f78817068a035421b92b881632ddc8ed87bf0f721ea43ea83ef256e10cc28a8d3f102e15946fa40a1930214dc1ac408995462a843058aa6810b1e84040c24b13764f9c048832d0372333a03fc24b12110106a0593d6801f30dc520808916e9003602080a503b60034020817f001e01fc2dc84570b7e21240e188d300da0754aa589d8801f020444b400d8102225c040807f109205fc04283412a8a20bc050807f106a0104874877503861744007800d016a02c4059861f102a46cc3a68211257a0be2050c0a1008102160208081010a115c050c5b5115502160408133010245dc45d4081808202042e189d9008205fc03f80850b86070c2de84570aee2124aa283350c0e25544694085835a010403f88350b7a115c0e1893503a6149c4948765125d020602085c50102070c02085bd08ae01b446f84da810301042de917708ad01fe0e381c900fe1f5c0e1817f00820204082818d22ba01cc47b80a111f9020618a81c280ff074403f81270fae05fc040818b1416070a040c08501021f5c98381c312ce23bc19d807310d9049e0bf819302fe0cd446188bf010a02043eb9307119a070c19d8b2510bd01fe03f812702fd076e19a817e83270cd4463407f8f4a01fc3eb8193038605fc19a8337118e01cc43841d182fe0ccc47941c9866605fa0e3c17f066a0ccc45f419382fe062e199818a82ff010402d817f008215c40e381c90082064c0e884570b7a22aa0e8cbad1ad9071e0e88041038e05fa0e9c0410b7a115c595805a83a3074402041c9808207240e8c17f0ae2171445541c9808205fc2b889d3003607240bf80410ae222aa0e4c04102fe04f42de805b1b3a115a03fc08500fe4daa0e3c57113a5071627393168387016c020418b810202140c541ad8b8a01020c5c8f3260e23f20bfc951008205fc2df895c82ff23b419c88c10082062c02d817f10d2142c55e4193814a01020c5c04112a2029e052802a80d750ac27493f88083010403580a710d205fe19d88ec814f0104199818c808301040538916822f1b4c187957e814f01ac020833312c1010603580a70082045c19a88a7117d045e02088a711d9020e1fe937480833d8c020817f022e020c42b816b0316453cae0418ba29e150a041c17f29ba020a0bfc11700820f7c2af93e71b7229f2041c04100fe021442b80831f6a3f1c0b5824b022e151c0c58fcd10f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c21c8b3d0b82378a0dbc6831e9906ce0d586730cc506b60fa9494831b1a0c30b802b02d903e63418db6818724540fe40b7818603e433780b7174a063443d91e105422b220c6c0b7018603e408b8b411935051e24e8671028e48f205bc0b701f219c45bc8914822f19bcb1540c3822e02de0c680b7026a1af412a81ab0d060c9407c866d1dfa030c36a853b0c6a21ac3178ea323c214c478281a72b260814721805f000200cc14b83a90e923c0c1d183b88187063405b813501f219cc99e86bf0cde1af442a89c51fbe2b2205bc683064a1a140fe8ebb170a241c061806d016e0d0477e41ab9f06395a0c6c0f90ce20ea48ce40f981f2050e3418e0281f303e407486bf0d7a050c43f8854828f05340a8803a8287050c33686730ce22d3a07cc0f9022f19b433986711e4a219a080c13503fa1a0c32884470ab62fdc5c28eb50b1e3b2a07cc10101f204d434181fd064a564c0008ebb044e0b7a080c673290a03e614f8221028e19cc9aa404180824f42059c519016503d640580d188be0992066c58901f102ce22f8944812b117c28c84dd23b502361738f6e80db0b14046806d0d660182036c05b00da2d32046c05b009e13b2044c073022d013e02780f10cda2ebc02780b30bf219d431285ef01e202341b38088811b02cc02780f108a217e431286a70d4a19d42f789b90772114463c80e908a231e433a851b042621fa044c6750bf218942f7805d07b5013e07886a50112013c31c8679012a114c0468328812b03c404486a5009e18e42b380cd0d4a1a9c391807d011b21fc1ac404f81ea1a74354805b0d4a2fdc0dc80f100ba1a9c12e86c5143a013c0468ccb1b6a2cc4b3587d92bf902360788089261e1a74354805b00ba287407a86a704ba06ac3628101012a23746538df7011a0342080d30f0d4a287434e805b17ee06e443a85b70fee2e145aa94c3161903d634e805b036502363368bb70a4a258a044c69d0d4a0224320808d00b6555c02d85b317ed0226078866d011243fc07a40898d3a1aa402d86a517ee06e4078805d011231f4633954113c6184461b83c90202224c5c2800f143d04062288bf70c020c940c68100811303c4354805b0d3a01743528bf703721a9c12e81ab0d0e03d40d68e091bfa33646df8dd91ace2b8416e83c92b02022441492bb0b1e0bfa0d6c0f10cda529c34e80c681eb1a7407a41ab8d3a1a940d58bf71b0e16dc58c41ab835603c4162805b05fa142c33693792ac506ae162837281e306b416280f102fe0ccc0d680f10d5200ac62040f1835a1a9407886412a8606b416286a9005622240d581ad0d5200ac0db82c50d0e1ad441a87d70f761a9c0e191db0666071a0e1c1ad067603c432086c5009e1a94188864e81e306dc35481ad005606ac07881c903860b14353845d08e907261628c5f183a0c44a7341c3835606b4354802b036e03c419986a9058a1a9c8bc82c50f76121c0898d150622296a078c45f058a016c353869d0d0e1ad441a87bb0fae12140e181c701e217e419989e281e31a9c33a833309b6314431280f0838f339c68385170a3e438a0e1c2c5111106de35481ad058a016c2fd81b7005606ac353868703861ad441a883b0f761f5c3f989ed090a0de40e38475141e0bca0e3c6a9035a00ac1628074838706b435482c5005622220dcc56b0ae637ea0dbc6750cee1754368934a835b06b434e81b38d4a2fdc56d85b718f906b634e81ad168e1a945fb81b30b7637f20d9c69d03664c3caab41b38d3a28ba0d6c1b3036e1a7458c86a7164e0b740d581ad0d3a1a945fb856b0d0e0dfa0dbc69d0d4a16dc5fb41b38d3a1a945fb86a90b6e2bc20d6cb0d0d3a19b419d847f141906ae35386a9035600ac13341ab8d4e1a7463786a517ee16dc34b41a3a2f6068a0d2ca190d3506260c48222832b07fc8a58062827718d4399813b1b0905de29f81772bd5064e5a981e0831b30441058ada8317062c684833318a5062e4ed8bf70ae236c20c3c33302ff05fc67f95a919ed05fe0bf926319f105fe67b85b715e501260d3828d00921cf405e40db81b6195a09fc05b027d05a632886d4801b0034952410b801a238205ec00d017903ce00687f4807700ec78340bf86fa07cc0d286670cd2161c3ff8488817353540d540afa89e2fda043c1b929b901d6aae8c5e80df0ccc630404f809e01bc03a80871bb23194199963f1a31021e027806f00ea51246e7917717ee16dc5994075810e01d42b88c5f06724c3c5eb409f88a214d42b2408780ea319419c80af17b501d603a808715763732043c05b0d662eb443b81e315760c94043407580ea54ea043ccbb1b96027c596407580b61b4caad8c6480df013c03a80870172557c03740b98c8202be041805a810f013ca248b330b82373a042c81d0c960aac1ac4083810a01b40854075809e01d419c806e80eb013c03a957900dd01d6027806f289244142b8922280df51245388c66809f31a44c58ddd13b6347201dc2591cc5006e12a8335035a006c03a80f300de10a42168187010642f4853817f0076013c7f590cb208602bc05c80bb1c2a1bcc37c877b0e7a072c2908348809f09540438fcb1e56013c0ca9390810f0954131825b20d64cc484f403b885201bc2168187010642f40bf90a704aa021c0b48fcb208600ec05f417f82fe3dc20b4c5e304e2039c4c281b72086) (q (ReplayFast.packedGroup 6 0xf3c2ca8e5280c7044401a800502820f941fb84091d863bcc0318e4a8283044401a83af019e0394002814101ce52dc52c817d1d863bcc01b808f0df21cf422c80cb0a9a06849d38eaa82831a149248111006a001434186bd050a050474588cf03023ae47208e6114ce003c0d68498830300d446786bd000a0a143418181170a38ea0c0c237006a233c3418cd282c7174433686830d0a022c13184991c7217b472f414180ae00140be81351d863bcc72582332592478c3a841358d7e1a141b3859b033d044601a86bf0d0a0444714836714b20fdc2cd819f02690396337866d054e0392088c111000a387c01a8e1904660ebc0a080e7296e3dac22c817d04aa153470b87b51c45050608883af1c4e00d470c80051c3e1a0c707813502fa1d4438191b90202336a09ace19000a387c70782630d7a0a1434292490d063a2c46784991c2104461d78e2706c2109c01a8e19000a387c06783e50812383c9ac87030dfe46e43c2938519b60f3c71885890ba24b4a07cce190b0a3892072c6830b4e380a067c66f0cda1a0c01240c3800a2fec0008ebb29e23baa047c2310949018e1188dad26b1015e00280d9019e3902022c08f1c4a011470c403581d2015c03180c3000a1a0c08886831c06162433686730d0a029418d8c81006a38942418e2c80af018c08780050d7e1a0c34286bd03ae07f40d7930b1f0e27140528c810226067c02b40df800a08bc1168e1e80c71a0c70180c3000a037c1d380e500c6053c07c8e1f1cfa3a8476780d7045e522c77640f98186037c1d380e500c6053c2c480f91c5a386c1168e171c36384c002866d0ce61a0c342831b1c460d646c782f7052205fc2658c9e81f3030c06f83a701ca018c0a7858901b208dc61486f30df646843b381fd01f236ec06c8ecd1cf6522c77240f984aa0a248d680f90571018e337866d0b5216240028e111cc2399c72e8f4325d20a2c37986f523421c048d682111cbe073403181950c5239ac971833d0f91018e0028e6104aa09bc03185e925c60f944958e6a81cb00142d191ff1ce607f47088e611cce0a3c32282551cfd037e07280a5063a037a093c59117ed04062c48e0281cb19bc336889b11ca16b201ac035000a049c178830702023b540728eee820300d400282f1060e040476d80e51ded040618382f1006a07f412a8005090604047508ecf007a1bcc37a91a10e0250449368ee123da3902093c0050d0604461ac832482031a14178831d060e03940bf80f99da60d4474e40e980b2001434286bd03fa289410083950812052a061c1fd01863882072c22b0516467c3b040c3800a3bac11b80b70d064c2c3398683024e30f205bc00506a9023e01c80371d7d010e1338696801b1a0c342813718de27a40f982671b69001600680e5000900962d68e02800b0094006866f0cda1a0c35e81b3000a493404781fd05a62e1476094091e9e16b4021408f99ae00160068683011e380c44d81b3000a0b043398915095e18ea047c0250185010e34186bd17ee50c47404025814a03a4006866f0d7a0094916804300b6493416b40438d7e19cc50e85610ab64abc51b4025805600940828b3706722f8409a85c51bc1009605b804306f21a140368c890056099c3398671004a0edc2199135031a023c628833b0201023e05b868500da322401582670d6a20d43dd9589016e1a140368c890056099c35f8671086644d428a818d0a3a13dc0b98a98804b1a14015826700da322401240438d0a01b4644802b04ce1ad441a87bb011e010c012cd6f1b1203e428e802480871a14015826700da322435a88350f76023c33986710086476c2458c511b3e044c080c27714f503e6342806d005619cc35e8d6f1b1231045f283390c0e2eec44d8655267a2a7a074c00d01cb03a407683be811f1a1403291311b4d003633786bd011e493400681ab105a4784072868319ae0182072c0b707161c8a06fc683261634fc1998b691a5d003633786bd011e493405b86bf0ce600349ae89f1267a306a006c08f016e1afc33686830ce2003406f813503fa2e14a048e9b1e9e24e475a8101137204440ae8ec504c2154c76440df801a19bc35e808f249a02dc34180df1c0650241c88cd7174a07f45c2882d0a923a6c76485531d89037e3418b3d1bc617046f6400d811e037c00680a500562e2a006c08f001a037e09a80e5088e156a006c0b70d0a01b43398219001a4cf42ad400d8d0a01b40528c890056099c35a883b0fe619bc33883e5028203e489a85590de2186406f829b0c86069c4e7800c81cb02dc09a855b0d7e1af41c589b924ea104a047c05b0d7e1a0c047813526ba005a061c1350d7e4d743418016811f058c0478005058219cc0658143095e030a02bc68300ad030e0a18005058219bc33686730c7616a41ab831d0f010016337866d0d062e9416980051c05023e34180c101d203b407282c701862e147628e191d3638ec70183a7011e364c0db83e91d85023e71d8b630dea1c0434286bd07ca1d2c047897102fa060472d8e9101fa3a2a0b1c0b7036603a407680e528ce058c1b680ef0d0a1a0c612930b04aa0cec6d98ed70d2e17046374163816e1afc34186bd0832058c09a8f5b03fa2e143ab8ec51d6a38647618e3b045e0fa458641638d7e1af420c8683184a095498581b7038e070c71581631c99071e3418d3e8387) (ReplayFast.packedGroup 6 0x2c72003c003006219c43368007097a006c2288033077a0014341868501d231bc00682371d71006e003803300be00147998ef71e263c8c06c828d036a10b40798e88800f19b43388007098200c4001845100660014341868500463bb400d8f12804719b433880070982000c0028031075e114401986830d0a008c777801b1e35008e00180310066001c011866d0ce213042238451000a1a0c34280351cfa3bdc2508043034a0df40538d74806b00cc01c80030062001c01181b50cda1b5c33884c1000a1af432b844708a2190435f868501b208dc14692e91cfe042c37d82550852200c0c281a313723b0c27a858502d9008e336867109821a1422880050d063be4799801b846e31ba003c003000a00c41d780330c82001c77c8f1d1e2a08dc97486fb0ece20e47584007800619040188033006a11440038ea5000619040188033006a11440028007025606d401b803900463bdc06c8237051a263c00d810a804700cc00180050d7a195c01a8ea1007206d409580d9046e0a34974810b0df610a4401818500463aac12c849d137100de1d78ea6800f0ebc00280d7000e3bbc11b80791e1a2e3c37d4007800a001c77b823725d21bec5c78f12800f00143428551007a315403281050df2044c39e8007029e39841a88e64806b00cc01880030c8200147758f09016e3a8c2288f070aa200d41d78eff007a08dc37d876710723bf201acf071e1219b43388f01097a127ca394033806219b43388e2f0066384c71684c10942096400186830d0a11442238043026e069470b855100ca36bc05f8a2c8067388471780310d7e1a140a78e2d1c2e1584708855104b2019424f84831c4e0ebc7124031800600147c540239cb2053c73a4007835229ba001c033000600140a18589000e008c0188e1f1dc23b3ca9b821c8063008c00381430b1200cc00180050d7a01240fe8f87039a00c4a9b80351db24484a7740358c9204ca018c0230266000c02b40238066008c11b80308047001401980df1d9d001e0018005004607f40ec91ed04aa080402c80071dea387c72080371ddd001e003802303b2080402c81fd04aa47b40198003006a08ac76c8e3d1daa00de1f68e50806b001c019803181be386a003c02323da000c0ec820100b2015401881fd04aa00cc0028133000e034c02b86491db23934145807101ee1bec3b39488800f001477a8e1f1c823bbc00381548047050c2c4803300060014337866d0d061a1435e80230266012477a8e1f1d723b3c01b81cf0b5a00d412a8285022e206c0fc83a70de616fc2c291a119022c9c777821100a602ec1ca8ef707ca1324a0d40498066008c09980030092015e3248e2a809300cc0118133000601243248ed88093050c01980230266012401b858929e2468437987608093000c022c6491d89008e02280231c3208ac75a40238462008a022c0051c3e3ae41138ece806b050c2c4803300060014337866d0b5a3d4409980350c9238ac76c8ec52a6e0aeca7840358d0604cc0028eb9170a16fc0228ef680671a0c7018003000a1afc35e80351dea01240eb8063035e07f4777841d1c8200cc7c340498092001401a8e1f1d7208d40994049800a00d40018ef50c863bec2d183be806b16240018035009219143248f310b463c841dd805700c701649214057846e0014a9b86830d7a3b1401b883d1e522964726828504c62afc5c24049806a08dc0994035800638ac32480050d7e1af409982331c32075c92181af03fa016420e8e0f1f0e3894019c9c507da02940db4003800a00d401983bd0006387c7168e1901f208cc022400380660ef401a800500063bdc75c8eef046a1614022c6830d0a380c5a38b1307523c9a001c033077a00d402286830d0a036411b80710de6468400180491c0616241d48c6f088a015c5a38c81161a0df475f94f11da9015e34180a5027a0c940614049800600d4019804501b208dc03886fb10060ef433786830d0a1af40a18589125a0ea409986451d963c7c2c285cb0086016c22285f10bde44ac1518f74800700d4019804501b208dc03886fb10061d9c37991a1077a3b1c78d858500063cac024805700c6191479a8b8125e617440458ee680c71a0c6fe8215014a439477340578b1224b42e486451e69012601a8ec70d063b6c701858929e1000e01a8ec700663c6c2c2804501b208dc03886f50f1219bc34186bd0786414c1af8e4f070a039c1f28459009203244c2800280931afc06585610ce64aba019c035075e00cc716805700923caa02bc0051dee3b1c34286bd06ce29641fb8eb3026a166c1428e4f119e058a024c0331c5a001477b80351d8e00dc1d781011e4500ce1d780050222018c01980e501ae3a82019c03500660ebca5b80630222012401b810102fa3aa43898f0e809303640be805f075e3b042138e9b00923af2019c0cf00c6044401a83af00ae03940478ec11c7600cc080408f8d7a0014142868524921a0c01b808f0dea1c040808e4904c61d440be8e8b119e126473441018d06040451940e5806a00143418ef11d7208d401b81011079033e0318111006a0ebc06780e5000a1a0c34283e5088a10246af8057034205047788eb9046a00dc386883d093a3b5c2d980428283015c11b81411d8238ec213803302160a3475e4141806e023c37986f50f0a1c049ac8e491466109c1b085890b1a))) (q (ReplayFast.packedGroup 6 0x2c4a070c0e30056133c2668b1322ba2c8204ac0e30a9a00ac07380f3169245ac41a883b0f761f5c3f98101140e08240818007012a0382081c02b0202281c592805a820300ac6ad40f3808a01b2073c0e30056133c07040e580563132071c02b15a6038c0158339166e313407f8ab881c700ac75b40e1808a2c4a04ec5fd04fe038c141402b814a0bf402d809d023e00aa055c0ab000d02762b8809c818b13d400340a7894e001a04ec0a713de142c02d85bf0116236a049cc77010b0ccc694408399b23354aed8ca68037038463e8f59003631f404293471a5e2d6c6658007010645746c3845f0126006404e80630c02045a04ec0831c0234046fd80071bfa2d5cb1b8a3d109205848e74093a68e0404697401ba68e34bc7ab8103000e02147ab915d1b0e117c9a38d2f010638045ad8ccb0d2a378c680809d0116046c6fe8093049617f456b801b18721b240628849078654aa04ecf57268e34bc288810a810b024c07080851bf631f46da800701ca378c0738f5901063804288809d00c654fc6fe860b26ee15bc1e18161181a294a073c08301ca4d1c0888d2e81cb4d1c0728d2e810b31f46da93471a5e502466582dd01c20214072c0ff1eb1021600385fd0496020c70086931bc6021430385f3078625542b48f54810b1194619856f109205843eb8d131e6d020e63e95570126020c0bb893e8107039c6f180e5010637f463e833b152e01246b0843906b20b1c1608b470b762fdc35287330daa14542a08607010a1f5c6b540e5a61e024a070cc7d1eb2038404980e501fe03cc6f140e581ca0d6208bc0ab02234c3c5ab410b98fa28bc56b80730052025c3b1410398fa040651780ff8a1602c449f40f9a876001a07bc16f0496031410785f300ee15dc26240f38a9a0122074d1770dae1b545fb85150c0e37e2073c13b17ee4c3c6fe85bb168d03960b985e706590206040855e81bf0ccc03440d98b6e321a044c9db13dd01a660b80691a16036407289fd0c02037c670833b14aa02ac01a80071a0a0f24a248d110a3255cc931818a80d303640728d0713fa180406f8ce124c6062c2b58c170676295405580350112092c4868007095a3414688817f0a321a441be80690c0e1b2442487f905d6161a072cd071a1a170457a40df982e0ce419d8b950072295206ccf8f1a1d000e001818881af000c081403f800600fa069c0031ca9033e00181de819b000c6e240c3800624ca05dc00313c102de0018976815f000c23f408f80061dfa045c00326f901e6001874e80eb000c52640718006288a037c00327b9018e00195ac80bf000ca3740598006440a02bc00322e9014e00192708097000c3404045871e56dc02289db2586180c4f740498006242a022d65b143a01149618603009200ac5b94049a586180c549404580062dac286838f092619dc9a295b7196a011422385d700c20c74705404580060e3cadb8cb50a1a124c33f8677060a4d14a0a93db239243bca15403d80061b0a01dc173000d00e6001957e806f000ca534033800600ca005c5df076d001e00389db006e002c003926315ee16dc68b40378016001c4ed8d1480170ccc0058c5e804b0594b264023a39626acb26400b801616dc0379263000f00e40018023006e016c01280071ba600aa018c601013a03fc28882e1089a351a012c025006e00e40188003004617f40038bb7005500c60188060807300c403a4037814a008a018c0230ae200c201ac003176d00cead6855a8063488c5968023261e17146e6402580b6008e6e78c670666346caaa930f170d006e303860d015d003600190fe800f001c19d8c5f000e0cec17e8c67066e276c60c4007946a295c0068a85064628d452b8007001a2a1400d93e51501006e5238a0306460332006c2fd14fd001e51a8a57289a0294542400584a2586a001c6bf0036000c2b38007000a1af432c866f0d061a14701962f1dae31bc2e080428007001c00180050d061af41d986570019006e00380050d7a195c3418e03000e3cd40028ef70c8a000c337866d0b520c5c76382330265003644d8e02800f001c001804b0402076442940078036001c00286830d7a00c40068ef71d8e00cc1198b8504fe271418e80231601003601880250036001c001800d076a054412c810f063200d478b84a31d0500360128259093a00c40878007076e000c35f8a49001a054418c4031804a006c00183b3076200c412c849d00721d5c01b4039800a1af432e86830d0a120c01a8d97008a3ae201bc259093a001435e865d00361a0c3428ed51dde3c64116864918de197c44240358d061a1424185851b0d00c600286bd0cba1a0c77b80351d8d00960038031004900d67968f1b0c9216146fe40339db619bc33686831e4616b40934025804a000a018c01b000e000c00286bf0cda1a0c338815102a6396c7308233168e161473383b11492130c0064023800a3c4c77b83511d5d006e003801b004500960a98e6e8047000c0028683014a054446c401b82a6000a003c007000a3bac00186830d0a3c1c00d8c6f001a08b40de8eba8037000c002866d0d061af4338849d028e00ec701814d17de1972003c0070d7e159a003d22d000619bc33686830766009400183b51dfe3c1c0028eeb062e0a9c75d88610466161466686830d0a4342001c6730656214c0038003000a1af432e865708aa) (q (ReplayFast.packedGroup 6 0x256434a8b888053092c4f389e3261e00a4063401782ca040c28e8c3310b2071c30381d500d9003e001844722ce11444ed89ef01d61aec0a986b70cea000c0cb816b14d60062001c0eb0d6e0ed41d9805f00f619e4194933d023a091c0e28377005d0006001800f0c02017c32e88790002140429f809e8003003c00186010cba21e4960803f00ba003c00186010caa197443c92c103220b2c30391e902ba12d48bb8001009e01ac36b806705b635e435c832d00da08e40644001801e000c300865d22ee017443c92c1032202e425a815d0fd651248c481cb064a0f7c96d8001027e035402683b1071a07dc05a400f801e0174001869d02ba005a01fd1770e45003e8bb803f009619fc074805d0006057400c81fd00de17fc41380ad2892003c4e88086815b1b9c0fe80670d72072c00d81c90b6e070c7d6406f80ba000c0ae888d000619741f0815d228a1b5c1668d78801f07f40e483251f5a3d4c0e8800e8097012c001815d16360ca2035c6d7255e243a025c04b0dad019e35b832480970174001815d00321b54016801f065201bc44a403f80ba000c0ae80190d524fe4a0e82cf01ad000e8bb805d00ce000c01f86a918020b8443b93f906560064167804b09de033a01fc06722ee00fc1f08220807f1e0c033400380ce18040c780030cee1aa401f4003800618040c7806722ee13b436a806b0ca24394a52827e800718040c7805f00ce45dc02e85050fd6000c96093b91455000e02781910005019e8bb805d015a4b04033852d0182113405b87eb02d60b6c33c82e1065a1b5411c8607289201b4064c1cb003606e40ac81a9184d030603380ad018219440b486d90cf24aba060c60106b2195c06094dd018d030636886b7018d021e7a881cc80cf02b406080c900ce194436a86d90cf20432033c0ad0192019c0788087228503c602e806700320d640d540ad80ba11ec31683e1229a19d435380f10db2563c2a2806d0a02258c02f81090c5a1b641f086a7229a300402e829d015a07f40e48325136623fa084c3e100ba03c431682a9049a1fba025c17b21de042402541c5838a0fe41ef404ba276012a074c05704450176225944900ba05c4074833912e903a6a2481dc813f013c36b405d83c2512402e800700da3de4027809f035203a20f0c62503c2013c36a41e18bf240020efd4c32c9637aa0eec601006a07620edc4fd0e45076698780c683af18042ab4009828e0cec00440838fd60d3c0634005800a020a0e9c0051991006e002801a81d300140744027800a009a0e8c005187906e600281b8839f001454741cd800a316a00bc005002d003e002800e81ab001406a41b1800a06c20e5c00517ed07260028b84838f00145de41c3800a334a0dec005056906de0028a26836b00146f741b3800a2a4a0d7c0052a8106b60028c5c8357001453141a9800a09720d3c00516050696002834c8347001461241a1800a56ba0cac00526c506360028dbe8313001465b4185800a36ba0c0c00518b105f60028d2682ef00146a64173800a329a0b8c005186d05be0028d5482db00146764165800a359a0b1c0051ab905560028a0c82a30014551414d800a30420a3c0051891050e0028c9e82830014657413d800a2cf209dc00516b904d60028bc2825700145fe4129800a2fa2093c0051745047e0028bfe822f00146f64111800a350a085c0051c19040e0028d68820300146e140f3800a37c2073c00519b903960028d9a81c7001464940e1800a3362069c00517a103360028b26814b00145ba409d800a2b0204dc005160102560028b1880ef00146cb406d800a18440368a8280d71aa49fc82cf22ee0b84195805f07e201ac069817a80db01dc285809500be01b204ac00517f20f4c00280770c2203fc8a9407780da001400c8611261e5542039cc0d019501b6002801b000a331202dc26d06e1010e0028bfd17f2182c5ff403382e2001a015c46b000d0016021802b000a016c04780e080570014021803300560016021805b04960014014c02905960ca433e8bc7182500a612585fd27d24e8403b8073005100160028b4c805700ac8ab404393f200ac021800500b61acc063833b02522a442dc8a948087001404a802b0b7a31da002c05b000a010c036852701c101b6021800500b601b459580e080db010c002805b0d6601b404d813d119e018482e84e0813700140fe406d800a07f4021806d014a016c467809b1f7a188c27089c512723704159409b80860014070404380b6023c4fc80058056016c35980e303aa092c3038005013a0114505809b1b4a4e24021816d00fe1bc46d1409b80b6027404d933d29ae19fc33c80cd2646521a04ec05b0aee137c125809d005628944ef807305e615dc51289df0496083c2fe80e51f0e0234275803c81cb2fc448a409d80b604f404e400580b615dc05280052c5615dc4e2821b0c621daa071c05b0bfa02941c840e18d66156c03040718096083c87a820f049601c205ec60b079243ec33285d8812b0394015809516920b1475b409581c600ac04a80bd000e14140b980e701c22bec196819b23da04f2073c5150a3a209459040e1817a001c070916b106643c4015882f28d22ba205ec0e122d620ec3f9883321e220d43eb87bb0056025458488a901c6153428c8f8123024dc430c88a3086a10ec0d3829b026602f439888a50fd6) (ReplayFast.packedGroup 6 0x43c0da833308be12240b640138bb64f5c02b4007800a142c0cd80050a16025c0488007013e01ca003c033000e020c0a24005800a01ec01d803d065a09cc0cd4005800a06fc024800500fe006c0368013261e00a44868017079202d200bc029065a08e4a15856d019a4c240a180f502fd004e03680490026001403f8117002e50ac07040178a32006c2b686952a5e019a009c04900fe001400d801300da182c00b8163079257144748185101645743fd87bd035a0194a61927705da00a200bc06d003615b428c95db065a08e441b942b02e5004e0df8005800a04f40438005022e170400d4005810e058403f801b002e00a4009806d0ada01240368519000a1a5416e80672bb6182cb1b856f109205bc3eb915d275205da033c16507924aec033845f031a457403b40138052005c03f851902d605842fe824b025e4f9c1e18607266a1f74199884f0d92004c34a81cb02862ea40514017802e502403f808705c21ddcaed933d00d9005e03f8519010e0584038915d009205bc00b91cd22bd01c6043816100fe006c02482e10a3205dc9d487db0fba203442781c70d5a02ec036857700e102ee0b2933b0e8d021e0b0930f007202ec987807f003603340be80c100da15b404387d90fb620349eb8239065200a448682e1036a03440a140c18a32137c09793e728aa072c1e18607002654f499a408787924cd4ab4961f030a4574032407f819e0314060804901d2264c03d8c0d17ba021c03f942b0166001c6c9863b07ba00b42bc8a172b15021e0358087000d031606080490206031400d80ef00da15b41e4942b01ce00a416e80c922ba03940de845f2a661e9c3fd87bd11e2530a064c0c9020206c431f40ef837e030602480e902d600ec060824b0aee17f405185f50122119c512855e818300ec0b0804902060314085801b00da03048ae80c90202291418440c1820603940de80c081d32014067d30f02220336199802881970114199860b0221021e04380ca818b042c21c80f28187117c0da40bb805202d6199816c813700ec03d80b4809b02ec3bb40098136276c061804d0011030e4ed804d0366276c01489db009a044c053d30f036e006a026c981021e011e285819925c2013432f8359006a2064023815728123b7c1de409b821e3d04410839c80af05943058102805700ac93180848057006c01580cf01361704053809d067a015c0aa40a78036026c01580a701fe00a405dc5c103a1029e00d80cf01d200a204dc0cf00560114067802b02560cf40a880578b3a0182022c9e30eee0cec07f81508057033c00d808508660de41da804507260ebc9da8b2927661164335809b00ae045c0b2818d0056145c184806d0aee029c33b846f091e21743af85ad1ee6057c0db813312223ce411a8c74814f01140b28517061201b417a8151067a3a1c095402b808a033c04283af0136029c01d802b00de125404280cf008a0ebc1c9838d0136029c07e805708b219ac9d981a7113a3a1c05d8eb32b160312053c06f0056029c05993b725ce3aca04dc01d22ba06ca02bc0cf075e01149da8393076a021402b848d091e21740af810702ad015e00d85c1019a033c02293b3075e0e341c9801b010a0de404d806f092a03bc0618eb3018a02cc13080fd0d4a25f401780570b59030e03785c1008a4ed497380c3276e041c06283c303a604ec40b851d0f4639c48788645186503be00d85c10279026e00d804508b24ecc9da8433293603bc036801b0b8219ac17a8e87013503be02281d30ada54cc1e483092b8a1e8c28b880701e62a342ec40e9867606da062c06f0189033e16a81d90365026e04e833d02a9021606781cb010a006c2db809b1c06027419e87eb1411026e07480cf0396006c2db809b261e380a074c0cf066600a419a80a4819f021406780e901de0cdc4a589990b6e2642077c9db01de307c20d890d298103be2db87eb01de276c6a740ef93b62b1a074c9db12960bca067c08501d20bc406783af076a0114594944913b618f40778df31a5a37fc1a08221032503be4ed944916520bc40999425044216dc79f8e05068234d2074c5d713b603a44a588d115be16dc64b40eb95ca16dc65840e993b6252c20d40cf93b6033c2e085b314d1033e06785bb13b63ada067c9db0125021604280cf01ab035406bcc770b762b4a06ac5c10b662b52067c45118f604cc2db8c82810b114470189db019e597c4ed80850b763542067c0cf066616cc2e089db15f9033e4ed83331a6a16dc09940c9834203cc28b81008183117c25b40b789b2152a003c4f7000d02d627c8006816713ec00340ad87b2001a04fc533000d021e29e8006810711dc003407b8a0a001a037c501000d01ae238800680cf1a4c7aa405d86661b2a026c0ff1aad012e35583aa808300048f840318b1203ea008c6c5002100a64f389e3005200c201fc4330786081a018d30f018e4c3ca3d800101c6180401a81050106051c01f8115000e00c4196832902c20b845e6814c806300fc08a800700024c3ca3d8601006a020c0a3810500da006c2b680e3047200c40a68695068202ccb3488c4806300fc08a800700024c3ca3d8601006a020c0a3810500da006c2b680e3285600c40b0804102e100fe3008035037601b400d856d0002038c1e180ef262e0dd41b68515134e55cc195832d2856072c33c88e7029a)))) (q (q (ReplayFast.packedGroup 6 0x27600c8d2a8137006452e4097803234ca04ac01915f501a600c8068812300640bf408f803233a2046c01919d5022600c89fe810f006452d4083803234b2040c0191a3d01fe00c8c1e80fb0064611407980322b1a03bc019183901ce00c8d2280e3006469d406f803234a2036c0191a6901ae00c8c9880cf006464b406580323272030c01915f1016e00c8afc80b300645cd405780322ab2027c0191739013600c8b98809700645d0404980322e7a023c0191a81011600c8d308087006469c403f9286302201ec321000900cea248004806300641998d4e805f006406f402d8032061a014d14f0009009e00c8a688043175c002401f80322b7200ed2630009006e00c85b7183d00664ed8004802f17f4040824b0abe4f9c9d0832d030601e409c401595ca2b9c2648ae2802313240c54007802200c45a84003800a1adc33c86770a1e1b0400380170006003c32e801504760ca2001c0050d6e19dc00b8003000e22cc33c850f00322abc0eb81750029006600286b70d3e00243914007800a1adc33b850f000e022200bc0050a1e022200ac0070a1a1b0400188b3002a2abcab6865c802b000c003838d0d820a1428688b3162e000c2488879048e0da2003c8b3000e00541004007800a0024001850d002e4b6c5578006802f0014360850d0012141c4ed887d050a33ec003d2630e45000e00284930d82235c3ce8497284e22cc4ed80070dbe000c67d814b25f60a12001c0050dbe01bc36080090002000c931859703ae4f2c32886b727fa19d451280190036005c114401b800a276c2db82f2803300144ed9263077a328c2f78a69000a00044ed8a65000a276c5878a512ba2297a006c6bb0009001e002849702921aea002c0070052003419d8004802f062c2918a76800b00140538005018d003601f81b2801300748a780078366001c0048339005e00340029409003e143c09180171b210036017801f000a003400c801b026e060408281af028e05c489887bb0fda008400085f92946038a010c10513c616cc21c81cb02f256f4071401f800a003400c9409004215dc8ae8027005e144c54d801f005a0e54b1789f700fa24b2017c00d0091009e002800d003200842bb962a8043006c0e580090b6e009a006c50b006a00cc01e8021011600340178e030a1615841ab80470242053c025858a805f142c01a8033007a0084045802e801b00d4019803d0042142c045800500c200d4019803d0042003428586c5016202dc2b0403d8086001401a8033007a0004439404381c600fe19c8008805f0014030400d80760cac01d808d0a160034174870f005d00862858005007e00ec021867f01660f7401089d50335010e01d832a807f0014362803f032a010a01fc035007e1812021c009066a51ea01fc50b1302028405880b6807b00043028034806700142fd85d280274abc05b4009800a004c004803f039500260028033001200d401e85fb003625d404e859d026a02fc052403d807a197c019403d8866001401985d312ea01b401e812b0a1602c401a83590556059c07694db27e6047c02181610076192c40e87d7101202f201ec8930067001400c8033086600f401f838b039500fe002801b0b6e027201ec033000a011402c81a480670014022803300b225d2019c01b000a00f40198019007e01340958b2b013a16dc0e5404d800a170404e4045807a00cc0028129003208242fc8975034a006c01f80450a2a1464b13811e808b0014019803d041225d400c85f9034a006c01f813506fa1b0422f804502c24ea43ec87db0f7a1ea4244888f07e9011608d808d03361c3c8b39375156a00ba01fc1350252034c0e7851701b900f60198005026a04a400c807b0156022c104812b12ea069400d837d007a034c0e7964d123a1eec1e187ed2c6a026a01ec005003202ac03d803b00d617940594033800a00640478005000e50242878d910246457400bd16703324e040ab4013824e0ccc052400d810602b4059400783460016002800706b2003436b89bb00b6013a006c00500720d5c1ac82c1058e03fc0008541122a116413c816b06e20cb46c681530242076a003c01b000a00a4000804c800b001407f801702b6001c01d800d08ca0334034400d800a03fc00b815b000e00ec0b0850b006e006c00983292c3619fc16d82e10362003401e806d024a00ca01ec56d10261f6442590fb0079004e00280ff02b6001c01d8161006e006c11c824b00da15b40068013101e20343ee884d21f605bc0818f6102c9005e003803b000a00dc00d8017267a0ca40368243007e006c2b68007007605ac0b0800501fe00dc01481b50666032c054965902da0f0c0968206807f117c03b85c10129005e003803b000a03fc06180050052001c19382e10076058407f8037002e1f64425803f00da17f407b93e70786181c98380e502fe55140a0403f9096207c3ec80ff21f600f49f482ab008a032c271803f0c9500f6081805702da55140b94017800a00a417080ff003600f4036856d0666005a01ec76d000a00a416d800702d6142c01b801b006607ac177810f008a16cc0e58e3f014500ce2fe81390abd005e08882650285001e002850b01fe00dc00d8007065a50ac1958239049600a416d806d0ada28f4009880b101a1ef4426803302b6005c0cc40338362204c2328101031a01a4b1d8188802f) (q (ReplayFast.packedGroup 5 0x2408280230019002605480b7002e00cc01480a7002a260433c827b00260022011c0030042011c607801900fa0d0462380b701260cdc01189bf147e551c61a4047812604cc19980a7014616dc0364017802e009c63d8017004e020a00bc003004e02a405b80170266030400c8021008e07cc199806500e21a5416e856d0092023405f94c3021e1fdc55b80f8809314441e883010132046c14e80b3190a22d2023c027026616dc00e8c82804f009c2e080470666007406b4047804e170401385bb006b00740374027804e00ae04a8ad2804f009c00e85b300b5009e19985b3003a2b5200cc0190066007c64885bb003a321a00cc033003e007419980470b76010a00ac0350151002601d807b0335000e00e801500060344065400380121c8c001802b002b19dc053400d801a315a007c01d000a003c0028027009200540028607003202ac031805f27ce00d41b8807b00960d0419986111862041408c8c42809701fc04b808f013e02440f9851903bd012600280ba8033180405d4015800a0074035833318150016010804b009218542c486070052163c2c6800500ae2bb42db8cc6800b03ac2c480150b6e331c2fc8655286253940028019212232fc2648caa802b2bb42fc8655286253940028019002a424202bc5f9005226e47a480a680970084024860d222a012a00cc019019d012e01080490c1a162430380b100ca17e405386752b1e015a024c04b009201dc2db807880af4f9c062404b866a012430a860d0c0e0d04308805d27ce02dc2fc8063006a0dc405e80ad020a2d94011802916cd01262c78333067201642b582dd0c2a1a44303804905f61dd4377882910a2116c025809108ba0136014806880971624004800300d2124c8e580850ace01349f380728093163402c85b7067215ac16e86150c1a1a4430386c70096015c048800300be022c0244057805201a422e88290f8a12ac26480570c025394030404b80e24f9c0254059867218543038333013a4f9c02c400d816a003203ac075001903460a9800c810f034404380890b6e007404d40d1866627ec51c801d0b6e28ea01ec00d007a02d49fe402b8056124a067c02b077902561998094819b01ec02f40cb80061252064c6110666025a018c031123201e2063c001003d024e63d80838666020a00cc00300120eb493a846d0925003e00c8092800b003c00240c58032036a02ec01900b9030e00c82f2818300645f140bd8032455a05dc019033902de00c88da816b00643ac40b380325092058c0191aed02b600c8a108157006420d40a980322982053c6b700090296350800481471a7c00240a180322b7a04fc0191a41) (ReplayFast.packedGroup 4 0x1c05380a5188231442648105006e030a008c00f002a2db2007c007003a003c00685b72225003e00e800d0c02003c228865f00ba0102007c01d0002036405386870cf200840828029001e4cf4308400f8006003c00e800d0022005c0e08019068216dca7d8c43147608e4009832e803300742db8c0a802316dc00180111885005e007801d0c4203342db80aa802b0cd4006c07700f2007400d4007803a001a004c02106660282003c003001200e40118019002e00840198015000e00c4512803b15ce2bac5718691001900ee0018695066602440068060802b005c01981fd0bfa092c9f384c50eb50026001803b0042005c00a8a250072008c00c80090b760ccc055809100d6027c34a800c8077005400b81fd0012006430380050c164f9c0644015802e07f4011800900320ccc00a86070c1607542e0809c802b00e40118009066600542e08080802b000c01180170032002401e833301221a545128015001b003401d81610a3254f49e8403d80460ccc01080090b82019a01cc0390a16029c0518009015616ec0184039808e008c00b80390676021a01cc003014e014c0518039144a067c74680d10079011e0fe80168047029c05180d5001100562e080c28027058401d93d10a321f7442786ce801b44bc47a805500a2065a004c021008e))) (q (ReplayFast.packedGroup 3 0x30a007c33300150036002802a801302f4002c003001600b42db800b001200142db800c800b16dc2b5800b000e00a4002845d005d001601480050d320b7419d8829001e02244248069112630cc030400f800a0994370400d818e001a005c00f001a001c000801f003a2b54002800b066e224c4fd400b8006003c0038001003e00a4566869315960414264800a801f003c008801d18ed00460138015020a00cc2c48013001e003463f8c7b0042029c0088c09007e19dc7a2834100ea423200ac0030b12004c0078c41000e00040148c7f18a2313c002800b9aca147461981310866212c1bc87c70015004e0088003001e) (q (ReplayFast.packedGroup 2 0x74047809f004a010a006c01d000202ea004c001001600740368009006e0ce402740098002002c19d809a800b00d4000c021001e0004002800900220034001808101221324026400d806e001a000c00900220034007800500ce082c2c480070002180406688930052011405c80810b2e146484b4011800a) (ReplayFast.packedGroup 1 0xb0666007400080ab015e009c0038003005201a4002800900660244000800d0c02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39399 : (runProg 6 (evenMask 217) (s39399,get4 s39399 0) p39399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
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
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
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
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h69 h76 h80 h84 h90 h93 h95 h100 h103 h108 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39399 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,Z7220,(R u1 Z3 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4911 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1957,(R Z5316 u90 90),Z1957,Z1957⟩,⟨(R u126 Z2813 126),(R Z5862 u114 114),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4106,(R Z7591 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u94 94),Z5031,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2145,(R Z5408 u90 90),Z2145,Z2145⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6198 u95 95),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4290 u90 90) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1366 u28 28),(R Z5125 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2380 126),Z5616,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,(R Z6542 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z654,Z4571,Z654,Z654⟩,⟨(R Z1733 u36 36),Z5214,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2556 u114 114),Z5772,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3611,Z6890,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3829,(R Z7322 u28 28),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),Z4932,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5348 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2850,(R Z5990 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R Z295 u69 69),(R Z4158 u84 84),(R (R Z7693 u28 28) u108 108),(R Z295 u69 69)⟩,⟨(R u71 Z1165 71),Z5052,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,Z5456,Z2196,Z2196⟩,⟨(R u121 Z3047 121),(R Z6306 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4327,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u76 Z1430 76),(R (R Z5159 u84 84) u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2409,Z5633,Z2409,Z2409⟩,⟨Z3424,Z6634,Z3424,Z3424⟩⟩,⟨⟨Z705,Z4618,Z705,Z705⟩,⟨(R Z1790 u36 36),Z5244,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2657,Z5791,Z2657,Z2657⟩,⟨Z3670,Z6927,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R Z7465 u80 80),(R u1 Z43 1)⟩,⟨(R Z1049 u29 29),(R Z4950 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2055 u36 36),(R (R Z5376 u90 90) u114 114),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2878,Z6058,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z320 71),Z4203,(R (R Z7763 u28 28) u108 108),(R u71 Z320 71)⟩,⟨Z1210,(R Z5071 u84 84),Z1210,Z1210⟩,⟨(R Z2238 u108 108),Z5489,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3207 126),Z6374,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z525 76),Z4431,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1560,(R (R Z5178 u84 84) u114 114),Z1560,Z1560⟩,⟨Z2446,Z5651,Z2446,Z2446⟩,⟨Z3488,(R Z6733 u80 80),Z3488,Z3488⟩⟩,⟨⟨Z774,Z4659,Z774,Z774⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z5274,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u52 Z2679 52),Z5815,(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3713,(R Z6995 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4058 u90 90),(R Z7518 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1084 30),Z4988,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2091 57),(R Z5392 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2940 57),Z6126,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4246,(R Z7850 u108 108),(R u7 Z344 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5091 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5599,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3323,Z6450,Z3323,Z3323⟩⟩,⟨⟨Z599,Z4463,Z599,Z599⟩,⟨(R u1 Z1672 1),(R Z5195 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z5741 u114 114),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3546,Z6813,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z851 65),Z4702,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u69 69),(R Z5292 u114 114),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2748,(R Z5840 u114 114),Z2748,Z2748⟩,⟨Z3752,Z7096,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R Z7234 u108 108),(R u1 Z7 1)⟩,⟨Z924,(R Z4916 u84 84),Z924,Z924⟩,⟨Z1963,(R (R Z5321 u90 90) u114 114),Z1963,Z1963⟩,⟨Z2826,Z5869,Z2826,Z2826⟩⟩,⟨⟨Z267,Z4114,(R Z7596 u28 28),Z267⟩,⟨(R u7 Z1132 7),Z5037,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5412 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),(R Z6218 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4297 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,(R (R Z5142 u84 84) u114 114),Z1376,Z1376⟩,⟨(R u126 Z2388 126),Z5620,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,(R Z6558 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u30 Z664 30),Z4582,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1738 u36 36),Z5218,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2613,(R Z5778 u114 114),Z2613,Z2613⟩,⟨Z3633,Z6894,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R Z7392 u108 108),(R u65 Z31 65)⟩,⟨(R u52 Z974 52),Z4936,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1992 7),(R Z5363 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2856,Z6006,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4165 u84 84) u114 114),(R Z7727 u108 108),(R u7 Z302 7)⟩,⟨(R Z1177 u95 95),(R (R Z5057 u84 84) u90 90),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2207,Z5466,Z2207,Z2207⟩,⟨(R u121 Z3057 121),(R Z6322 u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4335,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R Z5164 u84 84),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2423,(R Z5638 u114 114),Z2423,Z2423⟩,⟨Z3430,Z6654,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),Z4630,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1799 100),Z5259,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2661 u116 116),Z5797,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3675,(R Z6932 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R (R Z7483 u80 80) u108 108),(R u65 Z63 65)⟩,⟨Z1056,Z4959,Z1056,Z1056⟩,⟨(R u100 Z2069 100),(R Z5380 u90 90),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u52 Z2897 52),Z6074,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4219,(R Z7781 u95 95),(R u71 Z330 71)⟩,⟨Z1223,(R (R Z5077 u84 84) u90 90),Z1223,Z1223⟩,⟨Z2243,(R Z5496 u114 114),Z2243,Z2243⟩,⟨(R (R Z3232 u61 61) u64 64),Z6390,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z535,Z4441,Z535,Z535⟩,⟨(R Z1577 u29 29),(R (R Z5182 u84 84) u114 114),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2452 u103 103),Z5712,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3498,Z6761,Z3498,Z3498⟩⟩,⟨⟨Z782,Z4671,Z782,Z782⟩,⟨Z1879,Z5278,Z1879,Z1879⟩,⟨(R u52 (R Z2689 u36 36) 52),Z5821,(R u52 (R Z2689 u36 36) 52),(R u52 (R Z2689 u36 36) 52)⟩,⟨Z3722,(R Z7018 u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4071,(R Z7548 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,Z5013,Z1103,Z1103⟩,⟨(R u121 Z2112 121),(R Z5396 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2947 57),Z6142,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4261 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5096 u84 84) u114 114),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2325,Z5603,Z2325,Z2325⟩,⟨Z3327,Z6482,Z3327,Z3327⟩⟩,⟨⟨Z626,Z4527,Z626,Z626⟩,⟨(R u65 Z1694 65),(R Z5200 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z5752,Z2507,Z2507⟩,⟨Z3551,(R Z6835 u108 108),Z3551,Z3551⟩⟩,⟨⟨Z859,Z4711,Z859,Z859⟩,⟨Z1928,Z5296,Z1928,Z1928⟩,⟨Z2758,Z5846,Z2758,Z2758⟩,⟨Z3757,Z7158,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,(R Z7254 u28 28),(R u1 Z14 1)⟩,⟨Z940,(R Z4921 u90 90),Z940,Z940⟩,⟨Z1969,(R Z5325 u90 90),Z1969,Z1969⟩,⟨Z2833,Z5958,Z2833,Z2833⟩⟩,⟨⟨Z287,(R (R Z4126 u84 84) u90 90),(R Z7614 u108 108),Z287⟩,⟨(R u7 Z1141 7),(R Z5042 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,(R Z5416 u90 90),Z2180,Z2180⟩,⟨(R u57 Z3029 57),Z6238,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z450,(R Z4303 u90 90),Z450,Z450⟩,⟨(R Z1388 u95 95),(R Z5150 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2394 126),Z5624,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,(R Z6582 u95 95),Z3388,Z3388⟩⟩,⟨⟨Z685,Z4594,Z685,Z685⟩,⟨(R u100 Z1751 100),Z5236,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u52 Z2623 52),Z5782,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3642,Z6898,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3854,(R Z7412 u80 80),Z35⟩,⟨Z982,(R Z4942 u90 90),Z982,Z982⟩,⟨(R u7 Z1997 7),(R Z5368 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2864,Z6026,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z308 7),(R Z4177 u84 84),(R Z7743 u28 28),(R u7 Z308 7)⟩,⟨Z1191,(R Z5063 u84 84),Z1191,Z1191⟩,⟨Z2226,(R Z5475 u114 114),Z2226,Z2226⟩,⟨Z3069,(R Z6338 u80 80),Z3069,Z3069⟩⟩,⟨⟨(R Z514 u12 12),Z4350,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z5169 u84 84),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨Z2430,(R Z5642 u114 114),Z2430,Z2430⟩,⟨Z3446,Z6686,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),Z4641,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1848 100),Z5266,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2665,(R Z5802 u114 114),Z2665,Z2665⟩,⟨Z3691,(R Z6955 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,Z7494,(R u65 Z67 65)⟩,⟨(R u93 Z1067 93),Z4980,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u100 Z2073 100),(R (R Z5384 u90 90) u114 114),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2914,Z6090,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z336 7),(R Z4230 u114 114),Z7809,(R u7 Z336 7)⟩,⟨(R Z1230 u84 84),(R (R Z5081 u84 84) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2264 u12 12) u36 36),Z5502,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3254,(R Z6410 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u76 Z580 76),(R Z4447 u114 114),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1614,(R Z5186 u84 84),Z1614,Z1614⟩,⟨Z2461,Z5720,Z2461,Z2461⟩,⟨Z3505,Z6793,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z817 1),(R Z4682 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z5283,Z1897,Z1897⟩,⟨Z2719,(R Z5827 u114 114),Z2719,Z2719⟩,⟨Z3729,(R Z7031 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4083,(R Z7578 u28 28),(R Z162 u12 12)⟩,⟨Z1109,Z5018,Z1109,Z1109⟩,⟨(R u121 Z2121 121),(R Z5400 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2952 121),Z6158,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z387,(R Z4274 u90 90),Z387,Z387⟩,⟨Z1341,(R Z5100 u84 84),Z1341,Z1341⟩,⟨Z2336,Z5608,Z2336,Z2336⟩,⟨Z3341,Z6506,Z3341,Z3341⟩⟩,⟨⟨Z632,Z4543,Z632,Z632⟩,⟨(R u65 Z1701 65),(R Z5204 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2516 57),Z5756,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3569,(R Z6870 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z877,Z4722,Z877,Z877⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5300 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2767 u125 125),Z5852,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3761,Z7164,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,(R Z7287 u108 108),(R u1 Z18 1)⟩,⟨Z961,Z4927,Z961,Z961⟩,⟨Z1974,(R Z5344 u90 90),Z1974,Z1974⟩,⟨Z2840,Z5974,Z2840,Z2840⟩⟩,⟨⟨Z291,(R Z4138 u84 84),(R Z7629 u108 108),Z291⟩,⟨(R u7 Z1148 7),(R Z5046 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,Z5438,Z2187,Z2187⟩,⟨(R u57 Z3033 57),(R Z6278 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4310 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1392 u95 95),(R Z5155 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2404,Z5629,Z2404,Z2404⟩,⟨Z3415,Z6610,Z3415,Z3415⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4603,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1779,Z5240,Z1779,Z1779⟩,⟨Z2651,Z5787,Z2651,Z2651⟩,⟨Z3649,Z6918,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R (R Z7430 u80 80) u108 108),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z4946 u90 90) u114 114),Z1023,Z1023⟩,⟨Z2044,(R Z5372 u90 90),Z2044,Z2044⟩,⟨(R Z2874 u103 103),(R Z6042 u80 80),(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4186 u84 84),(R Z7753 u28 28),(R u7 Z315 7)⟩,⟨Z1203,(R (R Z5067 u84 84) u114 114),Z1203,Z1203⟩,⟨Z2233,Z5480,Z2233,Z2233⟩,⟨(R (R Z3120 u108 108) u128 128),Z6358,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z519,Z4366,Z519,Z519⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5173 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2437,Z5646,Z2437,Z2437⟩,⟨Z3470,Z6715,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z746 71),(R Z4650 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5270,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u52 Z2671 52),Z5808,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3707,Z6986,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3955,(R Z7502 u28 28),(R u65 Z71 65)⟩,⟨(R u30 Z1078 30),Z4984,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2080 u103 103),(R Z5388 u90 90),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2928 u128 128),(R Z6110 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4237,(R Z7829 u108 108),(R u7 Z340 7)⟩,⟨(R Z1234 u84 84),(R (R Z5085 u84 84) u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2295,Z5506,Z2295,Z2295⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z6430,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z4455,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R Z5190 u84 84),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5732 u114 114),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3521,Z6803,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z843 65),(R Z4691 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,Z5288,Z1914,Z1914⟩,⟨(R (R Z2740 u54 54) u61 61),Z5835,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3737,Z7065,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4098 u114 114),Z7585,(R (R Z166 u12 12) u36 36)⟩,⟨Z1118,Z5022,Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R (R Z5404 u90 90) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2957 121),Z6182,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4281 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1362 u28 28),(R Z5120 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2345 u125 125),Z5612,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3355,Z6522,Z3355,Z3355⟩⟩,⟨⟨(R u93 Z644 93),Z4562,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1712,Z5209,Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z5766,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,(R Z6886 u80 80),Z3579,Z3579⟩⟩,⟨⟨Z887,(R Z4904 u84 84),Z887,Z887⟩,⟨Z1952,Z5308,Z1952,Z1952⟩,⟨(R u126 Z2800 126),(R Z5857 u114 114),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3776,(R Z7211 u108 108),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R Z7223 u108 108),(R u1 Z4 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4913 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1959,(R Z5317 u90 90),Z1959,Z1959⟩,⟨(R u126 Z2818 126),Z5866,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4107,(R Z7592 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),Z5033,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,(R Z5409 u90 90),Z2151,Z2151⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6202,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4291 u90 90) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,(R Z5126 u84 84),Z1369,Z1369⟩,⟨(R u126 Z2382 126),Z5617,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3375,(R Z6546 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z657,Z4575,Z657,Z657⟩,⟨(R Z1734 u36 36),Z5215,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u52 Z2563 52),(R Z5774 u114 114),(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3613,(R Z6891 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,Z7329,(R u65 Z25 65)⟩,⟨Z969,Z4933,Z969,Z969⟩,⟨(R u7 Z1986 7),(R Z5349 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2852,(R Z5994 u95 95),Z2852,Z2852⟩⟩,⟨⟨(R Z296 u69 69),(R Z4159 u84 84),(R Z7714 u108 108),(R Z296 u69 69)⟩,⟨(R u71 Z1167 71),Z5054,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z5457,Z2198,Z2198⟩,⟨(R u121 Z3048 121),(R (R Z6310 u28 28) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4330,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1439 76),(R Z5160 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2413,Z5634,Z2413,Z2413⟩,⟨Z3425,(R Z6638 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),Z4619,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,Z5245,Z1791,Z1791⟩,⟨Z2658,Z5793,Z2658,Z2658⟩,⟨Z3671,(R Z6928 u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R (R Z7475 u80 80) u108 108),(R u1 Z44 1)⟩,⟨(R u93 Z1051 93),(R Z4951 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2056 u36 36),(R Z5377 u90 90),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u52 Z2884 52),(R Z6062 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z321 71),Z4211,(R (R Z7765 u28 28) u108 108),(R u71 Z321 71)⟩,⟨Z1212,(R Z5072 u84 84),Z1212,Z1212⟩,⟨(R Z2239 u108 108),Z5492,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6378,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z526 76),Z4434,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1563,(R (R Z5179 u84 84) u114 114),Z1563,Z1563⟩,⟨(R Z2448 u103 103),Z5652,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3489,Z6735,Z3489,Z3489⟩⟩,⟨⟨Z778,Z4663,Z778,Z778⟩,⟨Z1871,Z5275,Z1871,Z1871⟩,⟨(R u52 Z2681 52),Z5816,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3716,(R Z6996 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4059 u90 90),(R Z7525 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z4989,Z1088,Z1088⟩,⟨(R u57 Z2093 57),(R Z5393 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2941 57),(R Z6130 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4247,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R Z5092 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5600,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3324,(R Z6454 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z620 u29 29),Z4466,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1675 1),(R Z5197 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2504 u80 80) u128 128),Z5744,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3547,Z6815,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),Z4703,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5293,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2749,(R Z5841 u114 114),Z2749,Z2749⟩,⟨Z3753,(R Z7097 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3805,Z7241,(R u1 Z9 1)⟩,⟨Z926,(R Z4918 u84 84),Z926,Z926⟩,⟨Z1965,(R Z5322 u90 90),Z1965,Z1965⟩,⟨Z2827,Z5870,Z2827,Z2827⟩⟩,⟨⟨Z268,Z4118,(R Z7598 u95 95),Z268⟩,⟨(R u7 Z1135 7),Z5038,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5413 u90 90),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z6222,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4298 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R Z5143 u84 84),Z1377,Z1377⟩,⟨(R u126 Z2390 126),Z5621,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,(R Z6566 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u30 Z666 30),Z4586,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1739 100),Z5219,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u52 Z2616 52),Z5779,(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3635,Z6895,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R Z7394 u108 108),(R u65 Z32 65)⟩,⟨Z976,(R Z4937 u90 90),Z976,Z976⟩,⟨(R u7 Z1993 7),(R Z5364 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2858,Z6010,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4167 u84 84) u114 114),(R Z7729 u108 108),(R u7 Z304 7)⟩,⟨Z1182,(R Z5058 u84 84),Z1182,Z1182⟩,⟨Z2210,(R Z5467 u114 114),Z2210,Z2210⟩,⟨(R u121 Z3058 121),(R Z6326 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,Z4338,Z493,Z493⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R Z5165 u84 84),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨Z2425,(R Z5639 u114 114),Z2425,Z2425⟩,⟨Z3441,(R Z6658 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),Z4631,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1805,Z5260,Z1805,Z1805⟩,⟨(R Z2662 u116 116),Z5798,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3677,(R Z6940 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R (R Z7485 u80 80) u108 108),(R u65 Z64 65)⟩,⟨(R u93 Z1058 93),(R Z4960 u114 114),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2070,(R Z5381 u90 90),Z2070,Z2070⟩,⟨(R (R Z2902 u54 54) u64 64),Z6078,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4222,(R (R Z7783 u95 95) u108 108),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨Z1224,(R (R Z5078 u84 84) u90 90),Z1224,Z1224⟩,⟨Z2245,(R Z5497 u114 114),Z2245,Z2245⟩,⟨(R (R Z3233 u61 61) u64 64),Z6398,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z545,Z4442,Z545,Z545⟩,⟨Z1578,(R Z5183 u84 84),Z1578,Z1578⟩,⟨(R Z2453 u103 103),Z5714,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3500,(R Z6764 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z783 u12 12),(R Z4675 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1885,(R Z5279 u114 114),Z1885,Z1885⟩,⟨(R u52 (R Z2690 u36 36) 52),(R Z5823 u114 114),(R u52 (R Z2690 u36 36) 52),(R u52 (R Z2690 u36 36) 52)⟩,⟨Z3725,(R Z7023 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4078,(R Z7553 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,Z5014,Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R (R Z5397 u90 90) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6146,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4262 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1296,(R Z5097 u84 84),Z1296,Z1296⟩,⟨Z2330,Z5605,Z2330,Z2330⟩,⟨Z3335,(R Z6494 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u93 Z628 93),(R Z4531 u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1695 65),(R Z5201 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z5753,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z6836,Z3564,Z3564⟩⟩,⟨⟨Z864,Z4714,Z864,Z864⟩,⟨Z1931,Z5297,Z1931,Z1931⟩,⟨Z2761,Z5848,Z2761,Z2761⟩,⟨Z3758,(R Z7159 u108 108),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,Z7275,(R u1 Z15 1)⟩,⟨Z942,Z4922,Z942,Z942⟩,⟨Z1971,(R Z5341 u90 90),Z1971,Z1971⟩,⟨Z2834,Z5962,Z2834,Z2834⟩⟩,⟨⟨Z288,(R (R Z4127 u84 84) u90 90),Z7615,Z288⟩,⟨(R u7 Z1143 7),(R Z5043 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2183 u108 108),(R Z5417 u90 90),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3030 57),(R Z6254 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z459,(R Z4305 u90 90),Z459,Z459⟩,⟨(R Z1389 u95 95),(R (R Z5151 u84 84) u114 114),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2396,Z5625,Z2396,Z2396⟩,⟨Z3390,(R (R Z6586 u95 95) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z687,Z4595,Z687,Z687⟩,⟨(R u100 Z1753 100),Z5237,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2625,Z5783,Z2625,Z2625⟩,⟨Z3644,Z6900,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R (R Z7413 u28 28) u80 80),(R u1 Z36 1)⟩,⟨(R u52 Z983 52),(R Z4943 u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2030,(R Z5369 u90 90),Z2030,Z2030⟩,⟨Z2866,Z6030,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z309 7),(R Z4179 u84 84),(R (R Z7744 u28 28) u108 108),(R u7 Z309 7)⟩,⟨Z1193,(R Z5064 u84 84),Z1193,Z1193⟩,⟨Z2228,Z5476,Z2228,Z2228⟩,⟨Z3071,(R Z6346 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R Z515 u12 12),Z4358,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5170 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2431,Z5643,Z2431,Z2431⟩,⟨Z3447,(R Z6690 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),Z4642,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1851 100),Z5267,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u52 Z2667 52),(R Z5804 u114 114),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3692,(R Z6961 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3899,Z7496,(R u65 Z68 65)⟩,⟨(R Z1072 u69 69),Z4981,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u100 Z2074 100),(R Z5385 u90 90),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2920,Z6098,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z337 7),(R Z4231 u114 114),(R Z7812 u108 108),(R u7 Z337 7)⟩,⟨(R Z1231 u84 84),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2266 u12 12) u36 36),Z5503,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6414 u95 95),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z586 76),Z4450,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1653 u80 80) u94 94) u95 95),(R Z5187 u84 84),(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z1653 u80 80) u94 94) u95 95)⟩,⟨Z2463,Z5722,Z2463,Z2463⟩,⟨Z3506,Z6795,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z823 1),(R Z4683 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z5284,Z1902,Z1902⟩,⟨Z2731,Z5830,Z2731,Z2731⟩,⟨Z3732,(R Z7033 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4086,(R Z7579 u95 95),(R (R Z163 u12 12) u36 36)⟩,⟨Z1112,Z5019,Z1112,Z1112⟩,⟨(R u121 Z2123 121),(R Z5401 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2953 121),Z6166,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4275 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1352,(R Z5117 u84 84),Z1352,Z1352⟩,⟨Z2339,Z5609,Z2339,Z2339⟩,⟨Z3351,Z6510,Z3351,Z3351⟩⟩,⟨⟨(R u93 Z635 93),Z4551,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1703 65),(R Z5205 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z5758,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,(R Z6878 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z879,Z4723,Z879,Z879⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5301 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2769 u125 125),(R Z5854 u114 114),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3762,(R Z7169 u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R Z7289 u108 108),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),Z4928,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1975,(R Z5345 u90 90),Z1975,Z1975⟩,⟨Z2842,Z5978,Z2842,Z2842⟩⟩,⟨⟨Z292,(R Z4147 u84 84),(R Z7639 u108 108),Z292⟩,⟨(R u7 Z1149 7),Z5048,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2188 u108 108),Z5439,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u57 Z3034 57),(R Z6294 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4311 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1393 u95 95),(R Z5156 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2406,Z5630,Z2406,Z2406⟩,⟨Z3417,(R Z6614 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4607,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1787 u36 36),(R Z5241 u114 114),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2652,Z5788,Z2652,Z2652⟩,⟨Z3651,Z6921,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R (R Z7446 u28 28) u80 80),(R u1 Z40 1)⟩,⟨(R Z1044 u29 29),(R Z4947 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2045,(R Z5373 u90 90),Z2045,Z2045⟩,⟨(R Z2875 u103 103),Z6046,(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4187 u84 84),(R Z7754 u28 28),(R u7 Z316 7)⟩,⟨Z1205,(R Z5068 u84 84),Z1205,Z1205⟩,⟨Z2235,(R Z5482 u114 114),Z2235,Z2235⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z6362 u28 28),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),Z4426,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5175 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2439,Z5647,Z2439,Z2439⟩,⟨Z3471,(R Z6716 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),(R Z4651 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5271 u114 114),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u52 Z2673 52),Z5809,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3708,Z6987,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z87,Z3967,Z7506,Z87⟩,⟨Z1079,(R Z4985 u114 114),Z1079,Z1079⟩,⟨Z2083,(R Z5389 u90 90),Z2083,Z2083⟩,⟨(R (R Z2929 u116 116) u128 128),Z6114,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4238,Z7834,(R u7 Z341 7)⟩,⟨Z1235,(R (R Z5086 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2310,Z5507,Z2310,Z2310⟩,⟨Z3318,(R Z6434 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4458,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1659,(R Z5191 u84 84),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),Z5733,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3524,Z6807,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z845 65),Z4695,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5289,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5836,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3738,(R Z7068 u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4099 u114 114),(R (R Z7588 u28 28) u95 95),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1121,(R Z5023 u114 114),Z1121,Z1121⟩,⟨Z2131,(R (R Z5405 u90 90) u114 114),Z2131,Z2131⟩,⟨(R u121 Z2961 121),Z6186,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4282 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R (R Z5121 u84 84) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u125 125),Z5613,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3357,Z6530,Z3357,Z3357⟩⟩,⟨⟨(R Z647 u69 69),Z4563,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1720,Z5211,Z1720,Z1720⟩,⟨(R u121 Z2548 121),(R Z5768 u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3606,Z6887,Z3606,Z3606⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4905 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1953,Z5309,Z1953,Z1953⟩,⟨(R u126 Z2806 126),(R Z5858 u114 114),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3778,Z7216,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,Z7224,(R u1 Z5 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4914 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1960,(R Z5318 u90 90),Z1960,Z1960⟩,⟨(R Z2821 u114 114),Z5867,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4110,(R (R Z7593 u28 28) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),Z5034,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5410 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6206,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4294 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,(R Z5139 u84 84),Z1370,Z1370⟩,⟨(R u126 Z2384 126),Z5618,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3376,(R Z6550 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u30 Z660 30),Z4578,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1735 u36 36),(R Z5216 u114 114),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u52 Z2576 52),(R Z5776 u114 114),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3620,(R Z6892 u95 95),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3831,(R (R Z7358 u28 28) u108 108),(R u65 Z26 65)⟩,⟨Z971,Z4934,Z971,Z971⟩,⟨(R u7 Z1987 7),(R Z5350 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2853,Z5998,Z2853,Z2853⟩⟩,⟨⟨(R Z297 u69 69),(R Z4162 u84 84),Z7715,(R Z297 u69 69)⟩,⟨(R u71 Z1171 71),Z5055,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2200,Z5459,Z2200,Z2200⟩,⟨(R u121 Z3055 121),(R (R Z6314 u80 80) u95 95),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4331,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5162 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2418,Z5635,Z2418,Z2418⟩,⟨Z3427,Z6642,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),Z4623,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1793 100),Z5246,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2659,Z5794,Z2659,Z2659⟩,⟨Z3672,Z6929,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R Z7476 u80 80),(R u1 Z45 1)⟩,⟨Z1053,Z4953,Z1053,Z1053⟩,⟨(R u100 Z2067 100),(R Z5378 u90 90),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u52 Z2885 52),(R Z6066 u95 95),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z327 71),Z4214,(R (R Z7778 u95 95) u108 108),(R u71 Z327 71)⟩,⟨Z1217,(R (R Z5073 u84 84) u90 90),Z1217,Z1217⟩,⟨(R Z2240 u108 108),(R Z5494 u114 114),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3211,Z6382,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z529 76),Z4438,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1571,(R (R Z5180 u84 84) u114 114),Z1571,Z1571⟩,⟨(R Z2449 u103 103),Z5708,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3491,Z6737,Z3491,Z3491⟩⟩,⟨⟨(R Z779 u12 12),Z4666,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1873,Z5276,Z1873,Z1873⟩,⟨(R u52 Z2684 52),(R Z5817 u114 114),(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨Z3718,(R (R Z6997 u28 28) u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4062,(R (R Z7527 u28 28) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1093 30),Z4990,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u57 Z2095 57),(R Z5394 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),(R Z6134 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4251,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R Z5093 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2321 u61 61),Z5601,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3325,(R Z6458 u95 95),Z3325,Z3325⟩⟩,⟨⟨Z621,Z4467,Z621,Z621⟩,⟨(R u65 Z1689 65),(R Z5198 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z5745,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨Z3548,(R Z6829 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z854 65),Z4706,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z5294,Z1924,Z1924⟩,⟨Z2755,(R Z5842 u114 114),Z2755,Z2755⟩,⟨Z3754,(R Z7114 u108 108),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R Z7244 u108 108),(R u1 Z12 1)⟩,⟨Z935,(R Z4919 u84 84),Z935,Z935⟩,⟨Z1966,(R Z5323 u90 90),Z1966,Z1966⟩,⟨Z2830,Z5872,Z2830,Z2830⟩⟩,⟨⟨Z269,(R Z4123 u84 84),(R (R Z7601 u95 95) u108 108),Z269⟩,⟨(R u7 Z1137 7),Z5039,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2167,(R Z5414 u90 90),Z2167,Z2167⟩,⟨(R u57 Z3021 57),Z6230,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,(R Z4299 u90 90),Z436,Z436⟩,⟨Z1381,(R Z5146 u84 84),Z1381,Z1381⟩,⟨(R u126 Z2391 126),Z5622,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,(R Z6570 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u30 Z669 30),Z4587,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u100 Z1740 100),Z5220,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u52 Z2619 52),Z5780,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3637,Z6896,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R Z7398 u80 80),(R u65 Z33 65)⟩,⟨(R u52 Z977 52),(R Z4939 u90 90),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1995 7),(R Z5365 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2860,(R Z6014 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z305 7),(R Z4170 u84 84),(R (R (R Z7737 u28 28) u95 95) u108 108),(R u7 Z305 7)⟩,⟨Z1187,(R Z5060 u84 84),Z1187,Z1187⟩,⟨Z2212,Z5468,Z2212,Z2212⟩,⟨(R u121 Z3059 121),(R Z6330 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z509,Z4342,Z509,Z509⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R Z5166 u84 84) u114 114),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨Z2426,(R Z5640 u114 114),Z2426,Z2426⟩,⟨Z3443,(R Z6674 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),Z4635,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u103 103),Z5261,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2663 u116 116),Z5799,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3689,(R Z6949 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,Z7490,(R u65 Z65 65)⟩,⟨(R u93 Z1060 93),Z4962,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2071,(R Z5382 u90 90),Z2071,Z2071⟩,⟨Z2907,Z6082,Z2907,Z2907⟩⟩,⟨⟨Z334,Z4223,(R (R Z7787 u95 95) u108 108),Z334⟩,⟨Z1228,(R (R Z5079 u84 84) u90 90),Z1228,Z1228⟩,⟨Z2248,Z5500,Z2248,Z2248⟩,⟨(R (R Z3234 u61 61) u64 64),Z6402,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4443,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1579 u29 29),(R Z5184 u84 84),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2454,Z5715,Z2454,Z2454⟩,⟨Z3501,(R Z6779 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z811,(R Z4679 u114 114),Z811,Z811⟩,⟨Z1893,Z5281,Z1893,Z1893⟩,⟨(R u52 (R Z2691 u36 36) 52),(R Z5825 u114 114),(R u52 (R Z2691 u36 36) 52),(R u52 (R Z2691 u36 36) 52)⟩,⟨Z3726,Z7024,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4079,(R Z7561 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1106,(R Z5015 u114 114),Z1106,Z1106⟩,⟨(R u121 Z2117 121),(R Z5398 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2949 121),Z6150,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4263 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u30 Z1305 30),(R Z5098 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2332,Z5606,Z2332,Z2332⟩,⟨Z3337,(R Z6498 u95 95),Z3337,Z3337⟩⟩,⟨⟨Z629,Z4535,Z629,Z629⟩,⟨(R u65 Z1698 65),(R (R Z5202 u90 90) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z5754,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,(R (R Z6844 u28 28) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z866,Z4715,Z866,Z866⟩,⟨Z1937,(R Z5298 u114 114),Z1937,Z1937⟩,⟨Z2764,Z5850,Z2764,Z2764⟩,⟨Z3759,Z7160,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R Z7279 u108 108),(R u1 Z16 1)⟩,⟨Z943,Z4924,Z943,Z943⟩,⟨Z1972,(R Z5342 u90 90),Z1972,Z1972⟩,⟨Z2836,Z5966,Z2836,Z2836⟩⟩,⟨⟨Z289,(R Z4130 u84 84),(R Z7619 u108 108),Z289⟩,⟨(R u7 Z1145 7),(R Z5044 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2185 u108 108),Z5434,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3031 57),Z6262,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z460,(R Z4306 u90 90),Z460,Z460⟩,⟨(R Z1390 u95 95),(R Z5152 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2401,(R Z5626 u114 114),Z2401,Z2401⟩,⟨Z3412,(R Z6590 u95 95),Z3412,Z3412⟩⟩,⟨⟨Z696,(R Z4598 u114 114),Z696,Z696⟩,⟨(R Z1763 u114 114),Z5238,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2629,Z5785,Z2629,Z2629⟩,⟨Z3645,Z6910,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R Z7418 u80 80),(R u1 Z37 1)⟩,⟨(R u52 Z986 52),(R Z4944 u90 90),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2032,(R Z5370 u90 90),Z2032,Z2032⟩,⟨Z2869,Z6034,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z310 7),(R Z4182 u84 84),(R Z7747 u28 28),(R u7 Z310 7)⟩,⟨Z1195,(R Z5065 u84 84),Z1195,Z1195⟩,⟨Z2230,Z5478,Z2230,Z2230⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6350,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4359,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5171 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2433,Z5644,Z2433,Z2433⟩,⟨Z3449,(R Z6698 u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z725 7),Z4646,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1857 100),Z5268,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u52 Z2668 52),(R Z5805 u114 114),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3694,Z6976,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3911 u90 90),(R Z7497 u108 108),(R u65 Z69 65)⟩,⟨Z1076,Z4982,Z1076,Z1076⟩,⟨(R u100 Z2075 100),(R Z5386 u90 90),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6102,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4234,(R Z7819 u108 108),(R u7 Z338 7)⟩,⟨Z1232,(R (R Z5083 u84 84) u90 90),Z1232,Z1232⟩,⟨(R (R Z2267 u12 12) u36 36),Z5504,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z6418,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4451,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5188 u84 84),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2472,Z5723,Z2472,Z2472⟩,⟨Z3517,(R Z6796 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z827 1),(R Z4686 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1903,Z5285,Z1903,Z1903⟩,⟨Z2735,Z5832,Z2735,Z2735⟩,⟨Z3733,(R Z7049 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4094,Z7581,(R Z164 u36 36)⟩,⟨Z1114,Z5020,Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R Z5402 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),(R Z6174 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4278 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1353,(R Z5118 u84 84),Z1353,Z1353⟩,⟨(R Z2342 u125 125),Z5610,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3352,Z6514,Z3352,Z3352⟩⟩,⟨⟨(R u93 Z637 93),Z4554,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1704 65),(R Z5206 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2522 57),Z5759,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3574,Z6884,Z3574,Z3574⟩⟩,⟨⟨Z882,Z4727,Z882,Z882⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5302 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2770 u125 125),(R Z5855 u114 114),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3763,Z7202,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R Z7293 u80 80),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z4930,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1976,(R (R Z5346 u90 90) u114 114),Z1976,Z1976⟩,⟨Z2843,Z5982,Z2843,Z2843⟩⟩,⟨⟨Z293,(R Z4150 u84 84),(R Z7669 u108 108),Z293⟩,⟨(R u71 Z1158 71),Z5049,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,Z5440,Z2189,Z2189⟩,⟨(R u121 Z3045 121),(R Z6298 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4318,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1426 76),(R Z5157 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2407,Z5631,Z2407,Z2407⟩,⟨Z3420,Z6618,Z3420,Z3420⟩⟩,⟨⟨(R Z703 u94 94),Z4610,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1788 u36 36),Z5242,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2655,Z5789,Z2655,Z2655⟩,⟨Z3661,Z6925,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R Z7463 u80 80),(R u1 Z41 1)⟩,⟨Z1046,(R Z4948 u90 90),Z1046,Z1046⟩,⟨(R Z2052 u36 36),(R Z5374 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2876 u103 103),Z6050,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4190 u90 90),(R (R Z7755 u28 28) u108 108),(R u7 Z317 7)⟩,⟨Z1206,(R Z5069 u84 84),Z1206,Z1206⟩,⟨(R Z2236 u108 108),Z5486,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3204 126),(R Z6366 u95 95),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4427,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5176 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2440,Z5648,Z2440,Z2440⟩,⟨Z3472,Z6726,Z3472,Z3472⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),Z4654,(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5272,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u52 Z2675 52),Z5811,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3710,(R Z6988 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,(R Z4050 u84 84),(R Z7508 u108 108),Z88⟩,⟨(R u30 Z1081 30),Z4986,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u57 Z2086 57),(R Z5390 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6118,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4239,(R Z7837 u108 108),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R (R Z5087 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5508,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3319,Z6438,Z3319,Z3319⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),Z4459,(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨(R u1 Z1663 1),(R Z5192 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,Z5736,Z2482,Z2482⟩,⟨Z3534,(R Z6808 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z847 65),Z4698,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5290,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5837,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3739,(R Z7077 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4102,(R Z7589 u28 28),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1123 u94 94),Z5027,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,(R (R Z5406 u90 90) u114 114),Z2136,Z2136⟩,⟨(R u121 Z2962 121),Z6190,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4283 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R Z5122 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2347 u125 125),Z5614,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3359,(R (R Z6534 u28 28) u95 95),Z3359,Z3359⟩⟩,⟨⟨Z652,(R Z4566 u114 114),Z652,Z652⟩,⟨Z1729,Z5212,Z1729,Z1729⟩,⟨(R u121 Z2550 121),Z5769,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3609,Z6888,Z3609,Z3609⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4906 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1954,Z5310,Z1954,Z1954⟩,⟨(R u126 Z2807 126),(R Z5860 u114 114),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3780,(R Z7217 u28 28),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,Z7231,(R u1 Z6 1)⟩,⟨Z922,(R (R Z4915 u84 84) u114 114),Z922,Z922⟩,⟨Z1962,(R Z5319 u90 90),Z1962,Z1962⟩,⟨Z2825,Z5868,Z2825,Z2825⟩⟩,⟨⟨Z247,Z4111,(R Z7594 u28 28),Z247⟩,⟨Z1129,(R Z5036 u114 114),Z1129,Z1129⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5411 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3018,Z6214,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),(R Z4295 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R Z5141 u84 84),Z1375,Z1375⟩,⟨(R u126 Z2386 126),(R Z5619 u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,(R (R Z6554 u28 28) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z663,Z4579,Z663,Z663⟩,⟨(R Z1736 u36 36),Z5217,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5777 u114 114),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3632,Z6893,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R Z7384 u108 108),(R u65 Z27 65)⟩,⟨Z973,Z4935,Z973,Z973⟩,⟨(R u7 Z1990 7),(R Z5351 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2855,Z6002,Z2855,Z2855⟩⟩,⟨⟨(R Z298 u69 69),(R Z4163 u84 84),(R Z7719 u108 108),(R Z298 u69 69)⟩,⟨(R u71 Z1174 71),Z5056,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2204,Z5462,Z2204,Z2204⟩,⟨(R u121 Z3056 121),(R Z6318 u80 80),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z484,Z4334,Z484,Z484⟩,⟨(R u93 Z1490 93),(R Z5163 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2422,Z5636,Z2422,Z2422⟩,⟨Z3428,Z6650,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),(R Z4627 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1794 100),Z5258,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2660 u116 116),(R Z5796 u114 114),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3674,Z6931,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R (R Z7479 u80 80) u108 108),(R u65 Z62 65)⟩,⟨(R u93 Z1054 93),Z4958,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u100 Z2068 100),(R Z5379 u90 90),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2888,Z6070,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z328 71),Z4215,(R Z7779 u95 95),(R u71 Z328 71)⟩,⟨Z1222,(R (R Z5075 u84 84) u90 90),Z1222,Z1222⟩,⟨Z2241,(R Z5495 u114 114),Z2241,Z2241⟩,⟨Z3231,(R Z6386 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z531,Z4439,Z531,Z531⟩,⟨(R Z1574 u29 29),(R (R Z5181 u84 84) u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2451 u103 103),Z5710,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3495,Z6750,Z3495,Z3495⟩⟩,⟨⟨(R Z780 u12 12),Z4670,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1874,Z5277,Z1874,Z1874⟩,⟨(R u52 (R Z2687 u36 36) 52),Z5820,(R u52 (R Z2687 u36 36) 52),(R u52 (R Z2687 u36 36) 52)⟩,⟨Z3719,(R Z7003 u95 95),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4070,(R Z7530 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1099 u54 54),Z5012,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2099 57),(R Z5395 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2946 57),Z6138,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4254 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5095 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2323,(R Z5602 u114 114),Z2323,Z2323⟩,⟨Z3326,(R Z6478 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z625 u29 29),Z4523,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1692 65),(R Z5199 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z5750,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,⟨Z3550,(R Z6830 u95 95),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z856 65),Z4707,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,Z5295,Z1925,Z1925⟩,⟨Z2757,Z5845,Z2757,Z2757⟩,⟨Z3756,(R Z7124 u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3808,Z7245,(R u1 Z13 1)⟩,⟨Z938,(R Z4920 u84 84),Z938,Z938⟩,⟨Z1968,(R Z5324 u90 90),Z1968,Z1968⟩,⟨Z2832,Z5954,Z2832,Z2832⟩⟩,⟨⟨Z270,(R (R Z4125 u84 84) u90 90),(R Z7604 u95 95),Z270⟩,⟨(R u7 Z1139 7),Z5040,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,(R Z5415 u90 90),Z2171,Z2171⟩,⟨(R u57 Z3022 57),(R Z6234 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,(R Z4302 u90 90),Z440,Z440⟩,⟨Z1387,(R Z5148 u84 84),Z1387,Z1387⟩,⟨(R u126 Z2393 126),Z5623,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,(R Z6574 u95 95),Z3386,Z3386⟩⟩,⟨⟨Z683,Z4590,Z683,Z683⟩,⟨(R u100 Z1749 100),Z5221,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u52 Z2620 52),Z5781,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3641,(R Z6897 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3841,(R (R Z7407 u80 80) u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨(R u52 Z980 52),(R Z4941 u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1996 7),(R Z5366 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2862,Z6018,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z306 7),(R Z4171 u84 84),(R Z7742 u28 28),(R u7 Z306 7)⟩,⟨Z1189,(R Z5062 u84 84),Z1189,Z1189⟩,⟨Z2213,Z5471,Z2213,Z2213⟩,⟨(R u121 Z3060 121),(R (R Z6334 u80 80) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z512,Z4343,Z512,Z512⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5167 u84 84),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2428,(R Z5641 u114 114),Z2428,Z2428⟩,⟨Z3445,Z6678,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),Z4639,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1845 100),(R Z5262 u114 114),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2664 u116 116),Z5800,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3690,Z6953,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R Z7491 u28 28),(R u65 Z66 65)⟩,⟨(R u93 Z1064 93),Z4964,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2072,(R Z5383 u90 90),Z2072,Z2072⟩,⟨Z2908,(R Z6086 u108 108),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z335 7),Z4227,(R (R Z7791 u95 95) u108 108),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),(R (R Z5080 u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,Z5501,Z2254,Z2254⟩,⟨(R (R Z3235 u61 61) u64 64),Z6406,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4446 u114 114),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1606,(R Z5185 u84 84),Z1606,Z1606⟩,⟨Z2459,Z5718,Z2459,Z2459⟩,⟨Z3503,(R Z6780 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z814 1),(R Z4681 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z5282,Z1894,Z1894⟩,⟨(R u52 (R Z2692 u36 36) 52),(R Z5826 u114 114),(R u52 (R Z2692 u36 36) 52),(R u52 (R Z2692 u36 36) 52)⟩,⟨Z3727,Z7026,Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z141,Z4082,(R Z7568 u28 28),Z141⟩,⟨Z1108,Z5017,Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z5399 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2951 121),(R Z6154 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4271 u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5099 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2334,Z5607,Z2334,Z2334⟩,⟨Z3339,Z6502,Z3339,Z3339⟩⟩,⟨⟨(R u93 Z631 93),Z4539,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1700 65),(R Z5203 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2515 57),(R Z5755 u114 114),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3568,Z6866,Z3568,Z3568⟩⟩,⟨⟨Z875,Z4719,Z875,Z875⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5299 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),Z5851,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3760,(R Z7163 u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R Z7283 u108 108),(R u1 Z17 1)⟩,⟨Z958,Z4926,Z958,Z958⟩,⟨Z1973,(R Z5343 u90 90),Z1973,Z1973⟩,⟨Z2839,(R Z5970 u80 80),Z2839,Z2839⟩⟩,⟨⟨Z290,(R Z4131 u84 84),(R Z7627 u108 108),Z290⟩,⟨(R u7 Z1146 7),(R Z5045 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2186 u108 108),(R Z5437 u114 114),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3032 57),Z6274,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4307 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1391,(R Z5154 u84 84),Z1391,Z1391⟩,⟨Z2402,Z5627,Z2402,Z2402⟩,⟨Z3413,Z6602,Z3413,Z3413⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4602,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1765,Z5239,Z1765,Z1765⟩,⟨Z2632,Z5786,Z2632,Z2632⟩,⟨Z3647,(R Z6913 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R Z7420 u80 80),(R u1 Z38 1)⟩,⟨(R u52 Z989 52),(R Z4945 u90 90),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2033,(R Z5371 u90 90),Z2033,Z2033⟩,⟨(R Z2872 u103 103),Z6038,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4183 u84 84),(R Z7751 u28 28),(R u7 Z314 7)⟩,⟨Z1200,(R Z5066 u84 84),Z1200,Z1200⟩,⟨Z2232,Z5479,Z2232,Z2232⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6354,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),Z4362,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5172 u84 84) u114 114),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2434,Z5645,Z2434,Z2434⟩,⟨Z3469,Z6713,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z742 71),Z4647,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z5269,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u52 Z2670 52),(R Z5806 u114 114),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3696,(R Z6978 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3923,Z7498,(R u65 Z70 65)⟩,⟨Z1077,Z4983,Z1077,Z1077⟩,⟨Z2076,(R Z5387 u90 90),Z2076,Z2076⟩,⟨(R (R Z2926 u116 116) u128 128),Z6106,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4235,(R Z7827 u108 108),(R u7 Z339 7)⟩,⟨(R Z1233 u84 84),(R (R Z5084 u84 84) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2268 u12 12) u36 36),Z5505,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z6422,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),Z4454,(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R Z5189 u84 84),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5731,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3519,Z6801,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R Z4687 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1905,(R Z5286 u114 114),Z1905,Z1905⟩,⟨Z2738,Z5833,Z2738,Z2738⟩,⟨Z3735,Z7054,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4095,(R Z7584 u108 108),(R (R Z165 u12 12) u36 36)⟩,⟨Z1115,Z5021,Z1115,Z1115⟩,⟨(R u121 Z2126 121),(R (R Z5403 u90 90) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2956 121),Z6178,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4279 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1358,(R Z5119 u84 84),Z1358,Z1358⟩,⟨(R Z2344 u125 125),(R Z5611 u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3353,(R Z6518 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u93 Z641 93),Z4558,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1706,(R Z5207 u90 90),Z1706,Z1706⟩,⟨(R u121 Z2544 121),Z5761,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3575,Z6885,Z3575,Z3575⟩⟩,⟨⟨Z885,Z4730,Z885,Z885⟩,⟨Z1951,Z5305,Z1951,Z1951⟩,⟨(R Z2771 u125 125),(R Z5856 u114 114),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3775,Z7208,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R Z7310 u28 28),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z4931 u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5347 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2848,Z5986,Z2848,Z2848⟩⟩,⟨⟨(R Z294 u69 69),(R Z4154 u84 84),(R Z7674 u108 108),(R Z294 u69 69)⟩,⟨(R u71 Z1161 71),Z5051,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,Z5441,Z2194,Z2194⟩,⟨(R u121 Z3046 121),(R Z6302 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z473,Z4325,Z473,Z473⟩,⟨Z1427,(R Z5158 u84 84),Z1427,Z1427⟩,⟨Z2408,(R Z5632 u114 114),Z2408,Z2408⟩,⟨Z3422,Z6626,Z3422,Z3422⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4614,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1789 u36 36),Z5243,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2656,(R Z5790 u114 114),Z2656,Z2656⟩,⟨Z3663,Z6926,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R (R Z7464 u80 80) u108 108),(R u1 Z42 1)⟩,⟨(R Z1047 u29 29),(R Z4949 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2053 u36 36),(R Z5375 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2877 u103 103),Z6054,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4191 u90 90),(R (R Z7759 u28 28) u108 108),(R u71 Z319 71)⟩,⟨Z1207,(R Z5070 u84 84),Z1207,Z1207⟩,⟨(R Z2237 u108 108),(R Z5488 u114 114),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3205 126),Z6370,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z523 76),Z4430,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1558,(R Z5177 u84 84),Z1558,Z1558⟩,⟨Z2443,Z5650,Z2443,Z2443⟩,⟨Z3475,Z6732,Z3475,Z3475⟩⟩,⟨⟨Z761,Z4655,Z761,Z761⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z5273,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u52 Z2677 52),Z5814,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3712,(R Z6993 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,(R Z7512 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z4987,Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R (R Z5391 u90 90) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),Z6122,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4243,(R Z7839 u108 108),(R u7 Z343 7)⟩,⟨(R u57 Z1250 57),(R Z5089 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5598,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3322,Z6446,Z3322,Z3322⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),Z4462,(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨(R u1 Z1666 1),(R Z5193 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z5740 u114 114),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3545,(R Z6809 u95 95),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z849 65),Z4699,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5291,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5838 u114 114),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3750,(R Z7079 u80 80),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4103,(R Z7590 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5030 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2140,(R (R Z5407 u90 90) u114 114),Z2140,Z2140⟩,⟨(R u121 Z2963 121),(R Z6194 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4286 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R Z5124 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),Z5615,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,(R Z6538 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z653,Z4570,Z653,Z653⟩,⟨Z1732,Z5213,Z1732,Z1732⟩,⟨(R u121 Z2551 121),Z5771,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3610,Z6889,Z3610,Z3610⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z4908 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1955,Z5312,Z1955,Z1955⟩,⟨(R u126 Z2812 126),(R Z5861 u114 114),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3782,(R Z7218 u95 95),Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39399 ok39399)
