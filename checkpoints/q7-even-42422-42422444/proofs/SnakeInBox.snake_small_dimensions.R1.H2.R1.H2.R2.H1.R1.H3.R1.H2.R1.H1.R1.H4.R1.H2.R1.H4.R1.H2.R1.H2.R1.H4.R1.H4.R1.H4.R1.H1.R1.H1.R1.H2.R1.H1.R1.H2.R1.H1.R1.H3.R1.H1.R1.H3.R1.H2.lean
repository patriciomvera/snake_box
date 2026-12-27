import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s18323 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94565114265644) (lf 90117) (lf 90117)) (node (lf 16644571318) (lf 855780690384781332) (lf 16644571318) (lf 16644571318)) (lf 13134604257418583777348) (lf 3408255)) (node (node (lf 6346382602072256233604) (lf 1026926275673751616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 98531217821735768226848774) (lf 7305793455477668479024) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 925799) (lf 864785690750451736)) (node (node (lf 10671595675) (lf 136347495825494) (lf 10671595675) (lf 10671595675)) (lf 8707854109071898083468) (lf 3514795) (lf 918820093407363100)) (node (node (lf 1035927981061849222) (lf 7305793433487435923464) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 16644735176) (lf 3293515) (lf 13691076684))) (node (node (node (lf 1204363) (lf 7822338321638029361206) (lf 1204363) (lf 1204363)) (node (lf 12953575599) (lf 792716001010778134) (lf 12953575599) (lf 12953575599)) (lf 127008828350631) (lf 15435874315)) (node (node (lf 1433735) (lf 9150620998433449492552) (lf 1433735) (lf 1433735)) (lf 57729259986953) (lf 811059) (lf 1026932871938015256)) (node (node (lf 2214846491) (lf 123152819372128) (lf 2214846491) (lf 2214846491)) (lf 14966972619) (lf 3227925) (lf 1026906484061798428)) (node (node (lf 15906250925) (lf 792710503452540940) (lf 15906250925) (lf 15906250925)) (lf 6241820749) (lf 3391835) (lf 15033172058))) (node (node (node (lf 13221601413) (lf 1026920777712959542) (lf 13221601413) (lf 13221601413)) (node (lf 13356277955) (lf 8560172038198548529174) (lf 13356277955) (lf 13356277955)) (lf 62129454227529) (lf 7114244107)) (node (node (lf 9731940489) (lf 1026932872340865100) (lf 9731940489) (lf 9731940489)) (lf 13490495625) (lf 7986667575) (lf 1117015860944044056)) (node (node (lf 53330676293663) (lf 7231754255613330292744) (lf 53330676293663) (lf 53330676293663)) (lf 123709085556937) (lf 3260711) (lf 105565330604086)) (node (node (lf 11879702695) (lf 891789696731185164) (lf 11879702695) (lf 11879702695)) (lf 15034212558) (lf 3309929) (lf 15435956326))) (node (node (node (lf 109960357789828) (lf 1008911876090413120) (lf 109960357789828) (lf 109960357789828)) (node (lf 125908377182403) (lf 936857579513495584) (lf 125908377182403) (lf 125908377182403)) (lf 1941613) (lf 1026906483658555416)) (node (node (lf 47832447000599) (lf 1117009263874408532) (lf 47832447000599) (lf 47832447000599)) (lf 59928820162635) (lf 2105581) (lf 126454307012636)) (node (node (lf 1417379) (lf 8559964864919107715080) (lf 1417379) (lf 1417379)) (lf 1744981) (lf 3350935) (lf 12885639232)) (node (node (lf 105564995960976) (lf 8191291194421656813580) (lf 105564995960976) (lf 105564995960976)) (lf 1153045214564942032) (lf 3424633) (lf 918828887755554860)))) (node (node (node (node (lf 155659) (lf 1008900882047959084) (lf 155659) (lf 155659)) (node (lf 12752076954) (lf 891817184522125332) (lf 12752076954) (lf 12752076954)) (lf 15638241477) (lf 196619)) (node (node (lf 647185) (lf 1116998268758081600) (lf 647185) (lf 647185)) (node (lf 127007486173379) (lf 7674728344649111994430) (lf 127007486173379) (lf 127007486173379)) (lf 13503521123394619293742) (lf 94565516541976)) (node (node (lf 18143888236565) (lf 123152819290202) (lf 18143888236565) (lf 18143888236565)) (lf 6376005711) (lf 3227913) (lf 1008892084881113116)) (node (node (lf 90068884478223274941366282) (lf 7674737322161552801800) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12765570287955625000986) (lf 3244369) (lf 123159530176596))) (node (node (node (lf 1597587) (lf 8265096208204882935862) (lf 1597587) (lf 1597587)) (node (lf 1581121) (lf 1044917583901622294) (lf 1581121) (lf 1581121)) (lf 1044962122311188646) (lf 917511)) (node (node (lf 1695919) (lf 8412670172889455689804) (lf 1695919) (lf 1695919)) (lf 57729796874249) (lf 1859795) (lf 116555346771992)) (node (node (lf 2080595991) (lf 9150621013826612281444) (lf 2080595991) (lf 2080595991)) (lf 62128917192783) (lf 3293463) (lf 1116978477548830748)) (node (node (lf 1433647) (lf 909804095509004300) (lf 1433647) (lf 1433647)) (lf 15101305037) (lf 3318163) (lf 917594))) (node (node (node (lf 319495) (lf 900825485704495168) (lf 319495) (lf 319495)) (node (lf 13624729795) (lf 8560226081394077073430) (lf 13624729795) (lf 13624729795)) (lf 13282196226605860044872) (lf 123154362876000)) (node (node (lf 14026940553) (lf 1117004865827897420) (lf 14026940553) (lf 14026940553)) (lf 15638012041) (lf 2039929) (lf 7517061144)) (node (node (lf 53328528744465) (lf 74768938336264) (lf 53328528744465) (lf 53328528744465)) (lf 941365585509941392) (lf 3244331) (lf 12214517814)) (node (node (lf 12819226791) (lf 7010510422517748121612) (lf 12819226791) (lf 12819226791)) (lf 123160269275294) (lf 3441003) (lf 16643981424))) (node (node (node (lf 352267) (lf 1116998268757917760) (lf 352267) (lf 352267)) (node (lf 117111478853765) (lf 1044949469739221024) (lf 117111478853765) (lf 117111478853765)) (lf 7315742765) (lf 11543085080)) (node (node (lf 84023517546408279781031942) (lf 7114276950) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 100344827939109294114947084) (lf 778303) (lf 7084324429206577840156)) (node (node (lf 1876141) (lf 882780298318970888) (lf 1876141) (lf 1876141)) (lf 14295916741) (lf 3506497) (lf 136352327729216)) (node (node (lf 11437512784544503578646) (lf 891795194289242132) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6778806339) (lf 3539321) (lf 918828889097732140)))) (node (node (node (node (lf 548883) (lf 1035922479812231212) (lf 548883) (lf 548883)) (node (lf 4094009373) (lf 909834881834975252) (lf 4094009373) (lf 4094009373)) (lf 7047274567) (lf 12214919222)) (node (node (lf 1187975) (lf 109958679674952) (lf 1187975) (lf 1187975)) (node (lf 1035941177416278150) (lf 8560226103384309628990) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 62129722695729) (lf 1008911876090232856)) (node (node (lf 18143888187405) (lf 126450951569498) (lf 18143888187405) (lf 18143888187405)) (lf 647243) (lf 3178765) (lf 85769021243420)) (node (node (lf 783720904639398026) (lf 8191291192222633558024) (lf 783720904639398026) (lf 783720904639398026)) (lf 1810525) (lf 3424597) (lf 136353669906516))) (node (node (node (lf 4630585349) (lf 1116992771199778870) (lf 4630585349) (lf 4630585349)) (node (lf 1441187618913386528) (lf 7674638250666331865110) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1908841) (lf 16643981323)) (node (node (lf 3288473613) (lf 1026932871938097228) (lf 3288473613) (lf 3288473613)) (lf 14027399367) (lf 958549) (lf 123151745499160)) (node (node (lf 6375596055) (lf 126451354255462) (lf 6375596055) (lf 6375596055)) (lf 62128917192777) (lf 3277083) (lf 116559775957036)) (node (node (lf 401455) (lf 7010438364923710062604) (lf 401455) (lf 401455)) (lf 14832738461) (lf 3490145) (lf 15033253984))) (node (node (node (lf 1368199) (lf 918839884214009920) (lf 1368199) (lf 1368199)) (node (lf 15235375299) (lf 891809487940616224) (lf 15235375299) (lf 15235375299)) (lf 136904835899593) (lf 7517061131)) (node (node (lf 1812127763) (lf 116555346821204) (lf 1812127763) (lf 1812127763)) (lf 99740291179273090748661770) (lf 2040055) (lf 100066027552796)) (node (node (lf 1335331) (lf 936823494652624904) (lf 1335331) (lf 1335331)) (lf 1728595) (lf 3178801) (lf 126456051843126)) (node (node (lf 62126769446957) (lf 7674638245168773726220) (lf 62126769446957) (lf 62126769446957)) (lf 1585320401457348688) (lf 3309935) (lf 819749697698054188))) (node (node (node (lf 1400971) (lf 105560633196608) (lf 1400971) (lf 1400971)) (node (lf 125908377182341) (lf 7674701309857208188966) (lf 125908377182341) (lf 125908377182341)) (lf 7315693645) (lf 14227767320)) (node (node (lf 819742003734659206) (lf 1035951066443415638) (lf 819742003734659206) (lf 819742003734659206)) (lf 130306155323589) (lf 17248821441) (lf 819740901605031964)) (node (node (lf 10846928735012479320070) (lf 7231916385199915925512) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12618104422856248672326) (lf 3162439) (lf 126457259802696)) (node (node (lf 12282290327) (lf 882790193923571732) (lf 12282290327) (lf 12282290327)) (lf 15369789603) (lf 3391869) (lf 954857686116761644)))) (node (node (node (node (lf 1335429) (lf 7822284278442500816950) (lf 1335429) (lf 1335429)) (node (lf 4228309039) (lf 936859778536783892) (lf 4228309039) (lf 4228309039)) (lf 128108608643271) (lf 14227767307)) (node (node (lf 1302667) (lf 1026930673720262728) (lf 1302667) (lf 1302667)) (node (lf 57729259987013) (lf 8191291226307494019142) (lf 57729259987013) (lf 57729259987013)) (lf 958547) (lf 105560632983576)) (node (node (lf 120956816408716) (lf 136347495825498) (lf 120956816408716) (lf 120956816408716)) (lf 14027448523) (lf 3244303) (lf 8486511165991677591580)) (node (node (lf 11879686315) (lf 693631310173995020) (lf 11879686315) (lf 11879686315)) (lf 6241869853) (lf 3408215) (lf 15435874390))) (node (node (node (lf 9463472261) (lf 8486511180285328752694) (lf 9463472261) (lf 9463472261)) (node (lf 1597507) (lf 8560145016600784257046) (lf 1597507) (lf 1597507)) (lf 66528037642343) (lf 105560632983563)) (node (node (lf 5435957257) (lf 1026932871938129996) (lf 5435957257) (lf 5435957257)) (lf 13490512009) (lf 8121147479) (lf 1026943867054456856)) (node (node (lf 14966579355) (lf 999910175803162698) (lf 14966579355) (lf 14966579355)) (lf 101553901350691461298487312) (lf 3277089) (lf 126455380754476)) (node (node (lf 4228243495) (lf 7231817308207136849932) (lf 4228243495) (lf 4228243495)) (lf 6510338135) (lf 3424613) (lf 15301689444))) (node (node (node (lf 9740205138888510980100) (lf 8486457142587358347328) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97926681079912863791333380) (lf 1044939574134423584) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136355080093896) (lf 918820090991050776)) (node (node (lf 115459056910483) (lf 1026937270790029396) (lf 115459056910483) (lf 115459056910483)) (lf 112163810721930) (lf 958525) (lf 116558702215196)) (node (node (lf 1859747) (lf 7231799291609604079624) (lf 1859747) (lf 1859747)) (lf 5839151123) (lf 3424567) (lf 109964048269376)) (node (node (lf 106114751783085) (lf 8560145011103226118156) (lf 106114751783085) (lf 106114751783085)) (lf 15101321425) (lf 3539313) (lf 864785693971841068))) (node (node (node (lf 81000833945388945089052676) (lf 1008911876761583680) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1630279) (lf 7231979457584931782704) (lf 1630279) (lf 1630279)) (lf 15906480301) (lf 15301640216)) (node (node (lf 18143619751945) (lf 125351439925334) (lf 18143619751945) (lf 18143619751945)) (lf 8117504253868195217548) (lf 3318163) (lf 864776897476165660)) (node (node (lf 127005875298467) (lf 7231979435594699227144) (lf 127005875298467) (lf 127005875298467)) (lf 16711852233) (lf 3293511) (lf 116561923440716)) (node (node (lf 1107989974220062870) (lf 108856349032468) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1876069) (lf 3506557) (lf 94565114232876))))) (node (node (node (node (node (lf 155653) (lf 94565516918828) (lf 155653) (lf 155653)) (node (lf 12819194011) (lf 891809487940616212) (lf 12819194011) (lf 12819194011)) (lf 15906676963) (lf 3441023)) (node (node (lf 7526974222789667537028) (lf 1035933474525855808) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 98531217821735768159698950) (lf 7674728336952530599984) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 925743) (lf 918828887084204056)) (node (node (lf 10537361555) (lf 1026943867054456922) (lf 10537361555) (lf 10537361555)) (lf 1695823) (lf 3547567) (lf 954848890023739420)) (node (node (lf 8486322024707295297670) (lf 7453367386077380771848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16644833480) (lf 3375437) (lf 13691125836))) (node (node (node (lf 1335435) (lf 8265060179407863906358) (lf 1335435) (lf 1335435)) (node (lf 12953575583) (lf 855766396733489174) (lf 12953575583) (lf 12953575583)) (lf 135805189808295) (lf 1106026)) (node (node (lf 1695879) (lf 1117002666804641864) (lf 1695879) (lf 1695879)) (lf 57729796874309) (lf 679987) (lf 112157300195352)) (node (node (lf 2214846487) (lf 1117015860944126048) (lf 2214846487) (lf 2214846487)) (lf 14966972615) (lf 3162391) (lf 1035913683316555804)) (node (node (lf 130304007577741) (lf 855760899175251980) (lf 130304007577741) (lf 130304007577741)) (lf 6241820701) (lf 3440987) (lf 15301640282))) (node (node (node (lf 1613957) (lf 1026920778115612726) (lf 1613957) (lf 1613957)) (node (lf 13624713411) (lf 7674737329858134196246) (lf 13624713411) (lf 13624713411)) (lf 66527500738633) (lf 7516897291)) (node (node (lf 11879456909) (lf 1026932872743518284) (lf 11879456909) (lf 11879456909)) (lf 15638077641) (lf 16712130791) (lf 125351439925272)) (node (node (lf 35736342732825) (lf 7453115184498247565320) (lf 35736342732825) (lf 35736342732825)) (lf 123709085556881) (lf 3309863) (lf 109963377180726)) (node (node (lf 12819243183) (lf 936825693675978764) (lf 12819243183) (lf 12819243183)) (lf 123160269275294) (lf 3342697) (lf 136354877866086))) (node (node (node (lf 109960827576452) (lf 1026926274868330560) (lf 109960827576452) (lf 109960827576452)) (node (lf 117111747322053) (lf 999910174259494944) (lf 117111747322053) (lf 117111747322053)) (lf 7584194667) (lf 1035913683047514136)) (node (node (lf 84022336846697872777953286) (lf 123151745499222) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 44535388921869) (lf 2105565) (lf 10469851164)) (node (node (lf 15369347235) (lf 693629111553441800) (lf 15369347235) (lf 15369347235)) (lf 12544308438262509879364) (lf 3408193) (lf 123158187999296)) (node (node (lf 105564995944592) (lf 792716001010696212) (lf 105564995944592) (lf 105564995944592)) (lf 1859683) (lf 3449251) (lf 918828888023990316)))) (node (node (node (node (lf 286731) (lf 1026915280154820652) (lf 286731) (lf 286731)) (node (lf 1392794) (lf 936853181466918932) (lf 1392794) (lf 1392794)) (lf 15906676933) (lf 85769020735499)) (node (node (lf 647199) (lf 1116998268758130752) (lf 647199) (lf 647199)) (node (lf 927851487757353094) (lf 8560172060188781084734) (lf 927851487757353094) (lf 927851487757353094)) (lf 7584161873) (lf 100062672109592)) (node (node (lf 18143888236557) (lf 1117015860944044122) (lf 18143888236557) (lf 18143888236557)) (lf 663631) (lf 3260681) (lf 85769021210652)) (node (node (lf 10994736874783114616842) (lf 8191246156226359771144) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 12765570287955624935450) (lf 3342673) (lf 126458065109076))) (node (node (node (lf 1597603) (lf 954863183674900534) (lf 1597603) (lf 1597603)) (node (lf 35738356162593) (lf 7010510428015306260502) (lf 35738356162593) (lf 35738356162593)) (lf 9076843046387410583718) (lf 1106032)) (node (node (lf 7600842271574581133446) (lf 954875278302806092) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 114912455614661) (lf 16510632146) (lf 6040502296)) (node (node (lf 4228112411) (lf 125351842627684) (lf 4228112411) (lf 4228112411)) (lf 53331750395977) (lf 3326231) (lf 100067101294636)) (node (node (lf 3288719403) (lf 936825693675880460) (lf 3288719403) (lf 3288719403)) (lf 15101304989) (lf 3375457) (lf 16643981402))) (node (node (node (lf 581639) (lf 900825486107148352) (lf 581639) (lf 581639)) (node (lf 14161600707) (lf 882790193923620890) (lf 14161600707) (lf 14161600707)) (lf 136904835916005) (lf 123152416636939)) (node (node (lf 14027202705) (lf 116555346788436) (lf 14027202705) (lf 14027202705)) (lf 8560226109437932765320) (lf 1693419988264583272) (lf 136347495776280)) (node (node (lf 53330676293657) (lf 792708304429285384) (lf 53330676293657) (lf 53330676293657)) (lf 1008921229322190992) (lf 3309867) (lf 12214550582)) (node (node (lf 1450033) (lf 7453250294686092181516) (lf 1450033) (lf 1450033)) (lf 14966964382) (lf 3457387) (lf 7527091331768779194412))) (node (node (node (lf 614411) (lf 1008911876090445888) (lf 614411) (lf 614411)) (node (lf 125908377247941) (lf 1044957166320730144) (lf 125908377247941) (lf 125908377247941)) (lf 7584194661) (lf 12214255640)) (node (node (lf 86871553228934) (lf 7516930134) (lf 86871553228934) (lf 86871553228934)) (lf 114912724082885) (lf 210014640521278) (lf 7527046286976412385308)) (node (node (lf 1876101) (lf 891787497707929608) (lf 1876101) (lf 1876101)) (lf 14832804037) (lf 3522881) (lf 13422510152)) (node (node (lf 12819292327) (lf 936831191234035732) (lf 12819292327) (lf 12819292327)) (lf 6778806307) (lf 3187075) (lf 918828889500385324)))) (node (node (node (node (lf 548899) (lf 94565517049900) (lf 548899) (lf 548899)) (node (lf 1564735) (lf 936856480001851412) (lf 1564735) (lf 1564735)) (lf 7047274535) (lf 12214255627)) (node (node (lf 1302673) (lf 109958277054536) (lf 1302673) (lf 1302673)) (node (lf 1035941177349128326) (lf 7674737355146901635140) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129454063665) (lf 1026926274868150296)) (node (node (lf 85837127663781805736280076) (lf 126451354222682) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 6375989319) (lf 3195149) (lf 85769423896604)) (node (node (lf 1417261) (lf 8560226073697495678984) (lf 1417261) (lf 1417261)) (lf 6510321755) (lf 3473749) (lf 737366))) (node (node (node (lf 1409392645) (lf 1008906378532306998) (lf 1409392645) (lf 1409392645)) (node (lf 12953575601) (lf 8560081966206000955414) (lf 12953575601) (lf 12953575601)) (lf 62129454243941) (lf 94565113888779)) (node (node (lf 5435957261) (lf 112157300277324) (lf 5435957261) (lf 5435957261)) (lf 128107132035271) (lf 2023543) (lf 125351037190168)) (node (node (lf 6375858207) (lf 1117019159479058534) (lf 6375858207) (lf 6375858207)) (lf 62128917192721) (lf 3490077) (lf 11543429164)) (node (node (lf 3154468903) (lf 7231799293808627335180) (lf 3154468903) (lf 3154468903)) (lf 1826911) (lf 3514795) (lf 15033303136))) (node (node (node (lf 1630343) (lf 954868679890862144) (lf 1630343) (lf 1630343)) (node (lf 1613893) (lf 936845484885409824) (lf 1613893) (lf 1613893)) (lf 136355080093924) (lf 10469212184)) (node (node (lf 10403111059) (lf 116555749474388) (lf 10403111059) (lf 10403111059)) (lf 927853687049044106) (lf 17249018089) (lf 105563585773596)) (node (node (lf 2886000675) (lf 1044909887320129544) (lf 2886000675) (lf 2886000675)) (lf 5839167571) (lf 3244337) (lf 12214681654)) (node (node (lf 11215908654132681342992) (lf 7305766414088694906892) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1585320401457348640) (lf 3342703) (lf 864785692227010604))) (node (node (node (lf 1663115) (lf 1116998268757950528) (lf 1663115) (lf 1663115)) (node (lf 7822338331541218279556) (lf 8560145025396877279270) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315693613) (lf 704536)) (node (node (lf 18143619768341) (lf 123152416637014) (lf 18143619768341) (lf 18143619768341)) (lf 130306155323533) (lf 141303889002688) (lf 864776896133988380)) (node (node (lf 10847144907794593103878) (lf 7305703361494888349704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12618104422856248672278) (lf 3211591) (lf 13422641224)) (node (node (lf 16577388711) (lf 891797393312530452) (lf 16577388711) (lf 16577388711)) (lf 15504007363) (lf 3416479) (lf 954857686519414828)))) (node (node (node (node (lf 1597573) (lf 8265006136212335362102) (lf 1597573) (lf 1597573)) (node (lf 4228309023) (lf 999913472794427412) (lf 4228309023) (lf 4228309023)) (lf 128108608643239) (lf 1106006)) (node (node (lf 1433739) (lf 9150611991234194735176) (lf 1433739) (lf 1433739)) (node (lf 40136939708425) (lf 8560226107782356140102) (lf 40136939708425) (lf 40136939708425)) (lf 974947) (lf 1116998268757737496)) (node (node (lf 120956816408716) (lf 1026943867457142880) (lf 120956816408716) (lf 120956816408716)) (lf 14027448519) (lf 3260687) (lf 1008892085552283676)) (node (node (lf 130304007577771) (lf 76967961591820) (lf 130304007577771) (lf 130304007577771)) (lf 6510321749) (lf 3424599) (lf 868438))) (node (node (node (lf 1122437) (lf 1008906379203444790) (lf 1122437) (lf 1122437)) (node (lf 4765294659) (lf 7305793441184017317910) (lf 4765294659) (lf 4765294659)) (lf 62129454243913) (lf 112157300195339)) (node (node (lf 3288604689) (lf 112157300310092) (lf 3288604689) (lf 3288604689)) (lf 128106595147913) (lf 8121147447) (lf 1035951066443415576)) (node (node (lf 12819095703) (lf 630578715964833800) (lf 12819095703) (lf 12819095703)) (lf 101553901350691461298454544) (lf 3162407) (lf 11543593004)) (node (node (lf 385063) (lf 7305604284502109274124) (lf 385063) (lf 385063)) (lf 53332690001951) (lf 3457381) (lf 15301738596))) (node (node (node (lf 9740205143287027277830) (lf 954868681233039424) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 117111478853827) (lf 936856480001851424) (lf 117111478853827) (lf 117111478853827)) (lf 136355080077512) (lf 954848888546885656)) (node (node (lf 46731190542357) (lf 1035944469642133588) (lf 46731190542357) (lf 46731190542357)) (lf 113263322349706) (lf 892989) (lf 10469687324)) (node (node (lf 11476983971) (lf 7305586267904576503816) (lf 11476983971) (lf 11476983971)) (lf 14295916739) (lf 3522871) (lf 112163071557696)) (node (node (lf 864788446912544912) (lf 7453376395475658784780) (lf 864788446912544912) (lf 864788446912544912)) (lf 17248821471) (lf 3252619) (lf 900814489514475564))) (node (node (node (lf 81000834017446539126980612) (lf 1008911877164236864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 56630687899719) (lf 7305766433879904206896) (lf 56630687899719) (lf 56630687899719)) (lf 130307430383788) (lf 868376)) (node (node (lf 1269787) (lf 125351842578518) (lf 1269787) (lf 1269787)) (lf 8707800064226900869260) (lf 3350935) (lf 9150449837458353291292)) (node (node (lf 127005875364007) (lf 7305766411889671651336) (lf 127005875364007) (lf 127005875364007)) (lf 16711950537) (lf 3342663) (lf 13690912844)) (node (node (lf 1581239) (lf 114354578259988) (lf 1581239) (lf 1581239)) (lf 107598678076773038304280644) (lf 3539325) (lf 94565516886060))))) (node (node (node (node (node (lf 286725) (lf 1116987273641672748) (lf 286725) (lf 286725)) (node (lf 1556650) (lf 936845484885409812) (lf 1556650) (lf 1556650)) (lf 15369789637) (lf 3506559)) (node (node (lf 7527046280383705464964) (lf 1035933474928508992) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127007083520195) (lf 7674737344151785357360) (lf 127007083520195) (lf 127007083520195)) (lf 876647) (lf 1008900880973791256)) (node (node (lf 711654513434574986) (lf 1035951066443415642) (lf 711654513434574986) (lf 711654513434574986)) (lf 5436465227) (lf 3383707) (lf 954848890426392604)) (node (node (lf 1400875) (lf 7674728314962298044424) (lf 1400875) (lf 1400875)) (lf 52232909840411) (lf 3178833) (lf 136353133035596))) (node (node (node (lf 1597579) (lf 8412634131997808754742) (lf 1597579) (lf 1597579)) (node (lf 12819292319) (lf 936831191234117654) (lf 12819292319) (lf 12819292319)) (lf 1108013067185963206) (lf 868363)) (node (node (lf 1433759) (lf 954875277229064268) (lf 1433759) (lf 1433759)) (lf 44535120437257) (lf 2023651) (lf 112157702848536)) (node (node (lf 4228128799) (lf 1117015860944175200) (lf 4228128799) (lf 4228128799)) (lf 999913480378728646) (lf 3227927) (lf 85769424027676)) (node (node (lf 15906218125) (lf 882782497342128140) (lf 15906218125) (lf 15906218125)) (lf 6241755165) (lf 3473755) (lf 15435874394))) (node (node (node (lf 73735) (lf 1116992771199942710) (lf 73735) (lf 73735)) (node (lf 14161584323) (lf 7674755344256643710998) (lf 14161584323) (lf 14161584323)) (lf 66528037642313) (lf 7114276875)) (node (node (lf 14026940557) (lf 112157703094348) (lf 14026940557) (lf 14026940557)) (lf 14027399305) (lf 16712130743) (lf 125351842578456)) (node (node (lf 53328528777241) (lf 7674476113383164837896) (lf 53328528777241) (lf 53328528777241)) (lf 123709085524113) (lf 3326247) (lf 112162400469046)) (node (node (lf 11745452199) (lf 999876089398689804) (lf 11745452199) (lf 11745452199)) (lf 15034212510) (lf 3359083) (lf 917610))) (node (node (node (lf 106507) (lf 105560230510656) (lf 106507) (lf 106507)) (node (lf 125907840344261) (lf 1044946171204288544) (lf 125907840344261) (lf 125907840344261)) (lf 7315742821) (lf 85769423388696)) (node (node (lf 84023517438318590189256710) (lf 125351037190230) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 42336231399437) (lf 1941725) (lf 10469900316)) (node (node (lf 1876131) (lf 792708304429383688) (lf 1876131) (lf 1876131)) (lf 12544308438262509879316) (lf 3440961) (lf 12885770304)) (node (node (lf 1499191) (lf 855766396733407252) (lf 1499191) (lf 1499191)) (lf 6913040483) (lf 3473785) (lf 8265060173910305767468)))) (node (node (node (node (lf 548875) (lf 1026915280557473836) (lf 548875) (lf 548875)) (node (lf 4362575917) (lf 999903577189629972) (lf 4362575917) (lf 4362575917)) (lf 1062977070778040516) (lf 85769423388683)) (node (node (lf 81605370723245044590002182) (lf 8412670170690432434248) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8486430125394151096454) (lf 7674737351848366751806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584161841) (lf 954868679756480536)) (node (node (lf 33537319477275) (lf 125351439925338) (lf 33537319477275) (lf 33537319477275)) (lf 5302214727) (lf 3293449) (lf 1008892084881145884)) (node (node (lf 10994736874783047434250) (lf 8560181037701221892104) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 12765561280206010400794) (lf 3375445) (lf 14227947604))) (node (node (node (lf 7158066364012550996100) (lf 100062672371766) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1441187619047702576) (lf 7674593214670058078230) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1108013067185733798) (lf 917515)) (node (node (lf 1187857) (lf 954875278705459276) (lf 1187857) (lf 1187857)) (lf 13490512069) (lf 991349) (lf 7114244120)) (node (node (lf 6375596059) (lf 1117018059967381604) (lf 6375596059) (lf 6375596059)) (lf 62127843418185) (lf 3162395) (lf 105564659515436)) (node (node (lf 3288719399) (lf 999876089398591500) (lf 3288719399) (lf 3288719399)) (lf 14832804045) (lf 3408225) (lf 125359358771296))) (node (node (node (lf 1122439) (lf 918839883140268096) (lf 1122439) (lf 1122439)) (node (lf 15235342531) (lf 891797393312579610) (lf 15235342531) (lf 15235342531)) (lf 128108608659657) (lf 123152819290123)) (node (node (lf 1204243) (lf 116555749441620) (lf 1204243) (lf 1204243)) (lf 1663051) (lf 1693419988264583272) (lf 136347495825432)) (node (node (lf 87045020344130017658339344) (lf 882780298318872584) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1008921229322158224) (lf 3391789) (lf 123157516910646)) (node (node (lf 35737416622125) (lf 7010555458514021908492) (lf 35737416622125) (lf 35737416622125)) (lf 1843297) (lf 3244399) (lf 8264961094718503436332))) (node (node (node (lf 1155211) (lf 1026926274868363328) (lf 1155211) (lf 1155211)) (node (lf 117111747289221) (lf 7010555472807673069606) (lf 117111747289221) (lf 117111747289221)) (lf 7584194637) (lf 12885426200)) (node (node (lf 100065692762246) (lf 136347495645270) (lf 100065692762246) (lf 100065692762246)) (lf 130306155323595) (lf 17249018081) (lf 7822194192156302082076)) (node (node (lf 125355869618308) (lf 936823494652723208) (lf 125355869618308) (lf 125355869618308)) (lf 120960574963908) (lf 3547567) (lf 123158724870216)) (node (node (lf 12819292311) (lf 999881586956746772) (lf 12819292311) (lf 12819292311)) (lf 15504023779) (lf 3219847) (lf 8265096202707324796972)))) (node (node (node (node (lf 1138821) (lf 1116987273641803820) (lf 1138821) (lf 1138821)) (node (lf 4362592311) (lf 936857579513495572) (lf 4362592311) (lf 4362592311)) (lf 57731273252903) (lf 12885426187)) (node (node (lf 1433745) (lf 109958679707720) (lf 1433745) (lf 1433745)) (node (lf 1646665) (lf 8560181070686570725444) (lf 1646665) (lf 1646665)) (lf 13577312604388730732592) (lf 1035933474257109016)) (node (node (lf 10537353356) (lf 7517061210) (lf 10537353356) (lf 10537353356)) (lf 647239) (lf 3162383) (lf 1116978477548650524)) (node (node (lf 90673421238059478307651596) (lf 8560289124092278980616) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6241869909) (lf 3490133) (lf 15033172054))) (node (node (node (lf 4630618117) (lf 1026920777310224438) (lf 4630618117) (lf 4630618117)) (node (lf 17248559281) (lf 7674701301061115166742) (lf 17248559281) (lf 17248559281)) (lf 66527500755045) (lf 100063074762763)) (node (node (lf 2214731785) (lf 1117004865827684428) (lf 2214731785) (lf 2214731785)) (lf 114912455614601) (lf 991351) (lf 7114276888)) (node (node (lf 10671579287) (lf 136347495825514) (lf 10671579287) (lf 10671579287)) (lf 101553310987325458780586000) (lf 3178785) (lf 11543461932)) (node (node (lf 4228243499) (lf 7453160222693544607756) (lf 4228243499) (lf 4228243499)) (lf 53332690034775) (lf 3375461) (lf 136354475212896))) (node (node (node (lf 9739988966106397196292) (lf 954868680159297600) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55531042054213) (lf 1044931877552914464) (lf 55531042054213) (lf 55531042054213)) (lf 128108541542600) (lf 774704900767711256)) (node (node (lf 14161207443) (lf 1008922871877861460) (lf 14161207443) (lf 14161207443)) (lf 927853687049044106) (lf 2105593) (lf 109961632350236)) (node (node (lf 1368227) (lf 6493929528659879837704) (lf 1368227) (lf 1368227)) (lf 6107603027) (lf 3309873) (lf 12214730806)) (node (node (lf 11216124826914795126800) (lf 7453340366678639755276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1585320401457250336) (lf 3457393) (lf 864785692495446060))) (node (node (node (lf 1155085) (lf 8412724209487914467392) (lf 1155085) (lf 1155085)) (node (lf 8412634141899923931268) (lf 7674737338654227218470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315497005) (lf 737304)) (node (node (lf 13745439023113) (lf 123152819290198) (lf 13745439023113) (lf 13745439023113)) (lf 130305886822541) (lf 3187075) (lf 8412580074508629049372)) (node (node (lf 10847144912193109417990) (lf 7674638242969750470664) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 15101239497) (lf 3227975) (lf 13422690376)) (node (node (lf 16577388695) (lf 96760244731924) (lf 16577388695) (lf 16577388695)) (lf 15504007331) (lf 3441021) (lf 94564040491052)))) (node (node (node (node (lf 1204359) (lf 864791191127326774) (lf 1204359) (lf 1204359)) (node (lf 11732417495893667069982) (lf 1044949469739221012) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 135805324288199) (lf 737287)) (node (node (lf 1695883) (lf 1035937872572366920) (lf 1695883) (lf 1695883)) (node (lf 57729796874311) (lf 8560289158177139441734) (lf 57729796874311) (lf 57729796874311)) (lf 974931) (lf 954875276826345496)) (node (node (lf 14765236364) (lf 1026943867859796064) (lf 14765236364) (lf 14765236364)) (lf 14966989007) (lf 3293455) (lf 1008892085954936860)) (node (node (lf 11611234445) (lf 747674506507747340) (lf 11611234445) (lf 11611234445)) (lf 6510321741) (lf 3490135) (lf 917590))) (node (node (node (lf 13221568645) (lf 1008906379606097974) (lf 13221568645) (lf 13221568645)) (node (lf 5033730115) (lf 7453367393773962166294) (lf 5033730115) (lf 5033730115)) (lf 66527500755017) (lf 112157702848523)) (node (node (lf 5436088337) (lf 1008918473831350348) (lf 5436088337) (lf 5436088337)) (lf 128107132035269) (lf 974935) (lf 123152416636952)) (node (node (lf 14966579351) (lf 5682227753418909384712) (lf 14966579351) (lf 14966579351)) (lf 123709085573325) (lf 3211559) (lf 11543642156)) (node (node (lf 516143) (lf 7453178237092054122508) (lf 516143) (lf 516143)) (lf 6510338079) (lf 3506533) (lf 136354743648356))) (node (node (node (lf 79174032212100) (lf 954868681635692608) (lf 79174032212100) (lf 79174032212100)) (node (lf 117111747289283) (lf 1044942872669356064) (lf 117111747289283) (lf 117111747289283)) (lf 7181262891) (lf 85767678558232)) (node (node (lf 10182728842672787832836) (lf 116555749605460) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1679437) (lf 761917) (lf 10469720092)) (node (node (lf 15235080355) (lf 7674521149379438624776) (lf 15235080355) (lf 15235080355)) (lf 14295916691) (lf 3277119) (lf 116561118134336)) (node (node (lf 105564995961004) (lf 8560181039900245147660) (lf 105564995961004) (lf 105564995961004)) (lf 15101305041) (lf 3375481) (lf 900814490588217388))) (node (node (node (lf 112710479093893) (lf 9150593972437638709312) (lf 112710479093893) (lf 112710479093893)) (node (lf 98530627489893313900199942) (lf 7674701315354766327856) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584178279) (lf 917528)) (node (node (lf 10404368998033136959498) (lf 7517061206) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 8707854109071898132620) (lf 3449251) (lf 918820091930968092)) (node (node (lf 819750800901554310) (lf 7674701293364533772296) (lf 819750800901554310) (lf 819750800901554310)) (lf 15034122440) (lf 3195211) (lf 123158993305676)) (node (node (lf 2039991) (lf 127550328406036) (lf 2039991) (lf 2039991)) (lf 13134604257418583777378) (lf 3359103) (lf 1008900880974168108))))) (node (node (node (node (node (lf 548869) (lf 1008900881645305900) (lf 548869) (lf 548869)) (node (lf 1556634) (lf 1044931877552914452) (lf 1556634) (lf 1556634)) (lf 15906709733) (lf 1105944)) (node (node (lf 253969) (lf 105560633327680) (lf 253969) (lf 253969)) (node (lf 127007486189767) (lf 8560289146082511536176) (lf 127007486189767) (lf 127007486189767)) (lf 876623) (lf 1026915279751708696)) (node (node (lf 1286173) (lf 123152416637018) (lf 1286173) (lf 1286173)) (lf 5436465223) (lf 3178761) (lf 85767947468828)) (node (node (lf 10994466657705893576714) (lf 8560172030501967134728) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 12765570287955625001034) (lf 3211601) (lf 14227783764))) (node (node (node (lf 1335443) (lf 918834386655871030) (lf 1335443) (lf 1335443)) (node (lf 864796144030826654) (lf 999881586956828694) (lf 864796144030826654) (lf 864796144030826654)) (lf 1108013067185963174) (lf 1138794)) (node (node (lf 1695903) (lf 8265096220299510841420) (lf 1695903) (lf 1695903)) (lf 57729259970569) (lf 2023635) (lf 116554273030168)) (node (node (lf 6375612447) (lf 1035953266137808996) (lf 6375612447) (lf 6375612447)) (lf 1712209) (lf 3277079) (lf 1116978477548781596)) (node (node (lf 1062946280693907596) (lf 891789696731086860) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15101305045) (lf 3490139) (lf 868442))) (node (node (node (lf 188423) (lf 1116992771199991862) (lf 188423) (lf 188423)) (node (lf 15235326147) (lf 8191291199919214952470) (lf 15235326147) (lf 15235326147)) (lf 13282160193960349040712) (lf 7516930059)) (node (node (lf 11879456905) (lf 1117004865827848268) (lf 11879456905) (lf 11879456905)) (lf 128107132035209) (lf 16577781943) (lf 126450951569432)) (node (node (lf 53330676293661) (lf 693629111150739464) (lf 53330676293661) (lf 53330676293661)) (lf 1008921229322191048) (lf 3195179) (lf 116560447045686)) (node (node (lf 12819226795) (lf 1044912086343483404) (lf 12819226795) (lf 12819226795)) (lf 123160269275294) (lf 3391851) (lf 16643981418))) (node (node (node (lf 221195) (lf 105560633163840) (lf 221195) (lf 221195)) (node (lf 125908377215173) (lf 999913472794427424) (lf 125908377215173) (lf 125908377215173)) (lf 7315742797) (lf 1116978477548142616)) (node (node (lf 84023517546408279848181766) (lf 126450683035734) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 44535388872717) (lf 17181802716) (lf 136349911810076)) (node (node (lf 1417349) (lf 855758700152094728) (lf 1417349) (lf 1417349)) (lf 12544308438262509764628) (lf 3473729) (lf 12885819456)) (node (node (lf 34638307581975) (lf 882787994900283412) (lf 34638307581975) (lf 34638307581975)) (lf 7181475939) (lf 3506553) (lf 8412634126500250615852)))) (node (node (node (node (lf 286739) (lf 1035922479409578028) (lf 286739) (lf 286739)) (node (lf 4362575901) (lf 1044939574134423572) (lf 4362575901) (lf 4362575901)) (lf 1892455) (lf 11543085063)) (node (node (lf 1187979) (lf 109958277021768) (lf 1187979) (lf 1187979)) (node (lf 1035937878814244998) (lf 8560181067388035842110) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7583965233) (lf 105558888153112)) (node (node (lf 15944730714125) (lf 125351842578522) (lf 15944730714125) (lf 15944730714125)) (lf 6375989323) (lf 3326217) (lf 1026906483659063324)) (node (node (lf 11611234467) (lf 7674755336560062316552) (lf 11611234467) (lf 11611234467)) (lf 12765570287405265141786) (lf 3391829) (lf 14227996756))) (node (node (node (lf 1089541) (lf 100063075024950) (lf 1089541) (lf 1089541)) (node (lf 1441187619047702560) (lf 7010555464011580047382) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1108012517094375590) (lf 1138800)) (node (node (lf 2214731789) (lf 1008918473160179788) (lf 2214731789) (lf 2214731789)) (lf 128106595147973) (lf 958565) (lf 7516897304)) (node (node (lf 4228112407) (lf 1117018059967430756) (lf 4228112407) (lf 4228112407)) (lf 62128917192781) (lf 3195163) (lf 112161729380396)) (node (node (lf 4228259887) (lf 1044912086343385100) (lf 4228259887) (lf 4228259887)) (lf 14832803997) (lf 3440993) (lf 126458870415456))) (node (node (node (lf 1237127) (lf 8265060184905422045248) (lf 1237127) (lf 1237127)) (node (lf 14161633475) (lf 999890383049900064) (lf 14161633475) (lf 14161633475)) (lf 136904835915977) (lf 125351439925259)) (node (node (lf 1543675923) (lf 1008922871206723668) (lf 1543675923) (lf 1543675923)) (lf 58829979623499) (lf 206716307161204) (lf 94568469331996)) (node (node (lf 87046201075363972919787536) (lf 891787497707831304) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1008921229187940496) (lf 3440941) (lf 125356540198966)) (node (node (lf 35737416605713) (lf 7305703363693911605260) (lf 35737416605713) (lf 35737416605713)) (lf 53332689952801) (lf 3285391) (lf 819749697295401004))) (node (node (node (lf 1269899) (lf 105560230543424) (lf 1269899) (lf 1269899)) (node (lf 125907840311429) (lf 7231979452087373643814) (lf 125907840311429) (lf 125907840311429)) (lf 7584194605) (lf 13422362648)) (node (node (lf 100066162565254) (lf 1026943867054456918) (lf 100066162565254) (lf 100066162565254)) (lf 121510062301381) (lf 17249018049) (lf 8264916049926136627228)) (node (node (lf 56628540203047) (lf 1044909887320227848) (lf 56628540203047) (lf 56628540203047)) (lf 52232641372183) (lf 3227973) (lf 125357748158536)) (node (node (lf 16577454263) (lf 1044917583901540372) (lf 16577454263) (lf 16577454263)) (lf 15369789635) (lf 3375485) (lf 8412670155297269645356)))) (node (node (node (node (lf 1204357) (lf 1116987273641852972) (lf 1204357) (lf 1204357)) (node (lf 4362592287) (lf 1044943972181000212) (lf 4362592287) (lf 4362592287)) (lf 6912794663) (lf 14227767303)) (node (node (lf 1695889) (lf 8486529204579442917448) (lf 1695889) (lf 1695889)) (node (lf 44535120453701) (lf 8560226106682844512324) (lf 44535120453701) (lf 44535120453701)) (lf 974965) (lf 105560230330392)) (node (node (lf 14765236378) (lf 136347495776346) (lf 14765236378) (lf 14765236378)) (lf 778319) (lf 3211535) (lf 8412724189696705167388)) (node (node (lf 11068532865974057410572) (lf 675616911396077580) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 6241869901) (lf 3359063) (lf 15301640278))) (node (node (node (lf 4630683653) (lf 100062672404534) (lf 4630683653) (lf 4630683653)) (node (lf 140750441922736) (lf 8191210135125922136086) (lf 140750441922736) (lf 140750441922736)) (lf 57731273498697) (lf 105560230330379)) (node (node (lf 3288473609) (lf 1008918473160212556) (lf 3288473609) (lf 3288473609)) (lf 15638012103) (lf 8121147495) (lf 7516930072)) (node (node (lf 12819095707) (lf 76973665845260) (lf 12819095707) (lf 12819095707)) (lf 101553901283135817486237712) (lf 3244321) (lf 123156845821996)) (node (node (lf 385067) (lf 7674521151578461880332) (lf 385067) (lf 385067)) (lf 6510338139) (lf 3391845) (lf 126459138850916))) (node (node (node (lf 79791760533807327459983364) (lf 8265096213702441074752) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55531042086981) (lf 936853181466918944) (lf 55531042086981) (lf 55531042086981)) (lf 1117020816129425608) (lf 864776894657298456)) (node (node (lf 14161240211) (lf 1008922872280514644) (lf 14161240211) (lf 14161240211)) (lf 113263389532298) (lf 2040041) (lf 112160655638556)) (node (node (lf 1400995) (lf 7010438362724686807048) (lf 1400995) (lf 1400995)) (lf 6107619411) (lf 3326257) (lf 136351656640566)) (node (node (lf 11216124835161333678096) (lf 7674701295563557027852) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1585320401323032608) (lf 3482023) (lf 8265006130714777223212))) (node (node (node (lf 80999653353768227677749252) (lf 8486511185782886891584) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8412670170696942895236) (lf 8560226090190170095654) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676941) (lf 15033171992)) (node (node (lf 18143619768329) (lf 1117015860944044118) (lf 18143619768329) (lf 18143619768329)) (lf 8707854109071898132676) (lf 3252619) (lf 8486367050803601473564)) (node (node (lf 88859811120685952352403462) (lf 8560081958509419560968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16711950549) (lf 3260743) (lf 136352864600136)) (node (node (lf 105015642742935) (lf 107756703186964) (lf 105015642742935) (lf 105015642742935)) (lf 1035953273856082082) (lf 3473789) (lf 1008900880974135340)))) (node (node (node (node (lf 1597575) (lf 864791191529979958) (lf 1597575) (lf 1597575)) (node (lf 12953575607) (lf 1044957166320730132) (lf 12953575607) (lf 12953575607)) (lf 128108608413863) (lf 15033171979)) (node (node (lf 1302663) (lf 1035937872975020104) (lf 1302663) (lf 1302663)) (node (lf 44535120453641) (lf 8560289163674697580624) (lf 44535120453641) (lf 44535120453641)) (lf 811091) (lf 112155958018072)) (node (node (lf 1302559) (lf 1035951067114553440) (lf 1302559) (lf 1302559)) (lf 13893198023) (lf 3326223) (lf 9150593952646429409308)) (node (node (lf 15906218155) (lf 765688905285664780) (lf 15906218155) (lf 15906218155)) (lf 6510321693) (lf 3359067) (lf 16643981398))) (node (node (node (lf 1155205) (lf 8486529194683838267446) (lf 1155205) (lf 1155205)) (node (lf 5033746499) (lf 7674728322658879438870) (lf 5033746499) (lf 5033746499)) (lf 66528037642341) (lf 116555749425163)) (node (node (lf 5436219409) (lf 1008918474234003532) (lf 5436219409) (lf 5436219409)) (lf 15638012101) (lf 974903) (lf 123152819290136)) (node (node (lf 14966841503) (lf 630578716770140168) (lf 14966841503) (lf 14966841503)) (lf 123709085573321) (lf 3227943) (lf 136350985551916)) (node (node (lf 11879702699) (lf 882782497342226444) (lf 11879702699) (lf 11879702699)) (lf 6376087639) (lf 3228009) (lf 15435907174))) (node (node (node (lf 900799099506311300) (lf 105559156768832) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 125907840311491) (lf 909835981346619424) (lf 125907840311491) (lf 125907840311491)) (lf 13355929156955920744490) (lf 85767946993688)) (node (node (lf 30238650343447) (lf 1117009263874359380) (lf 30238650343447) (lf 30238650343447)) (lf 44535388921925) (lf 1711431637323710524) (lf 123155772080156)) (node (node (lf 15235113123) (lf 8191029983444245594120) (lf 15235113123) (lf 15235113123)) (lf 116562394103954) (lf 3309887) (lf 12885606464)) (node (node (lf 97318457409680) (lf 8191264172823892541452) (lf 97318457409680) (lf 97318457409680)) (lf 17248821457) (lf 3408249) (lf 7822338316140471222316))) (node (node (node (lf 112711552966797) (lf 1026926275271098432) (lf 112711552966797) (lf 112711552966797)) (node (lf 98531217785703672605851654) (lf 8560145030894435418160) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 925803) (lf 16643981336)) (node (node (lf 87421711769747) (lf 136347495776342) (lf 87421711769747) (lf 87421711769747)) (lf 8707854107422429315212) (lf 3482023) (lf 918820093004709916)) (node (node (lf 1035923583015338118) (lf 8560145008904202862600) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16644833492) (lf 3244363) (lf 125358016593996)) (node (node (lf 2040001) (lf 855775192826560532) (lf 2040001) (lf 2040001)) (lf 13134604257418382426180) (lf 3383707) (lf 1026915279752085548))))))
set_option maxRecDepth 524288 in
private def p18323 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16722cac5b30b2914ce2d985328b97175c2e545bb8bae16ea2e2c5ff0b8915862b085d28b8715842e1458b8ac2162a2d4c5a90ba117062d485c08a73173c29c44df8bf6137a2fcc5f909bd17c62f884de8bdf17bc26f45f78bee137a2fac5f509bd244e0248912964303440238b20967301445af4afb80e22bea565c05315950216036808482fb01440be42d580e60b5216cc07305b1060e0288182830301440c0417f80a205fa0c8c07103210a36029828c81e3013c078408380da020a040c06d010103ae02780ea80bf013402f4aaf80de2aba082c06f02090a3e029828e8523014c1484ad984922b62568c03b15a114de0648b38829b14dc0a640ed809e03b255cc4f115712d9e095804903ce2d9a149c0530525157e2d4855e8feb0ee43fa452d8bd614b25d2c0cf01e6038a5d1c2b908492e860aa816c8a37024c04b83ca8a2b013401d805e811b023424785150bd615440eb405d8a36023201cc039009a0172576c03b15d92e7e065831b01552de6065853b863a02aa292c53b00f5018e01e80628a33011404680450a32176c2928b7901c52e762b885069737011403584fb170117662ec856d0ad608c25ccc52f0ae52e5e16e8348972b123c19b4b6396c6053a5c9c907077223a2596c47f12112c46596808c922706cc5884911882e244423f89128bdb15cc2bec5ed0af92e4603881bf01550b5e03982d6971f0ee419d4b8d808a023428a85eb0a0e01640028b14965f023459780e485b701cc16d4b8b8f8212143e24b8980a207040554b87863a0f622a1c1e70a852e161fc816c97030c14022823f17012e0e0228b81853e09fa5becb7d01192dfe2c2833696fb146407780588a3f147c0464b7b808a03dc0724b7983ca05f2566c3cf15992dde15084f7808a13da5bac51501192c5658a817280b7011402d4b7381ee02d40d6854296e301d408e4b6f808a00c41538056967708ac0eb4b1d879e0cea2a1c045167616a42a18171001e001458e4b3b808a14342948b3a965b2cb40ba455d8b9e15725b6c19303b5152e2d4854a96d7013c09e80ea8adf176c2b7457b8ac215ea29dc53b0119145e28b808c959b023419d8acd0a292da60aa8b2696cf03440714b6587260d5c1da83888ab701442ad418780d2061a5acc4ad16b12d8e59a853696c307040f044f989f2162a5afc1c102f913362668b5d89be177c2f985f0899f12b426745018a0216522adc1c10ab52d6e1a783d296b312d42664b578c0216862f985a08bc3178c2f0451d8a3a02325aac59d0b661812267c4cf06aa0e542ef83650b1f17cc2c74b53897a0ee42754b51886a2afa5a7c47f0e792bae01d8aea87b30f641e34b4d8452075a5a5c153082e05da29fc5db0a7d142609d81ed018103be2ed85088183013c077405d818201725a4c047011a2cbc0744b339106120459945138bda144a587cb0f03a917f62fe84ea958312b458485fd89be2b042fe4b4180d201240a98b41031214f42a3c5ed0a8d2cb6596853e965301245a0453b8a2a17ac28844fb8af613e604684fb0a3d13d629d854309ea13e42838579165115d628c808c89ef023428a851909ea13dc283857516532ca402c4b47811a09fc28c8b458bb615d25a1c5430b5215e25a0c15302e52cfe11f836f05052cf60688b2a9677015400180e2967300ec5694b3780e60c640554b2b9656023259ac5db0a492cce443848511092cc633d847f0cf92cbe2928b2d8bb61462595c51b15c2038a2aac4f90aa92ca6003827e8a4717ac2914b0d80aa02345868506964f0724592c05103d605f2298c5cf0a612c8e242873896332c6429d4b218252038a58fc5eb0a7514be2f6852e8ae317ac2b845278a4e173c2a04b1d81c6015458dc523163317ac2834ad780e62b5a58bc4f90a85171e2f985c6962b150c04684f90a392c4e16080609623054c0b841d383a62c3e0468551161b17ac28a45d580a207242adc15502f90186026806089ff13fc2ea45038a06156a0aec15d0955140628085e696170e7c0a283d28a0b177428285fd161312d42754b0782ae00fc0b64b05897e13aa581c4ad099d16462f18590960316342cfc5ff0b3d15662cf85ff0bb913f627e855903d1165e2ff859695ff130457ec0e106e52bee0e2819095f30eb423b826b05ed2bde2658af587a20d3e2f085e30b5d0d1e1a38097069d2bce258835306c52bc60ab820a95df081c105807102ae071c0c84aed809a031c02e4aeb809a0b240304ae980e60c7c12482da95cf13b422d4ae58126025c1e3428b80a60a2a571c57715c3173c293441d851a106620c841d09552b7e04e80a300592b7626f85b90bc617d256dc15909552b66029831f05152b5e19082da95ab013402e4ad3809a0b1c02f4ad1809a031c02f4acf866a15c4566c5eb0b090b4e039824305a50f1618d80530556090414643c1878a029c1e042d385d60c641694acb86360ad41454ac989be08b42f885f30ac52b1e0b5816500592b161d884e695870e5c1678467070e137c2cf8ac18bfe17ba55fc4ad099a0ff455ec5df0b6f17cc2db4abb88f22ae61d484e6956f0e5c167838c956b0e4c1c44ab38bfe17f2558c4ad0972133a557c0d702092ab625484a708492aae2568aa98976133a42ec85d041a1fca553c35b06ba00b2552c4690f892a8e23781d109292a861c983b506ae0e1a265c4ad0995) (ReplayFast.packedGroup 6 0x2ca61ca835506c52b8e61083d6952b08cc1134a9388ee2b12526c2eb06910f761ef83dd09cd289e09880e586de03924f6c1d1041a08c24ddc9bb054a0a9c54d49bb95260aa454a496b89720dc42ce8bf092d31034254836c92bb25a44b6829712d5174e14b895c85330a7414c44f983ce174a19cc4f90671263e05b81ad0ada2cbc283800300a9258e0a98b14929306cc59449458a0a2d622a1c98f05ca251214cc299130912961f3846507f910b60dc8542885310b42528428928f251c526810f1381251e0888109137524fe0948c34927b24f44a4893b0216251a49ec93d127e043c4b1493d8222042449e494f80260014571494d929e0a5c4a64995853e0a744ca495f84762f32308c1770a4e03a21e4c95d01e6254204fc09f01460f24303804d009e18444af8a2701f227b2308c1fd0c2127ae07b80f913d5320652d82a714d1186e050809103c11846303861b01c2184263fc2c90a2909f62858577053e09f4003805697ab04945ea4c7d835a2c5263dc4f502e531e609a80ea98ef06ec0b94b13807a2c4a2b7c56f0afd31d620f8c36833707140cd81de82bb05740be4c73870a03f2638c12901a203a2637c04702621472636c1b302ed31ae07581f898d301440bf80230155319e1f383fa98cb0eac1f04c078736301a4dbc3ed136d318e1c983b7070d3186317847f0c4d2c6658c805898bf12b41cf8c4a98bb165c1b94c5b8746036c60549b7889a10324d9cc5b136e0b7c4d94c5b85c60b9451f4c59804605f262bcc2107a52aa62568aa898ab16541b14c538742312a628c5bf0bbe2d6208dc06d00de046a627c06d00de0452626c06d00de0ebc08d411980da01bc08c4c4b97c217d2624c3e707f904661d58118988f17d45aec5e117d92aa65ae8aa88a070b3c1c341a787660e2204dc1a70136023c0f041e9897607a227ec4fd0c0507a60f48b030a0617a2622c3b70711310e280836497df2fbc2fa4bfb97f60d8a266c4ad099931060e2815b02fd30fe5b78c3d9636038a61dc1c1186d0106020808482bf057c2554c398b4216b41e941ab80d206ac28e4c3782aa05fa157c241055d30d60688b2e986701ac187856c986306e40998574985f0c6c1a44b8583262e1244fc443087e227a44cc439087a10d444c4c2d887e1004615cabd099530a61f383fe984f010c5d94c2585c60b7c4d24ac9841a07445644bcb979609f2611cb57071130862d885f8983f01c40e380aa983b033c0688998965f011c5974c1b808600b260cc3f3182f131c2554c15862a104413f4c138152025c0bf801900bd2ffe24781d683c704d406980f083470c7c5ff40c38346030c04241dd83c602540ee4c11843e0812607c3b100fe0472606c3e507f9302e1a98364980f0d4c6034c0987722d4c1e985b10c09301e5a983650b22180a602c21316a5300e254840c9803071c1134bff84920a325fec0c501092fee2ca85f889db13b42734bf987260f4a5f3c46517cd2fde2c785b707f6127c1b1438f877e0e3a5fac213040d2fce2d683d087170edc1c54bf18bce2c0a5f7c59106c92fb625a8b0285d30cbc23682e897cb0e7c5f24bdb872a2f6a5f5c1d103292fa60ab819097cf01ac0348bde8b9317842e44be580ce0194107814702252f8e5b285a317c317845814bdf87ce117a5eec4f109cd2f6e1aa838c97b301242bc8b45162e15d4005817297af01ac188856c973b0904156828a95c709fc5ce80588a23011c1b785eb15c603a203bc033008e02bc03b85e30a46144203bc11100ed2f560d7822b04392f4e01880b7054e01625e8c1af045614742af821c979f0eac08e4bcd80620a6c13f8bcb973a015a5e4c47905fd2f1e245841109112f1609781e701c52f0e20482bf04e901ee059803505ce01ea5e0c2c50a292efe06581de87ef0fdc255424d849a092c2554b19963205ca5dec1c304662eea139c24704e508d611a84e69777032c0f042af855e0a325dcc3ad09cd2ede0e181e0976b088c0554bb3848e09da5d8c1ad082612342444baf84820c8c1454bad872e2b2203cc2e700f12b4e0648ad29757135c1004ba986360a2a5d3c4d708b52e960d284e6973f00ac13a4b9b95b605b25c1c30b16f52dfe1b780e896f715b45bf4b7584820a4a5b9c40f05252d7e01d8ad4969710545a1c23b04fd0ad615a851496830ec408b4b3f8a96062226fc4df0ad608ba123c247048a12aa590c05516362c8259dc0f716412c765a1827e8a33014428c452580ca149258ac04916292c460248b10883b014c20e45ff861a2e6a27ac04b09e917ee1848b1c8be706bc59d45f180962d2a2f5c30f167d178e0918ba48bb7014c5cf45d782462dea2e9c12316e517461838b828b9f06cc5a04059808a016202ac04500a9015e022805687ff12bc1ff4171809205c203dc06500f50626034818881fb019c07e427f809609fa03bc06500ed0b4603582d084fb012c13e428380960a0a140c04b050105de024817682e701240b94175809205d2074c04701d1039602380e481cf011c07340e3808e038a03cc06500f10d9e258836686cb12c41b2418d80d206321b1c4b106c5062e034818a880312bc20043fb895e0fea1fec4af07f9166e2f1859a8b73178c2dc45bf8be617c22a6c5f30a9916ce2ed85be8a43176c290456d8bd62dd22b5c56d0ad516c62d985b08b4f16cc2d3459d8b66)) (q (ReplayFast.packedGroup 6 0xcbc6908bf28083007c689804111a2200423388bb09621ad448a832f19ba07fc43740419972007c1db809f0f1a07fc020406f89de01ba050c0a107df11fc3d440a18142030e23f87b2814302840618a9309de007c1bf40c3803e0fbc69283ef014232e423f839311920b3c65d84851a42168c49986010b220edc5948253136e07ec2728847023a2c1410980c287df07fc050ccb901420994549826f08ee13cc037c45115de1034081810107de01ba269c20d1585028600f84d30142349623f88e08143134c1db847f06aa12c4445881701422322269c3b71972007c04f804107e311fc3c74041808205ac1f883b7072634842d683d1064e2bbc07d84d30b4616440b584511652094c577840d02060404272806f023a00e416584d10499097e23b8aef020605ac02083f1081a097c5634d23876e0e6c25a8be10b46180c67684d29a43168468f84d280df05940374d1b877e167c1c44ac38296315a050c20d158501be0fe8041005a01bc0508227040932e600f837c98970d5c1da8afe95f72bec622c1eb040930061058c01040d300e0e8876295eb0c8416a48b781f6045a118c14b0461229645b88a4919f2bd458148a786aa2ada452c8a7073a0e4c45248a7914e0e5c46747e387da305a233cc0308ce11a43f144d386aa31121f8c3f107de346a137c3b108ee006c03e826f199909c61ca8cb880df348468d404180de008c67f401f803e09c4130826b075e0594020411b895a312a00fc3af003e046c1d7847709a62a4a2acc5591555159616785649a4302840c84d1f81f62bba00fc01f075e046e1b6811b06b60d74563816b0122347200fc477075e0db41c1811b09520d6c1ae840d05860bdc00f8ac69a3b021408e420980de01c41044d1b805a34660818cfe8083046c08e81170082040c048802c9a2f17bc2cf8b65071a1ab4167869e999b333417f4d15837e06425d6ccf7117a2484403890710f207445d64d0b9a0207e267bcd0b08ce11a423187ea967b011c59e40c389c200fc06182369807200423a88ba90bf0ee442f44d386da134c6014c6b8426153a5b8c477197d15961c985ef0b3e17dc2e583b70716318c07d849f093a117c2fe818519ed153e2628195840a081c57d8101020631aa03ac54f0aca08b41098205023a061403a8194832f07442a78b71032d344e1cd839311a134461dc8b0a9a17342c46284751025343e1cf839d0dfd34362d1859b15fd342e236846f0fd134262cd85a29a0f341c237846b1015341e4958473102534161ce839311751c461cf83930e2130165598c04998b0edc66248b9873a0e4c45c4d03898e0fd425548f7877e0edc47b47158e2a242c1cc871e8e2b0e4c1cf87149a032bec1024cf98952129c67c426d875a09b266ec20d19b909b603e826d060133fe105820719fb071c0c8484d87260e744264cfb88862afa36ec3930db933e60bc842e99ef084c10448ef877e23ba5adcb5b160533d6129836c988f12b46234cf3874a1b7a678c04306d933be1db85a30c060e2c676cb0919d703ec5fa4ce9898a12aa633caf516b130ae2328c2b18cd339e23985be99cb095462acc670b7b31542de4cd199a2132a671c35517f5338612b8bf699bf12d41068c4a97bf08342fc48b7872a0e841cd88b696a306145ef436786ce16f225bc3e5096e2d4266ec14b15c52fee2588bfa99b7084c2fe4cd988ca336210fc21f040d2306460847308e21fa2460c80b08ea230266cc46908ce1f9a041c03f0105335e0a384de8b2b0854414422f842a08ba1b3c59506cd3356124831f05a9334e102813702092b7656e83fc99a3177c2d08aa08d73051c0a186b8999f12f41df85fc999b0b6c18c83008d271a4c37a4ccb814e089a664c3bf11e533161dc88e4997b11ac65e401f803e3312663c21309d52f7e2328bde9707085c5c14cc581460b6a661c25105b533062ca85bc997f09944db4cbd887e314246ec0fb040d236e46e848111b5247e23f8485123d32ee1aa8c6299730d545ed8b0196020d8a478c3bf11e1133e06d84ce869f0d3c5ac45058a0a2c0a65bc3e7196b12d455f4cb3837e0782658c5df09951a4e0a28692995f0b0c1588428995b051c4454bc380862f0a13ec0b904f92ffe05f8bfe986301246184511826214425e3c315178d17fe05c85fe9933119464c4c93864e324a14cc2a10531227e0968c72816710d444f4079816601e2617c0cb185d0e3e1ab838e87170e4c1c545fb817a17ea2f9c0bb0be517c60db85f08bd7012c2f543c782720f1a655c139020930a62328c2898f3034c63c4ca9842a2c122f1c0470bc5329e20b8c7a994b0c8c5ce4ca3865e0f42650c06b0c822a8432245018a022ac264fc15502f9327607b842c99372c6c02b4c7b929e31ea636c15318d91bf61ca86fc9933095c6144c97992e3264236846b1181326664b892b08e2231264bc46308ce119446146fd87460e8437e46a78d4e0e6432d489b8882226a64ac4c7051d24a6220843b088a24a2649c29f13752276240847f1139324626383ed0849323e3bb84390ee122863b7889b888a1ef244cc433088210fc45048979136226444b4c8d82ae05b2645c3f5005932261208ba895f7056c57d43c786420f1a643c1c102fd32160638c7e99071454030809700360a2a63bc47107f530d62388abe9843105c63b4bf1876204725e6c3ad06d9) (ReplayFast.packedGroup 6 0x166c57780fb0b5516be1b68253008630a40b685b502ae2b6c55982050966331a2d5c0410cfe1d5c1af879e8b4b166c02087c700822bbc07d83af076e0e4c2b287690e7e0286257820d014217d42d385b9071230a41a88cf48b3b03ac434838b0426342a2cdc0410f551666439820d100916562568cdf0ec10d9e12b83671931164e020837e8acb11cc23288148ac70ee447644ef817e123c0d88b0e89b3132c55e8c48893312bc2d385f9041a1cfa118c4c101c208c213cc279084908c63248388808308c40208467803e1eb2118c23100821ec222fc46508823392118c1ff04610e2e25e8357077e308c2754271804e346212fc4af159108c623284af0082097c11883af071609c40fe84668463097c020823108be03ec0fe876309321ff43f287cd0fee0b3c1df838f16ae32a224cc7a10932083423284af014217dc2d385bb1852094c1b68351156e13641c442718ffa1f9413887ec89b30efc4574467914a0834277438b88ce215a12fc041076208c422f8103020203ac0fe825e846301040fe823108fe2022118c04109b208c42b185650716164c1ca85948b270854419438b8716238c41986b1121203840e881dd145d15961068465095e13be2f78ab308fe13ba2b1c2130ac62cb41c5c3950715158e1068465095e17bc5598ac909df20f448488f5077e32a226cc47f10f5134e45b838889331df41cb87a084bf0de40ee873704be1ecc1068465032e16e462484410ed9097e40d886110f61a443d28c0301c2097a233c86b04e2213a22fc3af022d0e2e23f88d684bf135c519404183fe0102118c1e301da009c67f4041803e17642778041117208c41e0825f08be331423384d30932136436188f907162bfc0fe884089b31264167848518c624e42d382d9049e094430284ab19d232a4261883e89a7007c2ec84ef008222e4118825f08be331423385630ac9119e45886a106ae0e2c57f81fd1049117e4728cc50d66052c62b83d3093216bc2cd8aff03fa20d212fc87f08fe2202118c01f0082164c26c85d90462220410687e710161664343404184be007c2ec84ef0082117c25784d308ce159410686888acb0edc1c985bf0aca18043568ca916a631ac3454467876e0e4c0a58563041a16643fc835707162bfc1e984670f9d16660a583b7059e1fec1c98c391541158e0a583b70726315a269c3b70726134c34f8683097a0d5c1068d1719d617f2269c3b70726052c26987e106ae0e2c57f83d30f96119e41685aa88bf097c3d440418ac60edc02088650d2e0d5c1c58aff03fa20721c5c4bd076e16642ce85a10c0a2d9467584ea8083158c2ec825f07ce1d6c1678271008207f440f4041876e007c2ec84ef090a079425f8467075e045c07d838b0b4a169c2e5860508be0104275446788ce216407d84c302bd158e438825f895e08c62ec825f003e1764277823107260edc2b1847f0fd21fe4197880d0fa5158e3ea856284631aac118847f1a091f5607d87d5040d1ffe1978ae284bf21343ff880708fe219412f8819101b0f4407d85ab180a081a2ecc01f0d3217623eac21315911a66683846308d2119440645d9968203ec00f85d9198a1a64440890f11f612f45b285a70c0a32a42758c6b10851a662ec801f168203ec662869910a60e4c3ea8563092e126455a85a70c0a32a4275847f0426153c420485388fe243234cccc510c6206443645d9968203ec2ec87f50d321f543fd88030d122d941c9814b18711f563fa86ab0fa611fc3fc47d396ca169c3028ca916a6084c23f854f0f9d1aae23f88008d331fd43e987d910321f522ecc4af168203ec34c86ab072617643d4482d980a153a2ecc1d10726083423f86b51a26052c1bc85d911251aae10685bf0bde18042cf85630d5632a44168b65156a20bc24e8cdb0a9d20b656186b68d570edc1dc88ea8ac708342f7859f0b7e18042b186ab195208c45b28ab5093a17f4109847f0a9e20b2118c1d1041a16fc2b1823108fe1ad2355c1d1041a08c4355469990a61ffc43388710d320d5c5b285a30b4e166c3028aff16a631ac40f48538ffe201c40c847f10c920661ab8b650b46169c2cd860516a6084c23f854f103a2bfc34b480788fe21ba2ecc441066217623fac3b70fe91aae1db83b90d551ffe1db885e8bb3176424a409f83a22a8c04f822c8f4b11043ac446788ce2152346c5b9032d192668483728b2721b410687fe8b2303ec5b24271859e095c59482710b2603ec2e58b510415159e123827489df3364460446790321a34429835f86ae0d7a0afccff0416009c0af435f876a34345b2415f80560d7c0af445184ae2ca4660840084df0ecc4a2425f910e0cbc42840a188d22f7a04fc4ff0acd01be25c8be28083084c0c28204803f007c23b8cb9197e01bc48f87b0803f01bc3d0806f0f6201bc00f8789008212d4037847f117e2f842d18d1f114d01be04f8477197232fc020801f00de1e9c69188da80df11dc65f806f090a1e9204fc041003e027c3d38d230f19027e00f88a50082027c23f88d3096a1adc58185df0bba179c2c785970b6223ac1a983b918160dcc07983d2813f007c020806f9a460fc2020ccb9003e028402089230c92235422884b104be07fc4038879041a2eb410a81fd107501060508cb900820994549826f08ee01bc3e340418142010448b83b7003e237c4638d13126a))) (q (q (ReplayFast.packedGroup 6 0x11a4244474b8746046a39ac3b517f11b2e18283368d6712bc266849b15b908be107822e8487010c12146b18ee21dcc23e87748d5711b43c046a188f2077234fc0bf17291a460228b7c8a770324026813f0a751a3603881c501551a2e1558bae8d0f034c655467582622dfa324c0f901ee278a30ec0b700b113f625e84fd16a5181658b817686b3033c1ac83728c070e7465145fd85362a5a2fcc39b16b5176607a80f312dd175e62184ca8b97099c4db45c783622ffa2d3c4f118c9168e1598c2e8b3b011c59542fb824a2f4217cc2fb09ca0be22ccc417163a30822c9c2a50062015a13ec5410a1601540028172802303dc13e829f15c2175c0088003179516362578ce68ac712bc2df454f872e17d2275ca6705c6298a260c06d00e60bfa25fc4a701b1126607c80f312a910ae263842a890b23dc2b1890a87df00b4081820687cb09ac180426184c20d6c1b6424380e6090a03cc0a900f1076e01e806080f3025c0ed40358a2600d403c4243848600b20c4c45d031103fe07f811687bf0dbc49f438d895a31421c5c97515060a6c542438781aa12aa1b1ca9d132a2a7a1a8c049131d0bd624e836284e30eac276426d991e1dd2110c4ad18a5069e1108bb4832b28fc4ac829f147501f62608357059e0e5c1df82311a120e1a03ac0950126089a020c041003e0eac577810100fa07fc278869909ce07ec08e85c7007e05b40ab8159040a084c23d82f500ea0db41ba81a70766129c0ca8944834f0dd410983ab023a11ec5d3807507660f2c1918429097e13ac30085b70f8e11fc62488a3032f10dc4994195886210d422184270ee101f602081a700fa1a6400f83ab06ea2e9c12f8b59196a177c2f083e307ce0f942db840104a60db4253819503d6109c4418931101e08340cb425f888610fc3ba41a7834e010203ec07d0082069c0fe87c704da2bbc0d381fd003e1a6408080fb04e20eac1ba8ae7023a00fc0428ba102da025c0158157051609d4102842906da084c0f7835104be0e2c1cb847f11910e2e1c6838b059e22d212fc8730b32201412f891884db007c02081a703fa01f427083df06ea09b45738ba102da055c0ac820503de109c242438d89320e3203ec3ef00822bbc00f81a702020f2c19183ab09ce11ec0fe8375174e047403e8ba1085213663e3848588fe12144994499893216721f7c01f0756139c23d80750239097e44c825e834f007c1bb820080830fbc00f854f09e201041d584e708f612d43c687a7072a0d545f085a309e20eac08b811d01f6069c03a4231877e08c21f8c35506a623aa1f7c54f003e0eac27884e7008211ec0fd83ef08fe1d521f7c3f1003e13c41f78355072a12ec58184d917e20ecc03a4565898e109a2a7c699008215942a783950f520e5423f87a68a9f16342a7873d0b1a12bc66f454f887e11fc2a7880106aa2d6426c83bf0ff116363b3843f08fe21bc5ac835509b20efc432456587e21e322a7c20d08cf12bc65e423186ae2bf203ac3ab09ce0bcc632404180ea010400f83ab08ce237c47f8917077e07ec36582311089119e02084670a9e11fc480454f877e007c1d581fb1a4a11fc3668231108d119e23f891884630e541a988b7046101062b284af08ce237c40a88ff1112083448b83950081119e2b284af0f221eac1ca847f1116205c2338900897f12f425f883080eb01d40af83950f1a0e541f8425f8d1a31220afc3ef0f4d01d60ff80750d32097c257801f0b26057c261837b0a9e204c240880e8a9f12bc2e5825519c60834599415f895e164c1aa815f01f6169c2c687dd0a9e1fe22c6c355095e172c12a8ce306c608342c68d1b10c9172e4248467111d169e1bd801e8b27216c3f884671195153e1df825516020e2212fc01f0d3201d412f847f0a9e130c1bd8b2306aa12bc2c9825519c6315410684371109153e00f869900ea11fc12f815f01f60dec2d387fb0fb20e2c10982150a9e1f422d3c4af0b260954671820d0ecd164e425889108cf0834020425f895e11fc42e8041119901d60ff801f0d3201d4233854f04261d8412f88e910020d4c1068bfb04aa0dec449425f84be11fc401425f841a097c475835317f609541bd889488cf1a64257876108ce200441b8915042a2b22233c0750ec2119c1a9847f11d5119e00f84671006117c1bd87da88cf08345fd8255003e0dec3b5407591a611fc4684041877e169a00fc07508ce164c1d7804100ea007c25a8cc51606177455984eb04260814583811c8b8f175468045b9842a0e2a020c0750082007c3de45b587e6322a2d3c3570bf2333c2d3821311ba0e22061cd03005901d603a87b100ea030a2d7c3bf0fed16ae1ca83550b4b0efc26c425d84ba0db22cdc43f19691656015816c8ab312f40708ca90a0b2d541b944d98bbe17742d08ab319da0e221eac4b50a09073e07d806e839b2d4c5ae8602814331742ee40758b26007c1d7859b00ea07ec0508aef01f601bc3cd83b700de0e4c2d78351071215643a440a1896a2c0c2ee85970bbe16dc3d38c2904a61d2c33a879306da0ee41a88afe80eb166c57780fb00ea0edc1d7806f0e6601bc1c9879b08e602843af40758b360ebc39a87a708e612d458185e70b62177455985df0b8e17841f384d917ce33ec21f87610c3a19d42ca8793041a052c03a839d07722d4c1ea81cf039a2e0a2cdc5a503f6) (ReplayFast.packedGroup 6 0x20d2439c3a706d921c618a830b0622269c4d5886f935221b61588ad890d70dbc140456183ca0ef60528c9e81a303444d7893b016a268c052815518ea269c0de83150ac20ef2434cb3b1331034649d80b5134603441dec999027220d2155c19903bd03461de811f1276019c06889a708220c545bb40d182aa03441de893b0ac20c2c18889ab1352092408f80a7014a24ec64f81e5187e2694155828a8ac30344033811f014a14621dec1bd0362268c112c22513410bae0f2817c844b08942ad408780a631840558c1f035207240e1899f133a26840348153082605cc05b8c7d0a8a021c2b082a9176226ac22e82eb135102e60dd830306460c6c18f89ad135626a415480b90b660ef419d483d837a268c0db883d133d219e14f812a90cb07c42ad42bb857626ba431c4e91345218614a82a7051a09044d2485f81520294274885d879626b242dc12f008e079c3088575169214fc00781768c230024005861090b305dc2938c7090af265c0fb89a290ab26a43ad89a690a70dbc078484f86122b32426c2b11355212e02680c7015506d603481b50ae921261248aca908f07c44ce4845848e306a421c1f1132d21060698b6a801b003419d40f181e2265a1ddc01900560ae4145809700bd04ae05c8058801b0a7c18a85d117020a0400689a9077604ac4d6483f852a0a743e9483d83d607123e9cad9134d14ee03489628a6f047c09382d3970e26b20a0c0c90282085e14a851482831a7c29b89af091a06ec18a84170fa6154c064804d03961bcc0eb811f042e268c29d8141135a166418e823f183e0b4c4d443c7807a26bc1e38aeb12751f4e20b8315168a14fc13f8757802630821e3c0bf03760b5e14f87d285a726844cf81b305ae24ec05b87d305360b4c4d242d79342267c0d98153082e05cc29f85530a6e26bc24682d7134617cc4cd42d7862a0b5c4d6899b0176049c34342d786321d5c4cd83c705ad1d5e20a8069091a0c542e6869f8176266a1eac203133e25242a285610d3e1222043c087082625242a2856107aa1a7e22e85c395d226a229dc3170d0e13be093899a828312342098c61035a01240a8800b000a054c4cf81c70322064c10181d51332154c0778059127605044d68317025a17320a0c1c70a7626ac185814109dd0f56109848d082631840d68bb106160c5c4d589ad027e170c0028153133e071c29d893b07aa01640ba850d03ca15545a682268b87123420981ad02e60f562a285c307aa1122343c48d08261734300c06900ce267c2f7c203133117360d68049162a2c3c0a88153032633f44cf45c78826171440d42eb863e014c2098c1f133e252458f850719aa0bac4d28bd3056a24ea2e2c00100162c622d9c06b060a2e321e3c1230242265c4cc8bf10d0d04ae08f848f017e0c1c2d9827f168a162434f833b05ba0f3457a83c70052266409581291346265c0fb80f08b6708e456b455793320506090899a801b08ec4d2800d047200f44d781b1091e02fc183804b16f60b745e1403d8aae171c2ab8411053a06c424780bf060e012c49b81d5041a00f413f8579168a17042d48589088e11245e387570d3e0cec1ce858d0bde18042e28be70aea085c1de8b08807b123c0d880bf0aae07541068411053a0c1c025800d007a0a042bc8b450b8216a42c4857508921d5c34f833b042e0ef41ce8ac0807b003424781b1017e155c0ea820d08220a74183804b126e00f42c485cd0aea1a7c19d8757028100f611d89a50026001c24781b1017e155c0ea819308220a74077853f0b6601640b98447127626741fc803d174105061ce81410776315a2abc411053a123c05f83070aa6155c5a2858b182a0a0434f833b047208fc1dc82dd13522bd44d64837933604840f189988be3145456a82bb002e269c2f880f0906b13a44d6483398c2122c24689ab1342070c2ed4831984a284a416c82d14320b944d5482d85ce0b7c4d4482581ee039a40fc23b1829207600d828c819f033c2ce457d85be1b2c22e85870afa0b422f8c1e50be11b2e16f86ca903706ec5c64819841604dc102480d901a204e409814b028a1b4a409c76302861b7a406c6770cda051c329480b853e0a5c4c3480993220a8454c4807897208823ffc39d0ffd201619783d6900711dc1d6826b0981200623c8ac48ff710c415089ba8f7b251c3de47f9968a09fa3fbc5eb1732227a206c47708191c46388871b0732241a3f8c211073e16fa3f6c46b1859023605f808c8fd3131c0fc47e797ee32c23f2c019173d08b6106822c8fbb12e41da8af68a0b0d4c25e8b53077214122b7c3ab0209096611e82d10ade09623edc03f17f9140e1ab85028fb30ebc1b647d5835a105437947d3862a329a3e7c125017a147a3e6c31b0521043e25883a30b7d04263e6810f021226fa3e6c9b90222292a3dec7bd134d1f2e00d805e8f7b27e408589f2886b10d43de87c908661f0a21ac4350f7610e43db4435886a10fc3e047ab98b202aa3d3c02504e91e9650f836f142d1e4e04980a706911db600b876c8f232e441024649827a030224cc6490932252a046c1b101191db601482748e33048c5b180e28def03245e046638e32198c0a586f6838b056c0e2817c8ed7327c01d8761812a2b523adc31f04920a4a379cbd904fe1a3e0068013162919761dc868f0296051c32e468f8d1e0514379475788de)) (q (ReplayFast.packedGroup 6 0xc6c4cd80bb13421d5c0b784288eaf267409e89ab063624444d344238846268c3ab81ed106d1d5e18181a9133a0124069899900ce053c00b851d0aea2c5c5a287cb063e0c644d389ab082e1d5c181809704fe17443ad47cb81a62664033814f060606a44ce804900ba14c42ba8b45012e033400b89a9113e26b4191831d134e26ac20b823f170209fc3adc93b052a017a379c2db1351192618a831110a9108e0698bf4835307c40d444218842108c25545fb802203022e3c02702fd06a6013817c829f053c0d4802702fa053c0de887e8a8b2e744d34539826620dc0f689a28a6b0044075452d81d6265a291c02b05261d6c14789a90a4605544ce452380d60c8c4d68295027a01240dd82b7135e122c4cd8127109d02e620981bb02e615142c580b8866f0acc5d44177804e0044078830b027a103c015804709f205dc4ce815b083e267c4d78069036e122c28e856d0b521614244845d13520c7c16a82dd107e0cda0bbc4f902ee01a40ab899e82ef06ec023830b027a054400885750a7e05dc0f389a303862a5227cc123133513be67c8d0287bf06ec1b7841710b10ef61858315062226ac4d389a900e6176a184c12f008e04f407b8309077a141c077852301c6002416343bd827a164c4d2824700ae0a5414f82a9134e26bc20f828e861304bc023813d0002000c0718b35058f0c2c0de85748503268c092899a84fb0c5420b827e842f06fc29641a1934e085c20881a0842f269c11d8307052a09fc5a285890bf6122c0d0c2c9135d062e4d289a704760c1c0258073052a04f400883211336062c02680c710962e245c881c3133a267c4d18417024a1fe40da418b9336269c4d282951276047c11d8307009604f44af827f01ee15ec4cb88650c9231e44ce81ed133206ec4d180670f9d06260088a9482df0b1c065851481cb13bc18a81b700d205bc0728069036e0c5409e829f09ed05be025813d0a3a2c5c28f857b053e004420785d110d6004c4cb80c103ca05dc423413f8382077c0c98321023e26a45c085730a8e06644cf81b708ba062a09cc99f02a204d60db8188823f103c072c41701a330ec4ce40b7802206a40d8884b1341004607280d1016e26ac00889a7014e0a9444240d1816e26ac09e80d1061226b408f886f1275047e05b89ab01a20c144d48011134e0ae456c40d181a2039649d8011134e0ae407240d1933602dc4d5813d01a2267408f8067000200244cc8135026e265c4d180f719362f1208fc0b7135604f409c80d1133a047c40d413d817a266a09cc40f0022269c09c893b057200444d380a701261f2c1464139881e00444d3811f014e04f409c828d034609044d489a500d600c4348413d81a226740dc816f134621b444383bc827300444d380d1133a047c073c2b70b8e26ba008c0d1133a00444cb813b134606e405b89ab133602f407382d71275039e07280b713560c1c0088997026a2664033811f01a22674024899b017a04ec4d181b90aea2d140734011816e26ac18380d1133a012408f899b017a00441b789ad027e04e44d18999183a06e40f380670aea16745a280f712760394073c29505920b044d78b4b1349004605b89ab133602f418380d1133a012408f8093002224ec09e89a3026e266403380e7034215d45a2821705010686068814f83762672073c0b71356266c18380bd002224ec068899d0126039a09ec0b71356266c18380bd002224ec068899d012606e442d80e7882a31fc4d740b7816e24ec16280b7127603960498514816f03444ce8049023e03944d780b7134604ec09b813f10da266c4cb8999183a26b405a806701ce04f44d38317177a32244d089a5035a00c4586413d816e268c09b899900ce266c05a813f135a04ec4cb886d01a2267408f80a506260dbc1a883df134206cc296899e81cf0a5415e82b3134a269c0188c9b144d02de07289af01a2267408f80a7012602940dc80b7132e04d409e8999135a266c03380b510f2039c4d081a104fa14d40a7427d81a22674024811f062e15b20d0c2291775039e43c899b016a03944d7811f014e024c11580e7029f053c1e682c30699039e43c80b7132e266c05a81351332019c09e89ad01a226740dc8049023e14d429c856d04fa0c4c2078881134d02de11280d1133a079c08f80a70126029405b8b6701ce26644cd813909f226b44d0836f177e269c0d082b107ba0d3205bc529162e03444ce81e7023e02942168913016e267c4d0852d83322efa072c0e5061f02d44cd40e5861e03444ce811f0a5a269c20a82a10de606e44d1886d01ca221e58d805a8a5b21e4296486d8276266c07b89968a5b21b44d4886f135a0c3c053852d16de22165ce89a48a5b01ac068899d023e141c077852d1862268c09d8137132e266460e8c728b8f06ec2e3430f811221bc4d68313061e269a437c0d1133a047c09e813f132e220c4d1430f861e21ba441cc9d1335220618789a910d30ac40d140e5823e04ec09b813f132e307407289ac877b04ec09b899b10d2265a068c0d103e20ef2068c0d101262d7a43fc1eb134521ee20f817e8ac324ec112c0f7133503464cd8997127603dc05a811f10e2158443d8001000616740d8822501a121ee07b8561016a047c43d8055001230f243dc879008a047c05a856116422c344cc81bd026e268a43cc99b01ee265c09d89a3027a) (ReplayFast.packedGroup 6 0x5bc4ce8863039201744cb8131010e269c1b780131332053c0668181169201a40c1c203133d06060138181081e05fa0b7c05d132e05bc0f38189134505be0b789a1010e269c20b818300ba265c098836f029e03340c08611169106260b789a1010e269c20b81830022079454a4183810e269c02e8997019a06fc0e1899f1346079c223867482df1a7c02e89970262021c4d3836f029e050620b8bd90d1e0a0a009c16f133a01744cb8129010e269c0a78417062a004c0a089a10d3e06a40f381c71345050600980a9010e269c0b7899d00ba265c00881bf0386267c4d1815303ce0f7c0d489ad027a0f644d54013810e269c0b7899d082e01744cb80cd003a00840088013015a04f405589ab063a0c644d687f71351004e04389a7062a05bc4ce841700ba265c0948067008e053c28e851f162e15ec0d4818313420504610893b0026001414180e11619060e02e899702de26740d481e71346060c0c441a9810e269c18a805d132e04a40a7806702de267420b8b108307021c4d3831502de267420b805d132e04a4033814f03ca2c440c0c087134e01744cb80cd003a008400880ad027a02ac4d5831d063226b428889a882df009c0b781810d3e321c4d0418182de060c01381a9039207044d189a103020aea0d4c16f0b8d060e0438315134d05be0138b27030626bc0d4813d0d3e26ac4d0816f0eb506a620789a3030626bc20d81a9010e269c18a805d132e04a40338047029e033400b801d0042009c008851f169215ec1b789ad10be0cdc4d08b79167232144d58c1712762a9c26b8b81070226a415f818a866f268c0d48087134e0c5415dc05d132e019c02382fb133506a604389a7062a01744cb812900ce011c0a780cd0052009c00881e5090e268434f817d0a2e02a429782db1352227c42e418381f6021c02e8431097e109425480d88113035c210408780ba265c27c805d132e021c0c1899d03ce268c0d48089081e07940a78011038e0aec54a89a08577053c34f81a90112103c29d899f00ba265c04381e713461a1c4d782bb0b9a019c2f742bb8052123c19b89aa838f070c0e389a1133e1a7c29d4183810e07940138b39038a05f44d0899f03921a7c15d89a281cf268c60f899e811300a4149808703ca01744cb814f019a005c01380a9012e0c0c191831f0636060c4d689a913562674098806b027a022459780e700be1582073c2950572039c49d4175856e26ba044c31b135604f402e8997008e0c0c19189ad0262053c18f89a900d615b428380870052038414782ad057226942c9893a810f01744cb8047029e00a4043830306460c7c18d89ad135226ac098806b027a147c2c58089051e0a5415682b7134a26bc24586ca8113021c19189ad00ba265c1818131063626ac09e80cd029e0c7c4d4806b1692011c28f858b0a3a2c5c04b8017081e0a1c02f893b011226bc20f817513390226154848b171d021e014828b09122b8428582b9127602244ce808713420ab415b84231349021e008808703820ef2044c2b912761224570850b0a522c5c14a814f0a92149c4d08089010d149e14a814f0a4e01622a4c61d0a4f00140b8448980ba265c27c805d132e033407182b90ac110762e28b10810f01744cb8047029e00a420e81c1038606fc4ce89a3133e04bc03484890aea04f404344478a4e31b220ec05d132e053c0668029003a008400880ab0bb6212c05689ab1276266c07b812301c6167457080670002142c4cc805701ae0a54154841d135d0aee034805d132e053c0668021002204bc15d89a1088e26740e08531109624ec4cd80f7090e0ef42ce44878382009c17544478a6201744cb81e702a604bc0348047029e00a424485490aea121c0c642bb80ba265c01482bb133a079c298844685770aec298c3231069122629f8b7318d9111e149840f18da15042ae8bd513350e16191831f135a0e144d442bb829e01744cb812f008e111c0d585a90576103c20f8ae9135e26a4246845d091106060f28180888f0c442e1442397a626ba0d4c30300520c2c043c84d0515017602e8087134206fc0e0899f133a06a429e8423081e2522211c1a90a7a017404389a1038226740df899f02a6108c61089a68847017405482bb80520a4a0d4c05d010e26840df899f038226740a980a9029e00a42a3818d08ba1bca043c087133a07c42fd40878d3e06a402e80a901a62664033814f0052021c4d68317084624ec0a089a7088e103c20982bb0519111e0a089a71336012434f851d0aaa025429d899f038e268c2f9848d057614520a0c3c7028226aa043c69f029e00a400b8027010e0c2c18a83110c9226ac4d389a9081e2ea43458849066e0a544d2893b135e12345e9850d0aaa17040ea8b85088d021e024869f03520174069899900ce03540a78029002e14742aa8b17010e268c211893b133617cc246848f135e2b4c4d544238352034c4cc8067029e017405480290022108c4d3841716220794060442385260a2c20782951719021e34f80a9012a00440e38687133e26bc0a985f1184224ec04389a68353034c2ab40878022021c4d7841905250176211805d135200a416d405d8622008400e8011084602ac05681a9133a034c4cc814f019a21740248067025a0174298889e8847108c0d480d30eae1d6e187893a8eaf266409e89ab063226a418e89ad070a)))) (q (q (q (ReplayFast.packedGroup 6 0x1644d78021009e028c4d480b9134a08ec05b40b9857a2932051c04912760c3c05140b7862a16640a98217133d028e035804f0376269c18a8049127601145de81e103ba06fc0c98281133e147422e8153167d013e01089a700be00444d580b71352028c4cf807117222e244ce80b9009e265c024893b09f217fc0dc80c68147269c02f8049127626ac05b89a9170215e458b811f025a26740d98c6d014617fc0f28837132d04b608f81850042004402881c118221eaa08fc0b71352269c4d5811f02432d844ce411f80be012449d8b810ae6151c0a981b30bfe0a0409a81c316d902de05b89aa81cb0794068c1e701e102e6008861b172102de010801100e62e244ce80b9134d028e1838049127604f4022823313460a040f381b50a7e31b2010c9a7015200840f0805f016e267405180b91355031e11989a2817306ec05c40a3809224ec4cd80b5060602a4051809d008a004c0088b79063206ec4d689a9024e01ac2ba8b450bd614b205cc049127604f416b40b780b2017c18189af016e26ac2ad899b009224ec05a8013002205bc4af89a5057a0bbc1a3856f043d02de024893b027e26b4072899f038a02360a7899a80430c0c4d380491276017c01089ab027a0a7c27a894f015230844ce808d13520c844d680e5133e066c11a81e0811b0c0c4d3805f009224ec01089ab053e04f44a784f518422674166813f0649008602f83030152028c04e801116f20c640ef89ad1352064c010899d042e267c22e85ce804308fc024893b011a0a0c2b985770a8e2b8405b81e5031200844cb8825133502de59c81c50271023600980110119017e02f899d081e01644d780b7082e269c05c81a3018e26ac2d183c50636077402e8bc8818f02dc6598059135e02dc02f899d082e269c20780b9034626a4024893b133e031c4d282af01520782063c45d064e0c4401882a5105a09641fc8454816f017c4ce840f00b226bc05b81df015206fc20b899f134e0abc4d280b908aa0a340d182391352031c4d585a300ba11dc17f40c78622012449d813d054a22742be40b980b205d205bc059135e02dc08f82b7134d02de02f899d03b202dc20b89a6816f103c00880b7064626b41198862816f014c05580250519017e2078c3a80b30164207805f01a102361b7808a80bf104c02cc059009e265c024893b044a181a02ccc610862012449d801100b202344ce84290376017c5c880ab133e1d6c0e180691292268c29f80b7003a265c09781e710e2107205bc04912760a9c4d28ca510e230c44d6408d80b231840088b89060602344d380b713560c6418e883d135226b42ad8049127601ac1508189061e13da05bc04912760a8463080130ab605542638845134a071c018857b0a1e04aa046c3030382318400980110bb60a2414389ab011a00bc56f817902ed0236024893b0382318400885db13560aa4245813d0256143428785c10b16112419d84c9079a0e0a02cc05901a1022e421885280b3012449d80110376017c5c8899f0eb6252458f850700b2269c18a808a80b3012449d8861009224ec02c803116ea269202fc1bb18c2012449d801101520c0c02f808b134e176c191831f135626b44d4848b055216cc05c812d0266054c4cc81831345022e1508c7a80bf1d6c024caeb135e012420889a708262674207805f012a0eec0bf405f95d626bc024840f0822269c209899d0572017c609881c8093012437b89aa80c706fc15540498092269c57589af007a26845688049134e2bac4d7803d13420a74245813d13360b044d281c703422d144d6858903161b2c4d4404980922bac4d7831b1356122c03189a10f820a1c568406380920c7c4d4806b13360c8c4d68127063626ac1e78aeb135e122c09e8303012e06c43e08629050e0ce40318c24809331840088049133a022c4d080c71711022e024899d02aa266c59389a3024a08ac04689ab0616022a046c0c90569022e57589af091a26ac31686290119012657589af18c202dc4cd80110092022c09281211346266441983d480932bac4d78c61016e266c0c389a10d3e123402485f3134621c434340498092318402680130aa6154429f8bd702e626a40a88249007600b20c3cc61016e013400880c71722212c4cf81c31346061c0f3801d132d061e4a485410aba087411489490a7a151c0a98187032607720e3c307052e2d0a0d4c3c713390626098813310ad0606291887a82df03dc421414f83ca07c40f581f3132e0c244d1408781962eec11a847903bd01761a483a9069900860fb8862803b14d4009c087134e0c540b789ad0022004c09e8181135602a41ec401380ba265c27c8189133a00744d18087134e105c0c4899d002626640a7853b0305007602e8997031226740f381a90312267404389a7029e105c588816f135a0074010801100d626a4190851b015506a60b781a9135906260b789ad031206a60548011079506260c4805d132e06a40e38560835306240d4893b038f004c4cc80d7010e269c013817d02fe305c20d89af15da00f44d041a980ba265c0c4816f135a06040a780cd004e06a428c812f1346009c59241a9810e269c14f816f135a00a4008806b000226a402b832105aa143c1e182dd0b160f3419a418982de26b40088b871355060600e8021002202b409e80ab063a26aa0b7c02702de267443181c905d6) (ReplayFast.packedGroup 6 0x83404f411f81760bea086c4bd046103f6238845081e30e841b340ef873a0ba2073c24104960db2072cad919120bf2071c26505ed037e1ce82570fcd03761a78b0a81a30e7440240cb9002007a063cb65021a1cd201bc35309720e6c58185f90bbe17742f3858f0b2e16c46058af306e60d641e88037024603cc06e80bd0a420532050c0a10995030e1aa84d281730e8467040b781b6175a059c47909cd02ae10785f481470e8c06d85011815024625784b1111902360e282050416072409b822681170ebc08e4087930a0b8c4c14063936628f202fc24d0515017660c80c280b7271c1728a5c80b30934147405787260edc61c838880ab0154219843b0edd01563b884410f6d014e21b87ba8007000c4948053088610f44934053925224bc1fc8929032d014640f831509f5009e013801702d9013e01d80608093094416c404589c60c0201ec49d07462fba018c1d1045900be245848f150d008647383b9120900760c9801e80270d5c2d2401181c207a2007c4a7001b1f641298400801708342c6400988f2007a003c0c501010016271811c8007225c05988991145000600089a300062da44ce4001837a0002001c0010372268c0d689a1046606cc005899e800321c400e8997009224ec112801d132e13e40008005133a180400e8997000e02b4024893b008a2c34001859d03ca0022002c01d132e012449d8225000200744cb860109f200344d0801d132e001c0568097009224ec022856d0aea2c341a885070a7e001402d8173052a09ec2078291134d00360008601003a265c003899b0246032c4d580ad012e012449d80450ada2c34283803100b6269414f8544800300744cb8007015a012449d89a3025e266c07b8001085a2672000c00100130554003809502f900064d180070122004c006899d001e01a4035899f1352056c00082431349000600780090002079400e8997025e001c0568049127600444d080cb1356266c15280f7187a015a008c00f0012079400e8997025e012449d899b01ee038c294855f17a9003e0f2800f000e02b4024893b008a26ac065899b05f62682007c049011a24ea006c01d132e268c0978007015a0124441893a801706640ee4007800e007427c8996800f00bc4d58871001a269c0298021000e26740d6804912761a7c009801100a2267c00789a500620a9401e86910a0e01ac0058b1f135205c418f81e5183e0172007c871001a269c0108007133a06b4024893b0d3e0114120800f0aea01ac4d4804f081e171414a8ad8809f00344d3806b13520c7c003899d055e188420989ae801f00344d3804f051614fc024893b008a008434f8871000e26740d6800d134e0c7c4d4806b0a2e14bc19189ad1866154401789ab091e075c11480a900a2267c00880551346089c0f2820302e22664007838501f901560068531134d0146438800d134e0084003899d035a012449d869f008a01a40a9853b035615d4207854b009e068c4d4845d0319013e024893b005e26ac077803d134a003415689a6807b00c4152812a805f00344d3831b00a6012449d8021000e267434f801100a20a0460f899f00b2103c1e289a5006200f42bf80ef0a7e01540178912807b013c00689a706360164207828d047200f44d4801100a601441408c1f133e11744388b9705a1016601e89a9001a269c18d801100a601441408c1f133e1174003899d02a600840d689490a7a151c0c64051807a26a4035800d134e0c6c43880530042001c4ce81ad0d3e004402c853b00a2039a02cc00d134e013c20787cc80a321c40108007133a06b434f801300220394588404f801a0ac44d3403d801a269c4348007195e00343e9402f83ca004c00880df01e1003600689ab005e14dc4cd402f802600440758021000e26744cb800d135606b434f8011062a05041b782d2801b00840d48007800e072442f89a2800f0144008800713562cdc4d4802f001a269a017c00713560144008831b18c202aa006c00713560144008800d135a0c7434680ab00c6267a006c0210026004400681b1047e0c34035869f009224ec0228013002215d45a2802f0bd6022c141402f881e30da006c189026203c2003c0510022001c63080ab186e012449d89af05520084249800d134e0a1c3ba400d807a0082003c021009e269c61b840f0362123c006869f009224ec433802f000e00c42e889a50af210240aa855502da064c0ea400d891e0c1c024893b053e1a7c283850f0ae2162c006404f883e0602010c9a100b226bc010804f133a107c61d405d81a2268a027c05d009e26ac09e89a10042014c02f804912760114008899f00d206cc4a4853f162e021c05180ab06060c8c28e89ad0a7231bc4cb40a3933e01cc03189a8810f267c034813d009224ec02281c313460a04163406388ba189a02ec0631341013e4d0801100b226bc010831b010e267402782b3069a01742d186a103ba13b40b4845a810f070420f8c68809f01644d7802106360acc00880531722267c0db805d0b460b740a9823505da0bc44d489a50622117411e82d10b02152c0c6402180be01644d789a70042013c05182c30692017405b808705ba0c54024893b037e267c11a82ed05e226a44d2845d05360b442f6827e816f08fc11d89a901722692051c12100b226bc0278021134e012449d80a3135202e44d2829b134e)) (q (ReplayFast.packedGroup 6 0x90e25a81730112090c3a581de848705cc044807d16e207dc623408980fa090c0b4808884872dc40b48cf682e719f4372824302e6066e1ba807c82e708e425d87b3073e2aac08d85e7033616c40b98b0a849311845dc8c96848712d4372878f0746046c0cd87ba847f12b42fa85e11562046c25d8748847b0e8432c423184621c0c1d086fe84630e8c1d288aa83ef07dc118423b88c61aaa11cc05d0ea908d625c84bb105d08c645683a50e0908b60a18182844f081440c8226835f33140d7402180420edc47841e983d21b4c10686ce84571b44108872a844b089441183a1105108961ce839b104105d60ba877d073e1b5a10ec21503990756687871a836f1bf40ea407d836e01f40c3419988f22ee203ec445043a0174218822503321d543e287830cfa1e7403e87a883330fb40cc4225888a110c3dd421f8ff60a644c082a3131108762648380842f1b94108873c84131f4410886f083ef0e8c1d0870083d30844107872c83cf01441d38382837310140d94089811210e40df4089811206e20ccc26b08190226231846f101d017602e808903320dd40db41998332022463087e303c30d6c1ae8132811302240e441d78dca10e43704089833213241c08c610862075c0bc8c9102d205ac0448aee83bf1e2c21c878e83b311fc5c541d787da15920eac779074a1b6202ec05d03932e2c23f84390f7d070e0e084390f5e0e6c3c541c18f660e6c3c741bf954a1cf20dcc93108d220420dbc1b7099209b20dbc445087a1f0202ec19908620fb42638427033201741f68c6102f205ac0d441b58cc6050c0a386ba83670da425541af91de240a0d6c375078106ae6648b92835304c460b41a798f2081a0d1c4b507260edc46741a18636017a0cdc4650f8906660cb843f099201340cc819b033b0dd43c7419b832e10fc3ce8ab10b561ea20ccc197087e1e740fd8198806f0ee401b4199832e10fc3d9867d0ece2ac40a585e70b621cd43d441978f76063623f87b88317081c63c81f8831305e421541878eea11fc3b94185827208120bec0e109f905de1b6835d06b6059c0b8c161005905563b6814c810f021c2a182df05ce250a09bc3930fb9041609b81168193009c082405181920142044c0c90111054606485b4829b0324422414181921e4209ec0c907dd04e606481a682670324563402d819200b2098c0c9154d04b625c8be0816702cc02040c38742095c061849b093a16f463b411f817232c2078c0550ee903a60bc856481c70e1c0754087810e250206fc47701c503361a9845e819318ac23f8622818711c406f40ad872a030a047c07b132617f454d407b992604c44c6407788ee09ac1d6896880b71c341df8708809b013412f88a10f7501363e4889b0eed00be017804e808f019403589bc8067019c59e402f82aa05f401781fb0ed500be0aa82c105922bb4023832716d2103c08f8295007601341048205040e071407d808903ca131c0fe8ad50072024c04b80ad029a0be4648842506162e841f183f30b6a064c1f780cd00b6325c1e5802f096a2c0c2ef85b70b4200cc1ba8141023601dc0b9892b11f6243c09688c280ef01dc10786e48067325c1bf83cd067616242c38b450a26023c1ff807b038e00cc4e9408f9256243c46c88a7118500be19384c7084a12a417c81e5081e00bc09e405b87960c9c17c81c5098e0794207829502aa32442128ba107e616d40c983ef019a03241ba8785005e1b34470892f126a023c394402f861600bc24580e900b62992074c0e90a5615ec09989dd030a2a3a064c32705f21214064892308fe2492064c785064e0cbc09c84eb138901de03b8cb4811f036c0784077887e1d9a02ec4c906fd0146553836c809708ec025404780762b5406480ad012e024c047815505820b243b581fd03f6131c0f2803915da2da4207811f052a013415c805106fe2a9c3ec87e3095601745d080cd030e011c66183cb032619740bb807713c101461e68047898e07940238295084a05c42da8ba1019a064c0c3812302a2281450e8a131416285400081af00ca01420c3c04714d2296c4e18a5714c2294c03281b1025e01420bbca151436144450c415181e601dc38c89d704562742025c04b062a2d1a08fc1770ed607f43b5803b15aa025461b80c9012e023c01c82c102aa01340a682f900c6047c553813d0f09047e160803900762b54064876b012a025c61b811f029a018c17c80930f0a04f406b837f179e041209ec4c709561f8c1f1877f027a166c3c1414d85b6093c60c4089850a0224016411f809a00ec56a808f012a30dc3b5811f15d6131c5d1411f89520532031c9b300c626d41738a448067011c01989c1139e276c035811e806704bc023818514a227e452f81af006605420c2c065008e047c03b8a028307085410784de82fb00ec0be41818f921cfc0e8876882fb1d840bf40e98246178c3d280e882ef07c43b54175873a33ca0b9c91d077223ea0a0c1410e020e7c45f4171889a32420b7c093014e0d320adc3a50d3902ae23580aa82a70cbc24a4015802a1e9a0a8c2e3060a14920a7c39f19ad053606c85b482830e741d2871c827f27f42ec8a28827b1dfc2358782827324946568728826b0d5c1df8370817311c405c40538876014a099c31310d504c614e880a825b0e5c281404187f20102095c19d160d04861d6825c813f) (ReplayFast.packedGroup 6 0x53e107814e852333fc0528aae84d3082c40c80c884b72b6c1fb4171989a05dc134825b02e109861ba80e6847f1cec3d887f10dc508f61d382608237046c11e421f871608fc10f428d93d60f2212cc49913ea259407a8a20844f052c113425188fe0942113c1430ddd064612c819102961c7a0ecc96701ea288a0c8c69b04b21bea052c0a50322206209dc1e3180204ec103408797d2089a031c1d9010e03d4031428992fe2a2c1528a90850f283c11dca3901e629620b9c23b0ccd03de07b817312a50a164bf8a5901f2283a141c2a705522a22140c0a9199509fe4ec8a9105ce2a2a136c809055226544c5425d84ba11c423987de84cb25fc548829f151d09763f78475115109660a2814310f908ee36081470d35070e11d81c284ab06d434a4233902a08443934223902e0844394419b8d4e0e8c1ca865e820304041118206827f102422b40f7827e03e407b89ee832f09744b0419584aa1f22085c195032e2574079823282131ef449e829b021200040cd810b13e1065e07a8197033508fe152829f150108ce4a6895083b320b44188a10833727dc14d89f8832f03e407b89e7053627a2014c02904ed06160c2832b06621e0a0c2c7b3065a1df2073c04f01cd05ce2ec896081cf061c12c819702ca039c3f283ad03fe01341b481d915b611840b940e784b207ec0ff819702ca116c1c183a701ce023c5ee815702c2318423d8343067a06120cbc25918c208cc021813106d607fc132804d03b211840b68479033605ce259823f0996177c2db8173032d0996119840b03b307fc12c838306d62f7209ec1d9027a2e2a12eca49054a2902119c26503fe096463081e702d6059c119825903fe0e0c1d38bdd08f607ec073836d155a1ac40fd825903fe0e0c1d380e709e231840478343067a04e411b4233846609640ff8c6103ce059c68a8204847f08a412e823e84cb07fc12c845b04ca0e0a0cac19504da174c4ad41a78a12069a07ec6a90d861ad407e86a284f7165413b421f92e20a5c4b9408f843e023a136c2a50536290a132c3a7080e2f7212ec1ff04b9039e1b680e7094e12a4147828b084e02a464f425f86460f8212ec47f0f9109660ff838084ab10ec3e1425189021c8a11fc76503fe1f1a0b1c4b10bee16ec12a83fb093e2fea09ec4810f7d0316401826b075a11dc1308ccd007e01440b18081012e031416d8af881371bb41d287de80e31b7c1cc87a0807b00f4266406d80e201b404d4105827a0414016423d92060e6438b423b841e083432a4239828a1f5a11ac3950f5108ae2ef85b7094904160818105180107162ea81c5040908861cf838c84130e8c11e41e188d21fc20e4c1c90d721a4c43a40b3876202ca09ac4bd0269075662681e081d30fd4074404780ce011a090c35b0241050609c8140807b125c01e41c98dea19840a587168387195c1088680833b232c00988d08337059c2b3417399ea100208dc393073e1c3a044c399074a22ea042cd0f03aa0e9445e407d823605a40e4807d0236070c0448085003e0226110805d00fa046c5b880890412066c0ce837502ca05cc67f8aab01f6177c2c785a109ba0fc41b2822b0422036c344422b8e4a229c389422180fa046c0e18221010a007c110c05d00fa022411584bb033a0dd41108b030bbe163c11a8211044a19a211ac47f0dc5067603e811b099206741bf422598b61cca110c6d904221cc20cec16b18c2099c2e584e502ca0142096c4c90401046e08d8239025a070c27884b500fa19f40ce83ab06ea1e3c58185dd0b2e1e74070835306e60ecc5e785a706822e943ed419d8cfa1b943ce8ab10bbe163c62d819c8387132402e8200825b04b411c812d0441066e38082110fd505ce38282110fe504b6096867d0f662aac2ee85970f3a312c3d4412d887e1eb433c8aab0bba165c3cb8c4b0f45022602e808902e610e43a8805d00fa05cc04481c30872066c096837516e21d1c3a283a1047d04b602e808902e610e43a8805d046a02240e1807d16e208940b98439033612b42fa812d0e9108d60e1807d04ce05cc21c819b0112017463084ad03c21d3436887510cd605145b887ff0e89088621f805d0e9d075e23f86c2811302240e1c173023710fc0c64089838601f408d826716e205cc21c819b011231840f0817500ba08fa0e1c07d02362dc404488a500fa05cc21c819b1551046e0b9843900fa066c04487af097631840e1811b04ce0e7c0f081d68337118c3df8b7104750226044807d06ea05cc03e8aa903922dc40cd81df88fe1e320cdc3a108fe1e020b9c05d046a08840b981df075e01f4630819b192e1a64125c26302ed066e0cd87b302360e4c3d4422198c205cc0ef807d04ce07860f087d88337066c0efc17303be1e3c11c84bb04961ecc1cd82210236303c34c424b84961e72110c2390976325c1108782849719f411c807d02e62aac2ee85970976132402e835301c20dcc1d9824b0682169c100424b992e201c3c141df896a01f40ef8b710112046c121c78307421e3a0efc1df047212ec04482430387070c08d4243847212ec02e84c90112046c1d0878308ee2ae4100408582d605a45b88bcf010a031404980970796169a0fbc3a908ee139a0b9c17303ee01f4133816502d63184098824300ba08d4044811a84870e441b641f782e6022403e84b50486075c5b881f70235))) (q (q (ReplayFast.packedGroup 6 0x123c3c14063875209bc1f04061839600e43c28045046e1da40a587b51576060201ac49300ba1f22017c0390dee2c4c030829505920ae4576802f14fa273453c8a7f14f629b405e8307082a018c0e38145006a15ca030cad10a2a01845008093002e03cc0758a2e808b1384022400180760804576823709c613840738039000a1bdc58982c9060200040178a6f139229b453889ff14e6044424982e70e01000601d820101ce0ae416486f715da08dc01c8005052a0254143800113ca26c451a8a2f09260444372400181e6048c0008a0b1412280405783070fa902560f18206807700ec027844f005e0ae42144059891a104c3e0403b812a135c06081fd00b200ec0178ad501520a1c57280cd08260082066ca0d01e628da060c039179d02a64ff80f31455025605484d106f6145403080950126006400b817f01d607e402940a983fe204a043c6630252051443b408384ce0752031c2e7159e071a02fc03f174a05b202cc0ed0182005c0498ad480a7039c100805300b20fb4225808280b3039c100805900a6017c26b8c4f0986018c021810902da2e840ac842680c71f64254808280bf039c1008059189e014c031837d09860eac0e2842707ea0fcc073810502ce021c054805f08510246144828312fa0a8c4bc406381ce2eaa02cc0e70402014c26184d709aa020c25483ed07e6018c02c804304ea06645cd405981ce080426b805309aa020c1f6806306ee12a402784c3179a05d404881a10492061402c409181ce080402984d709aa020c25483ed00c62f341bb8175009e09241a3808f00b1020e26184ab084e2ab464f80a900bd018e073820100a6130c613837d009e039c10084d500a6130c0788ad900be068404b80a70182056c1c883a9192e020c04880cd00c6058a066c7790f021dfc3c180cd0ef5058e33e86710ce619e4066867a81e3014c073820109ae07142144091812203c4337415b80be068412f405398c2014a08fc2a9053a25ea078c6d50e8608b43ac40598ede1b543a18759101a12bc0c1405383ee039c100805300b2010c08480f104f504260b084d509a220040aa405980a607dc22a80e70402013c35884d509a20164047811f04e204240d28bce823f032c1a3410984e22f3c17987da80ab0ebc0bb405383ee039c1008053008601542688bb280ab014c02181f701ce0804084816102620152084c0e70402010c078c16d02b213440d94029802e00a202ac4d1048d014e0fb845501ce080426a84d102120df4027805900aa023c02980ed0182009c55d879280a70df40278455011e0f74230805301ce03dc0788abb02b6194c338866d0cf2083c0b140f188c2014c07381c30ce219e40cd816280ab069c027866f08aa03c407b405380a601543e0410981ce080426884d503ee11541bb804f00b21ac4047834702de2ee40cc80c905e6042408f4185901a0614640896c83ef0864073820109aa13440dc837d02d607dc139423188fe1e6a10cc0e7040205a410c81d509aa0df454983ab02d6021c04a8d1c8433039c10084d709a2013c02c816502d21ac4047823106fa0f74201821884630ddc062834684330a44255409f8cd219b404f867c837f27ec4b680f51449067633e866903a219b20b8c3b70339047e1288b8a81ff1f2423f87c681fb09b41b140e5837e11bc231873a81b319fc3da86e71a221e7a02bc35500ad030e23584730e79001e01f8006816f2b6407282fe816704b4037c07d016601bc1fc8c9704c22d6465a85df0bba0f9c2c7859707f203f405b811f104e22cc08688ba816f20ac465810d11a101be05b816702c2039c00880c3189a0ebc0b8813100a203fc12984b5018230ac3f680d901f601ba061c0b316b2177c2db84a5018502de059801107f208641d5847b17b902ce2648011016602dc073837f0762313412540b3843213c4059801084371d5423f87528433007c0084209885e0adc21341cd873606d623f87b080e312a44394011825a01f45ac85df0b6e12940388b590bce16c400886e3016e1c443d881b5076e004c06e86ac836b1ad468888e8816f13c455d4071816e01c45a740b78e7601c6073807107f21a645ac85df095e08443f8810f016e11fc3c783750f6502de5ac85df07f21a64257823f00e20fe434c80e706ea2d642ef8211021e1e32038c6e308fe1b92025c071073e1b72008c3f9002206d4096820909b612dc26e83f901ce0a5400880b7096a2d6455f85df0bce127c1f385b70b6218ec45e8827080222cc0e683b90432086c1e883d3009625aa104c3f9016e08c410486b284630fe464b4209996e0212008c07d016e12d45ac8c350bce127c25083e70b621b8c008829b0c0603441dc81450d5900465ac85dd0b2e12d441d86bd11e6004407084e906e506761dc8706816f06740da812d01ce0dd40ce8c97096a2afc24f83e711561bfc05b86a2833b04b403e82090976039c2388c3509960f9c2ef85b70802095c1188375033908c61ba82308413039c23884b516b230d42ef83e70b6e10041ba8257105506d621f878282b708240ad865a8137026c1d083a30dd502de1d180b6825308a40da4033825200ca025c0bd009501be49088fd00de245214dc9210e4a1b2468888fc81871ec43c080c30f190a6600988ca823f0e8412b82f5023d0a5e12b840084b731046224247848e096a050c4b90141) (ReplayFast.packedGroup 6 0x722001c1fd004a131c001840b03fa0094263813f03de076c00b838106d60e0c27383dd004500960fe8025005706e41c04025804a07f40014029808a2e6a001c003027e076c08b4025808600945d98025002e00a402181fd02da116c0764029804a00540ed8161018e0194014821303fa0e0c0cc8ae700cd00a60fe838308f2005c3f4817b015206641ee841b00470f6c07e84e90161005602180e7004600540b6847900d9009600b84050812109200dc05d0329005e00d8241192a005c0148025014a33fc06b810309561014064402980520904074828e805307f40174017848207f463081db192a005c102820b02d205840f6814d01ae047c1234017848232540c78025002e09040b4812b00aa00a413a83ad016d0096630814c8037011c01580250036093426281e70701011e0fe802f008e07ac0fe8c95051e0e041c18071084d011e14580a703fa32541c08383008e01c4071404783fa0e041458303013a320c1478ba9192a039c0f281f9083e10840bc8091026201940b58079009a065c01f8005025e011c07b819d037a033c5034067809a03d4598406582ce04c202ac19f1919014608c84f101ce04041a2833f0272050411b404998c2099c0b5816500a213942e584d8808f02d405789c6807b094c02a4005807a00140238229025a01940028047045204b403381110bbe1684024403d800a011c114812d00d2193c08885df0a9a00f40b4863280d311fc0028047045204b4033806b0222177c2d08647071e190a023c005008e2c0c25a8004808f185402385df0b4217840738647000a019c0358bdb19de18fc1ba864c80cb04442e48be6800b041430a800500ca050c3044065800a083c318806700ca03bc5f281130c3e0e8c03440ef8a6615a40778613045e0012077c1fd0c6101a61bb8618809301ac322838f0c810016002860b08fe1832023c47f0c4900163188105022a001400f403d80ca01a4328803d0c6d001609b8047000a032a023c049026e019403580691396011c10189d509d20f044ef404980920b641278ce9025203bc0834137825201fc08381fd01df0e7407781370c7103be035806501de11fc2c1859f194104de03386470c6a16e432141298c9611fc32641078c7a11fc31d410583fe18c2025c7bf08fe021a00ec06f020a007400881110bbe1b4c025800a80df07ec0374105820e004402e821108e61acc1cf8b590bbe16dc25287b081bb0a340df40bb92361b0c06e8720805b3184082802c816b02d405d8976823f1064026811781ee2cc2084c19102e504160ab8cd315e1016e025807d095a2d642ef810500b60424108838d08d206aa084c5af0ff904160b883b9076e1fd40f088e8818306ec06040c38186195434081470d09030e11382390dd1028623f892c80ab313402a400f801e1d9c04380c30ea9003e00781ff0f91021e00781fd0f91003e00787b30f3a0ee40508111010e177c10985a1040e16443d440a18f3a1d54094800f0f6608743b3400f801e0282022c245008900f6106803c81db0fd40c440d388da054a01ec46f17d5003e33e800f03fa00f2007c00f01431d5405087670187047c33e400f8186003c3c781fd0f9208d402e80a10ece1cf410680e50719030e0b487bb03fa04dc3e4400f83fa003c31787c900ba05a43dd8055096a094c61587c4801f0eac05087670c5e1cf40ee81fd0f9219f43ce805d1562177c2ee85b70b2e003c041816b02ca075411e804f005a0424204811701a60414076400f8f921e743dd80c3096e0ff400787c107c61ea41ba813508b609e2050c0a10f9204a633e879d156217742cb81fb0eaa04343d440a186f6039a01ec7c90dca02843c780db17da177c2db803d0f76004402e812881431f2409e87c917da05a439e816502d612b4372862f0bc202840848782827b1eec008813780ba04442ef85b7025312943e2403d8dca0e8c0b4807d042e039401e411f823e1e72091c17d0946156208fc7a906ae0efc2ac411583fa0dec029411180ba2d62084c26b075a0142082c19303022d642f081d1041a12b467b87830a9e1ea207ac0f703da0a12076ca3312ee03d4503402f88b605940b58c61005e11643f1813107010336207813c818f31840aa40a1842203b2019c03306f219fa019c03301421abc08486c500fa041433286b70972132c2f385b10bbe168406681371542031c35282e10441042601986af097203c426585df0b6e1294364410580661abc05083af022e073c35b40f180ba02ca050c03306ea1afa019c3750cee0284019847f09021a8c5b886c6806700cc23f86ac806712d403e84cb090611fc0eb85df0b4202cc0f280330d690286197839d00fa319c23f83b90d5900ce09b8b65076a0d5c194833300660282076c3a508ea17d2058c265023e2a34150897c815f02bc0588a54819b12e403e813719a20c9c1668af8818309f420b86050af102a660b815c812b29dc20b8a9a8127120423f87be810f01744a24063838207340ef81c080c3021c12a404586d209da01dc25b031500d603a8bb6805f039c100400195d600d400086f71522017401c86f713ae00bc0e5803b141603cc0888a350dce001408a823710821da4632814b0f6900d600081fb007600bc5898327000200d401c827f00c200bc0498045091e1d9a022c039064e2c4c022802f0296018c24787b28127)) (q (ReplayFast.packedGroup 6 0xb401286de805f00341098215040e1d340a5802e802300340188011042a086a018c00d00522d7a008c003001e008411d82c509160042000c1d901e603e40004007801a000c0058006804b14140798c088043003c001800b001a0084003c019004a1e243a380070f0d00860da8231180e11fc10d8215004100be07d805702bd00b63ca8027029e1b6a009c013050100ae009813a8053004c03a402780261d7a012c0130eb9008e00986d28043004c3b2401f80261d8a002c4d70009007626a80048037004c01a4011803a004c00d800d0276000c0088b30803b004c598800d0276037200dc013001a0232008c00506f6135c15c8b5f15da2b940088a4714ce03cc50d4019800a0de4001401780261d0200ac115000900060008956802707fc0024011885200a400980110f3203845248a3100b228b2009c6bb07721e62008c799077220e2006c1fd0009002e1bd8004801303dc06e82590926003a003c3b9042a048a002c0ff002605a40098005079a001c00482dd003e003c017800b08fa1b8a004c00500120e6c00383cd003e1b3c36b8475188e083401b86da8013057c003800500121b5c03e8b590bc233bc16786e28013004c00280150ef2003c19781a2800f039400284b518be001c0098211005e2dc4066801a800f001c10782110c1e1cbc5f685e70b62179427f800500fa2cc4004800e800f00141cf8c46800b0014096800d002500160178005001e00443d681690e6e11bc00380170dbe05d41088c46802f004400287ad02d2007a003c73708de001c0318c470422007c36f4011805e0dd403e80108027003c002818c8023003c118800f000a06345ac85dd0b2e2cc4008810d02bd00465ac85df0b42163c598800d0e8e316c36883ab00a20062006c00f004a024a005c6e116e21b5a002c00b002200341ae835b000a059c016400b801602cc0888011000a177c2db805d08e200f4200400d81660044005847100ba04442ef85b7005e00340fd837507fa0fa41f583e3181a0a542ee859703ca06b40af84ab098e07cc03087990042293c0608134801701bc009843f025a04442ef85b7094a002c0098851002e1bfc107808908cd005e00588b30972004c0088005007a1fb2009c00b118a03c41158b58802302cc005805d07f2325c08885df0b6e00441fe801300160f9c3c040138222177c2db805d00390046008800b0ef1004600581110022057c1218013119900460af8397022211fc14c400b816604442ef85b700ba1294059802f000e001408885e1181e07ec0af800b0e060e54009870a80170e6425a800b099e1e32005c697002e1b22002c06f016601741fc8027000a1a641c64005800a007c031800b016604442ef85b700ba1294042400580820012005c007005d001602180110222177c002802308e600ac3ae81b70015008e008805d0222177c01383f90136008c05c86830dd6028c3f0402384ba0e32002c005002204442ef858f16621b3c1128730800b0f34008808705ba0044011802f052a04442f4856b0bca13fc02e875d00622a8c4f681bd061602f419a81250b0a185c0024023804e004423981110bbe043c008847f0902012c26381110bd215ac37c8023042600c2015c02706c2004408885df036e158a013c04103d100762388296803705a439c40198b4e0ecc056815e802f12bc0554015810600ba004c60301a60c5c0d88016800f0de4003837504c600241d68121199a01fc00f400786ea057c003802708ee005405984b500fa046c0d7801d099500560138477002a12bc38a847908c200642df801a804f0eb4013826309820db40bb826902ae0a42013c049000e12d4059815f00fa132c062811b035e007603e80bb002611fc47d401b8b5a036200cc23308fe088a00ac0a1125d001e0fe802b03f600641a080270036098c1d6800706da0ac416184a9003a005426c402b83f600641a083ad03fa13cc5dc82f30239009e00c82c300ed006600c801b88f20eb413184c102ed006609083ad0032006c06f82db012e00fc0418080803300e41bc8263075a00ac0398ae90596114c2638027003200fc678808b0521009e0138ba102a20822015c263075a0bdc01584e1006600ec1d6805f056e13ba01dc03304c600ac1d682f709c203a402f403384c60eb4090803906f2114c21a82cb00660a4c053803b01ed00e6022826300720be409082da808b025c5af403b81d60d741b6401d80ba13245f883c1003a016c5354017873a180c068803b024e005a001c00300a5010e1ba802e807702fc0a483d6805f039c001812c805300a404a402b84c60be2014c413082229d2012c02507da131c001844d03d6109a012c169098e008e57d818a803711dc1f24005800a15b200bc00503a5000e0018186802b131c2124003809e00540fe8003002e039c00d802307ba023c5d3816902d605943f183ed03ba087c0ce810b01aa03ac1c080990351008e00d81fd002e00a422d80170006005400d81fd00460092014c4071921006e07381fd002a006c0018381074e0db41ae835b0046013c00b8c61007604cc0bb821308ae01ec07a809e8047129c0114025884a12a4011c873070100560fe83828007008c00181fd08b5000e00a8017000607c421440158046000c0fa8c27002a00940b08065048d009602180288047000c0fe81f50055007608480c3003a) (ReplayFast.packedGroup 2 0x145988021000e036c000800f001a00a400d80310a12008c00980030012007400580cb0695003e103800102be0054006801701f6007c1af8026800300340158019001e008400380db0962003400880f7003a0054031802f000200a400d801304b20024248834b0196)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18323 : (runProg 6 (evenMask 217) (s18323,get4 s18323 0) p18323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h55 h63 h64 h74 h76 h80 h84 h90 h93 h94 h107 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s18323 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5288 u109 109) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),(R Z7119 u74 74),(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,(R Z2586 u18 18),Z3882⟩,⟨⟨Z294,(R Z5640 u120 120),Z294,Z294⟩,⟨Z1790,Z7705,Z1790,Z1790⟩,(R u63 (R u55 Z2830 55) 63),(R Z4771 u76 76)⟩,⟨⟨(R u93 Z628 93),(R (R Z5814 u107 107) u120 120),(R u93 Z628 93),(R u93 Z628 93)⟩,Z1976,Z3337,(R Z5009 u120 120)⟩,⟨⟨(R Z967 u84 84),Z6856,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u108 (R (R Z2292 u76 76) u107 107) 108),Z3668,(R (R (R Z5144 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5454,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1581 93),(R Z7191 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2655,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u71 Z328 71),Z5700,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1828,(R u57 Z2946 57),(R Z4853 u76 76)⟩,⟨⟨(R u7 Z707 7),(R (R Z5847 u117 117) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2018 71),Z3415,(R Z5043 u117 117)⟩,⟨⟨(R u82 Z1115 82),(R Z6890 u74 74),(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u62 Z2365 62),Z3735,(R (R (R Z5165 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5495 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z1689 65),Z7270,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2678,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R u71 Z361 71),(R Z5739 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u108 Z1859 108),(R u57 Z3034 57),(R Z4887 u76 76)⟩,⟨⟨Z768,Z6723,Z768,Z768⟩,Z2067,Z3503,(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R u71 Z1161 71),(R Z6939 u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2448 u107 107) u109 109) u127 127),Z3799,(R (R (R Z5184 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5618 u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1746,(R Z7469 u80 80),Z1746,Z1746⟩,Z2772,(R Z4745 u76 76)⟩,⟨⟨Z503,(R Z5786 u120 120),Z503,Z503⟩,Z1927,(R u126 Z3201 126),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z6762,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,Z2136,Z3613,(R (R (R Z5119 u20 20) u84 84) u109 109)⟩,⟨⟨(R (R Z1233 u84 84) u120 120),Z7028,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R Z2504 u80 80),Z3860,(R Z5259 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5295 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z7138 u74 74),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u82 Z2602 82),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z306 7),(R Z5648 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1803,Z7771,Z1803,Z1803⟩,(R u55 Z2848 55),(R (R Z4781 u76 76) u120 120)⟩,⟨⟨Z653,(R (R Z5820 u109 109) u120 120),Z653,Z653⟩,(R u7 Z1986 7),Z3353,(R Z5022 u107 107)⟩,⟨⟨Z1046,Z6864,Z1046,Z1046⟩,(R Z2318 u61 61),Z3691,(R (R Z5150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5466,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1606,(R Z7200 u80 80),Z1606,Z1606⟩,(R Z2662 u119 119),(R (R (R Z4177 u20 20) u84 84) u120 120)⟩,⟨⟨(R u71 Z332 71),Z5711,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1837,(R u121 Z2961 121),(R (R Z4864 u76 76) u117 117)⟩,⟨⟨(R u7 Z716 7),Z5855,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2038,Z3428,(R Z5054 u120 120)⟩,⟨⟨Z1129,(R Z6895 u74 74),Z1129,Z1129⟩,(R u126 Z2388 126),Z3756,(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5594 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z1698 65),Z7285,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2691 u20 20),(R Z4658 u117 117)⟩,⟨⟨(R u71 Z367 71),(R Z5750 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u108 Z1864 108),Z3071,(R (R (R Z4898 u76 76) u117 117) u120 120)⟩,⟨⟨Z776,(R (R Z6733 u74 74) u80 80),Z776,Z776⟩,(R Z2079 u120 120),Z3521,(R (R (R Z5093 u20 20) u84 84) u107 107)⟩,⟨⟨(R u71 Z1172 71),Z6962,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2452 u107 107) u127 127),Z3805,(R (R (R Z5190 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5623 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1753,(R Z7481 u80 80),Z1753,Z1753⟩,(R u62 Z2781 62),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨Z519,(R (R (R Z5792 u107 107) u109 109) u117 117),Z519,Z519⟩,Z1948,(R u63 (R u55 Z3231 55) 63),Z4924⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z6785 u80 80),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,(R u108 Z2164 108),Z3618,(R (R Z5125 u20 20) u84 84)⟩,⟨⟨(R Z1364 u28 28),(R Z7046 u74 74),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u57 Z2515 57),Z3864,(R Z5264 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5304 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u62 Z1520 62),(R Z7146 u74 74),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u55 Z2619 55),(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R u71 Z319 71),(R (R Z5677 u107 107) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1816 u107 107),Z7789,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2891,(R Z4831 u76 76)⟩,⟨⟨Z663,(R (R Z5828 u109 109) u117 117),Z663,Z663⟩,(R u55 (R u7 Z1993 7) 55),Z3372,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R Z1072 u117 117),Z6875,(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2348,Z3710,(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5479 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1632 u28 28) u64 64),Z7243,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2666,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u7 Z337 7),(R Z5719 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u108 Z1849 108),(R u62 (R u57 Z2971 57) 62),(R (R Z4876 u76 76) u109 109)⟩,⟨⟨(R u7 Z723 7),(R (R Z5863 u117 117) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2047,Z3446,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u55 (R u7 Z1139 7) 55),Z6908,(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,(R u126 Z2394 126),Z3762,(R (R (R Z5174 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5604 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z1704 65),(R Z7437 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2706,(R (R Z4711 u117 117) u120 120)⟩,⟨⟨(R u1 Z398 1),(R (R Z5764 u109 109) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1894,(R u108 (R u92 Z3107 92) 108),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z811,(R Z6743 u74 74),Z811,Z811⟩,Z2083,Z3545,(R (R Z5097 u20 20) u84 84)⟩,⟨⟨Z1197,Z6987,Z1197,Z1197⟩,(R (R Z2475 u44 44) u64 64),Z3824,(R Z5219 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5629 u109 109) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1758,Z7600,Z1758,Z1758⟩,(R u62 Z2789 62),(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z545 u107 107),(R Z5797 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1962,(R u126 Z3306 126),(R Z4963 u120 120)⟩,⟨⟨(R Z938 u20 20),Z6831,(R Z938 u20 20),(R Z938 u20 20)⟩,(R Z2210 u44 44),Z3642,(R (R Z5133 u20 20) u84 84)⟩,⟨⟨(R u92 Z1375 92),(R Z7060 u74 74),(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R u121 Z2542 121),Z3874,(R Z5273 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5433,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u63 Z1571 63),(R Z7158 u74 74),(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2642,(R (R Z4151 u20 20) u84 84)⟩,⟨⟨(R u71 Z324 71),(R Z5695 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1821,Z7824,Z1821,Z1821⟩,(R u57 Z2936 57),(R (R Z4835 u76 76) u120 120)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5835 u109 109) u120 120),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,(R u71 Z2007 71),Z3385,Z5037⟩,⟨⟨(R u82 Z1103 82),(R Z6885 u74 74),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R u62 Z2358 62),Z3718,(R (R (R Z5160 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5489,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1659,Z7263,Z1659,Z1659⟩,Z2671,(R Z4459 u120 120)⟩,⟨⟨(R u7 Z341 7),(R Z5726 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u108 Z1853 108),(R u57 Z3021 57),(R Z4883 u76 76)⟩,⟨⟨(R u71 Z746 71),Z6661,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2054,Z3472,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u7 Z1146 7),Z6924,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u63 Z2407 63),Z3778,(R (R (R Z5179 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5612,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1735,(R Z7459 u80 80),Z1735,Z1735⟩,(R (R Z2717 u84 84) u120 120),(R Z4740 u76 76)⟩,⟨⟨(R (R Z436 u74 74) u89 89),(R Z5776 u120 120),(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R (R Z1922 u109 109) u117 117),(R u62 Z3190 62),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z6756,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,(R u57 Z2099 57),Z3575,(R (R Z5115 u20 20) u84 84)⟩,⟨⟨Z1210,Z7007,Z1210,Z1210⟩,(R u108 Z2485 108),Z3832,(R Z5244 u120 120)⟩⟩,⟨⟨⟨Z269,(R Z5634 u117 117),Z269,Z269⟩,⟨Z1765,Z7697,Z1765,Z1765⟩,(R u126 Z2818 126),(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨Z557,(R (R Z5803 u107 107) u117 117),Z557,Z557⟩,Z1972,Z3326,(R Z4987 u117 117)⟩,⟨⟨Z958,Z6848,Z958,Z958⟩,(R u108 Z2282 108),Z3649,(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R Z1393 u89 89),(R (R Z7075 u74 74) u80 80),(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2560,Z3878,(R (R Z5281 u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5289 u109 109) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1487 93),(R Z7121 u74 74),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u82 Z2593 82),Z3883⟩,⟨⟨Z295,(R Z5643 u117 117),Z295,Z295⟩,⟨Z1791,Z7707,Z1791,Z1791⟩,(R u63 (R u55 Z2834 55) 63),(R Z4773 u76 76)⟩,⟨⟨(R u93 Z631 93),(R Z5817 u109 109),(R u93 Z631 93),(R u93 Z631 93)⟩,Z1977,Z3339,(R Z5017 u117 117)⟩,⟨⟨Z969,Z6857,Z969,Z969⟩,(R u108 (R (R Z2293 u76 76) u107 107) 108),Z3671,(R (R (R Z5145 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5457,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1582 93),(R Z7193 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2659,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩,⟨⟨(R u71 Z329 71),(R Z5705 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1830,(R u57 Z2947 57),(R (R Z4855 u76 76) u117 117)⟩,⟨⟨(R u7 Z710 7),(R Z5848 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2021 71),Z3422,(R Z5047 u117 117)⟩,⟨⟨Z1118,(R Z6892 u74 74),Z1118,Z1118⟩,(R u62 Z2367 62),Z3737,(R (R (R Z5166 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5496 u120 120),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u65 Z1692 65),Z7273,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2680,(R (R Z4611 u107 107) u120 120)⟩,⟨⟨(R u71 Z363 71),(R Z5740 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u108 Z1861 108),(R u121 Z3046 121),(R (R Z4890 u76 76) u117 117)⟩,⟨⟨Z770,Z6725,Z770,Z770⟩,Z2071,Z3505,(R (R Z5090 u20 20) u84 84)⟩,⟨⟨(R u71 Z1163 71),(R Z6941 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2449 u107 107) u109 109),Z3800,(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5619 u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1749,(R Z7476 u80 80),Z1749,Z1749⟩,(R u62 Z2774 62),(R Z4746 u76 76)⟩,⟨⟨Z514,(R (R Z5789 u107 107) u109 109),Z514,Z514⟩,Z1928,(R u126 Z3202 126),(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨(R u82 Z897 82),(R Z6764 u80 80),(R u82 Z897 82),(R u82 Z897 82)⟩,(R Z2157 u44 44),Z3615,(R (R Z5120 u20 20) u84 84)⟩,⟨⟨(R (R Z1234 u84 84) u120 120),(R Z7042 u74 74),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2507,Z3861,(R Z5260 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5299 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z7140 u74 74),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,(R u82 Z2605 82),(R Z4107 u117 117)⟩,⟨⟨(R u7 Z315 7),(R Z5650 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1813 u107 107),Z7774,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u55 Z2884 55),(R (R Z4809 u76 76) u117 117)⟩,⟨⟨Z654,(R Z5821 u109 109),Z654,Z654⟩,(R u55 (R u7 Z1987 7) 55),Z3355,(R (R Z5025 u107 107) u117 117)⟩,⟨⟨(R Z1047 u29 29),Z6866,(R Z1047 u29 29),(R Z1047 u29 29)⟩,(R Z2319 u61 61),Z3696,(R (R Z5152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5469 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1614,Z7218,Z1614,Z1614⟩,Z2663,(R (R (R Z4178 u20 20) u84 84) u120 120)⟩,⟨⟨(R u71 Z333 71),(R Z5713 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1845,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R Z4868 u76 76) u107 107) u109 109)⟩,⟨⟨(R u7 Z719 7),(R (R Z5857 u117 117) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2041,Z3430,(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),(R Z6896 u74 74),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2390 126),Z3758,(R (R (R Z5170 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5595 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z1700 65),(R Z7299 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2694,(R Z4659 u117 117)⟩,⟨⟨(R u71 Z370 71),(R (R Z5757 u107 107) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1867,(R (R Z3092 u44 44) u64 64),(R (R Z4899 u76 76) u117 117)⟩,⟨⟨Z777,(R Z6737 u74 74),Z777,Z777⟩,(R Z2080 u120 120),Z3524,(R (R (R Z5094 u20 20) u84 84) u109 109)⟩,⟨⟨Z1182,Z6976,Z1182,Z1182⟩,(R (R (R Z2453 u107 107) u109 109) u127 127),Z3806,Z5211⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5625 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1755,(R Z7486 u80 80),Z1755,Z1755⟩,(R u62 Z2783 62),(R (R (R Z4753 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5793 u107 107) u109 109) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1951,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4926⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z6786 u80 80),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,(R u108 Z2173 108),Z3619,(R (R (R Z5130 u20 20) u84 84) u109 109)⟩,⟨⟨(R u92 Z1372 92),(R Z7048 u74 74),(R u92 Z1372 92),(R u92 Z1372 92)⟩,(R u57 Z2516 57),Z3866,(R Z5265 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5307 u117 117) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1553,(R Z7147 u74 74),Z1553,Z1553⟩,(R u55 Z2620 55),(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R u71 Z320 71),(R (R Z5683 u109 109) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1817 u107 107),Z7798,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2897,(R Z4832 u76 76)⟩,⟨⟨Z676,(R (R Z5829 u109 109) u120 120),Z676,Z676⟩,(R u7 Z1995 7),Z3373,(R (R Z5033 u109 109) u120 120)⟩,⟨⟨Z1076,Z6876,Z1076,Z1076⟩,(R u62 Z2351 62),Z3712,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5481 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1637 92),Z7246,(R u92 Z1637 92),(R u92 Z1637 92)⟩,Z2667,(R Z4239 u117 117)⟩,⟨⟨(R u7 Z338 7),(R (R Z5721 u107 107) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1850,Z3018,(R (R Z4877 u76 76) u109 109)⟩,⟨⟨(R u7 Z725 7),(R Z5866 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2050,Z3456,(R (R (R Z5064 u20 20) u84 84) u107 107)⟩,⟨⟨(R u7 Z1141 7),Z6909,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2401,Z3763,(R (R (R Z5175 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5608 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1712,(R Z7439 u80 80),Z1712,Z1712⟩,(R (R Z2714 u84 84) u120 120),(R (R (R Z4733 u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z424 65),(R (R Z5765 u109 109) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1919 u109 109),(R u108 Z3114 108),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z6746 u74 74),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u57 Z2086 57),Z3547,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩,⟨⟨(R Z1203 u20 20),Z7002,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2477 u44 44) u64 64),Z3825,(R Z5238 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5630 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1760,Z7603,Z1760,Z1760⟩,(R u62 Z2790 62),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩,⟨⟨Z547,(R (R Z5798 u107 107) u117 117),Z547,Z547⟩,Z1966,(R (R Z3315 u120 120) u127 127),(R Z4982 u107 107)⟩,⟨⟨(R Z940 u20 20),Z6832,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2212 u44 44),Z3644,(R (R (R Z5134 u20 20) u84 84) u117 117)⟩,⟨⟨(R u92 Z1376 92),(R Z7061 u74 74),(R u92 Z1376 92),(R u92 Z1376 92)⟩,(R u121 Z2547 121),Z3875,(R Z5274 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5436,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u63 Z1572 63),(R Z7164 u74 74),(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2643,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨(R u71 Z325 71),Z5696,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1822,Z7825,Z1822,Z1822⟩,(R u57 Z2939 57),(R Z4836 u76 76)⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5839 u117 117),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,(R u71 Z2010 71),Z3386,(R Z5038 u117 117)⟩,⟨⟨Z1106,(R (R Z6886 u74 74) u80 80),Z1106,Z1106⟩,(R u62 Z2360 62),Z3719,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5490 u117 117),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u1 Z1663 1),Z7265,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2672,(R Z4539 u117 117)⟩,⟨⟨(R u7 Z342 7),(R (R Z5728 u109 109) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1854,(R u57 Z3022 57),(R Z4884 u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z6713 u74 74),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2055,Z3498,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩,⟨⟨(R u55 (R u7 Z1148 7) 55),Z6925,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,Z2408,Z3780,(R (R (R Z5180 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5613 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1740,(R Z7463 u80 80),Z1740,Z1740⟩,(R (R Z2718 u84 84) u120 120),(R Z4741 u76 76)⟩,⟨⟨Z453,(R Z5779 u117 117),Z453,Z453⟩,(R (R Z1923 u109 109) u117 117),(R u62 Z3192 62),(R (R (R Z4912 u20 20) u84 84) u107 107)⟩,⟨⟨(R u65 Z849 65),Z6757,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2117 121),Z3579,(R (R Z5116 u20 20) u84 84)⟩,⟨⟨(R Z1229 u84 84),Z7016,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u108 Z2486 108),Z3854,(R Z5250 u109 109)⟩⟩,⟨⟨⟨Z270,(R Z5635 u120 120),Z270,Z270⟩,⟨Z1773,Z7698,Z1773,Z1773⟩,(R (R Z2821 u117 117) u120 120),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117)⟩,⟨⟨Z599,(R (R Z5804 u107 107) u120 120),Z599,Z599⟩,Z1973,Z3328,Z4989⟩,⟨⟨Z961,Z6849,Z961,Z961⟩,(R u108 Z2285 108),Z3651,(R (R (R Z5139 u20 20) u84 84) u107 107)⟩,⟨⟨(R u92 (R u90 Z1421 90) 92),(R (R Z7077 u74 74) u80 80),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,Z2581,Z3879,(R (R Z5282 u107 107) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5290 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z7123 u74 74),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,(R u82 Z2596 82),Z3885⟩,⟨⟨Z296,(R Z5644 u120 120),Z296,Z296⟩,⟨Z1794,Z7713,Z1794,Z1794⟩,(R u63 (R u55 Z2836 55) 63),(R Z4777 u76 76)⟩,⟨⟨(R Z647 u109 109),(R Z5818 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,(R u7 Z1981 7),Z3341,(R Z5018 u120 120)⟩,⟨⟨Z1023,Z6858,Z1023,Z1023⟩,Z2310,Z3689,(R (R Z5146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5458,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1591 93),(R Z7197 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2660 u119 119),(R (R (R Z4175 u20 20) u84 84) u117 117)⟩,⟨⟨(R u71 Z330 71),(R Z5709 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1831,(R u121 Z2955 121),(R (R Z4856 u76 76) u120 120)⟩,⟨⟨(R u7 Z713 7),(R Z5850 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z2024 u119 119),Z3425,(R (R Z5051 u117 117) u120 120)⟩,⟨⟨(R u82 Z1121 82),(R Z6893 u74 74),(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R u62 Z2368 62),Z3738,(R (R (R Z5167 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5504 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z1694 65),Z7278,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2683,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u71 Z364 71),(R (R Z5747 u117 117) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u108 Z1862 108),(R u121 Z3048 121),(R (R Z4891 u76 76) u120 120)⟩,⟨⟨Z771,Z6726,Z771,Z771⟩,Z2074,Z3506,(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R u71 Z1167 71),(R Z6943 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2450 u107 107) u109 109) u127 127),Z3801,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5621 u107 107) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1750,(R Z7477 u80 80),Z1750,Z1750⟩,(R u62 Z2777 62),(R (R Z4748 u76 76) u120 120)⟩,⟨⟨Z515,(R (R Z5790 u107 107) u109 109),Z515,Z515⟩,Z1931,(R u126 Z3207 126),(R (R (R Z4918 u20 20) u84 84) u120 120)⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z6782 u80 80),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,(R Z2159 u44 44),Z3616,(R (R (R Z5123 u20 20) u84 84) u117 117)⟩,⟨⟨Z1341,(R Z7044 u74 74),Z1341,Z1341⟩,(R u57 Z2509 57),Z3862,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5300 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u62 Z1515 62),(R Z7142 u74 74),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2607 u122 122),(R Z4111 u120 120)⟩,⟨⟨(R u7 Z317 7),Z5666,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1814,Z7777,Z1814,Z1814⟩,(R u55 Z2885 55),(R Z4828 u76 76)⟩,⟨⟨Z655,(R (R Z5824 u109 109) u117 117),Z655,Z655⟩,(R u7 Z1990 7),Z3357,(R Z5029 u109 109)⟩,⟨⟨(R Z1049 u29 29),Z6867,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R Z2320 u61 61),Z3707,(R (R (R Z5153 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5477 u107 107) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1628 u28 28) u64 64),Z7222,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R Z2664 u119 119),(R (R (R Z4179 u20 20) u84 84) u120 120)⟩,⟨⟨Z334,(R Z5714 u120 120),Z334,Z334⟩,(R u108 Z1846 108),(R u62 (R u57 Z2966 57) 62),(R (R (R Z4872 u76 76) u107 107) u117 117)⟩,⟨⟨(R u7 Z720 7),(R Z5858 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2042,Z3441,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z6898 u74 74),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2391 126),Z3759,(R (R Z5172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5600 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z1701 65),(R Z7300 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2695,(R Z4663 u120 120)⟩,⟨⟨Z387,(R (R Z5758 u107 107) u120 120),Z387,Z387⟩,Z1871,(R (R Z3093 u28 28) u64 64),(R (R Z4901 u76 76) u120 120)⟩,⟨⟨Z779,(R Z6740 u74 74),Z779,Z779⟩,(R Z2081 u120 120),Z3528,(R (R Z5095 u20 20) u84 84)⟩,⟨⟨Z1184,Z6983,Z1184,Z1184⟩,Z2454,Z3821,Z5215⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5626 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1756,Z7579,Z1756,Z1756⟩,(R u62 Z2786 62),(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5794 u107 107) u109 109),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,Z1953,(R u126 Z3302 126),Z4927⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z6788 u80 80),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,(R (R Z2187 u74 74) u122 122),Z3620,(R (R Z5131 u20 20) u84 84)⟩,⟨⟨(R u92 Z1373 92),(R Z7050 u74 74),(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R u121 Z2535 121),Z3868,Z5270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5308 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u63 Z1560 63),(R Z7153 u74 74),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2623,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R u71 Z321 71),(R (R Z5684 u109 109) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1818,Z7801,Z1818,Z1818⟩,(R Z2904 u64 64),(R Z4833 u76 76)⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z5832 u109 109) u117 117) u120 120),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,(R u55 (R u7 Z1996 7) 55),Z3382,(R Z5034 u109 109)⟩,⟨⟨Z1100,Z6881,Z1100,Z1100⟩,(R u62 Z2354 62),Z3713,(R (R (R Z5158 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5482 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 Z1650 92),Z7260,(R u92 Z1650 92),(R u92 Z1650 92)⟩,Z2668,(R Z4359 u120 120)⟩,⟨⟨(R u7 Z339 7),(R Z5723 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1851,(R u63 (R u57 Z3019 57) 63),(R (R (R Z4879 u76 76) u109 109) u117 117)⟩,⟨⟨(R u71 Z742 71),(R (R Z5869 u117 117) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2052,Z3469,(R (R (R Z5065 u20 20) u84 84) u109 109)⟩,⟨⟨(R u7 Z1143 7),Z6911,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2402,Z3775,(R (R Z5176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5609 u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1726,(R Z7442 u80 80),Z1726,Z1726⟩,(R (R Z2715 u84 84) u120 120),(R Z4734 u76 76)⟩,⟨⟨(R u65 Z428 65),(R Z5770 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1920 u117 117),(R u108 (R u92 Z3116 92) 108),(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z6753,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R u57 Z2089 57),Z3550,(R (R (R Z5099 u20 20) u84 84) u120 120)⟩,⟨⟨(R Z1205 u20 20),Z7003,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2479 u44 44) u64 64),Z3829,(R Z5239 u109 109)⟩⟩,⟨⟨⟨Z247,Z5632,Z247,Z247⟩,⟨Z1761,Z7613,Z1761,Z1761⟩,(R u62 Z2792 62),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109)⟩,⟨⟨Z548,(R (R Z5799 u107 107) u120 120),Z548,Z548⟩,Z1969,Z3318,Z4985⟩,⟨⟨(R Z942 u20 20),Z6834,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u108 Z2279 108),Z3645,(R (R (R Z5135 u20 20) u84 84) u120 120)⟩,⟨⟨(R u92 Z1377 92),(R (R Z7071 u74 74) u80 80),(R u92 Z1377 92),(R u92 Z1377 92)⟩,(R u121 Z2548 121),Z3876,(R (R Z5277 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5439 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1574 u29 29),(R Z7165 u74 74),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2647,(R (R (R Z4157 u20 20) u84 84) u109 109)⟩,⟨⟨(R u71 Z326 71),(R Z5698 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1824,Z7830,Z1824,Z1824⟩,(R u57 Z2940 57),(R Z4849 u76 76)⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R Z5840 u120 120),(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,(R u71 Z2012 71),Z3388,(R Z5039 u120 120)⟩,⟨⟨(R u82 Z1108 82),(R Z6888 u74 74),(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u62 Z2362 62),Z3722,(R (R (R (R Z5162 u20 20) u84 84) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5491 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z1666 1),Z7266,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2674,(R Z4543 u120 120)⟩,⟨⟨(R u7 Z343 7),(R Z5734 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1856,(R u63 (R u57 Z3030 57) 63),(R (R Z4885 u76 76) u117 117)⟩,⟨⟨(R u71 Z749 71),Z6715,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2058,Z3500,(R (R (R Z5070 u20 20) u84 84) u120 120)⟩,⟨⟨(R u55 (R u7 Z1149 7) 55),Z6926,(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,(R u63 Z2411 63),Z3782,(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5614 u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1743,(R Z7466 u80 80),Z1743,Z1743⟩,(R u55 Z2735 55),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R Z461 u26 26),(R (R Z5783 u117 117) u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1924,(R u62 Z3193 62),(R (R (R Z4913 u20 20) u84 84) u109 109)⟩,⟨⟨(R u65 Z853 65),Z6759,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2119 121),Z3610,(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R (R Z1230 u84 84) u120 120),Z7020,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u108 Z2491 108),Z3858,(R Z5254 u117 117)⟩⟩,⟨⟨⟨Z291,Z5636,Z291,Z291⟩,⟨Z1787,Z7700,Z1787,Z1787⟩,(R u55 Z2826 55),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120)⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5811 u107 107) u117 117) u120 120),(R Z625 u29 29),(R Z625 u29 29)⟩,Z1974,Z3333,(R Z5004 u109 109)⟩,⟨⟨(R Z964 u84 84),Z6851,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u108 (R (R Z2290 u76 76) u107 107) 108),Z3663,(R (R Z5141 u20 20) u84 84)⟩,⟨⟨(R u92 (R u90 Z1424 90) 92),(R (R Z7080 u74 74) u80 80),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,(R Z2582 u18 18),Z3880,(R Z5285 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5294 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z7126 u74 74),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,(R u82 Z2599 82),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R u7 Z304 7),(R (R Z5647 u117 117) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1797,Z7730,Z1797,Z1797⟩,(R u63 (R u55 Z2839 55) 63),(R Z4778 u76 76)⟩,⟨⟨Z652,(R (R Z5819 u109 109) u117 117),Z652,Z652⟩,(R u7 Z1984 7),Z3351,(R (R Z5021 u107 107) u109 109)⟩,⟨⟨(R Z1044 u29 29),Z6861,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R Z2316 u61 61),Z3690,(R (R (R Z5148 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5460 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1604 u127 127),(R Z7199 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2661 u119 119),(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨(R u71 Z331 71),Z5710,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1834,(R u121 Z2956 121),(R (R Z4860 u76 76) u109 109)⟩,⟨⟨(R u7 Z714 7),(R Z5854 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2030,Z3427,(R Z5052 u117 117)⟩,⟨⟨(R Z1126 u94 94),(R Z6894 u74 74),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u126 Z2386 126),Z3739,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5506 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z1695 65),Z7284,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2689 u20 20),(R (R Z4639 u109 109) u120 120)⟩,⟨⟨(R u71 Z366 71),(R Z5748 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1863,(R u121 Z3059 121),(R (R Z4894 u76 76) u117 117)⟩,⟨⟨Z774,(R Z6732 u74 74),Z774,Z774⟩,(R Z2077 u120 120),Z3519,(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R u71 Z1169 71),(R Z6944 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2451 u109 109) u127 127),Z3803,(R (R (R Z5188 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5622 u107 107) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1752,(R Z7480 u80 80),Z1752,Z1752⟩,(R u62 Z2780 62),(R Z4749 u76 76)⟩,⟨⟨Z518,(R (R Z5791 u107 107) u109 109),Z518,Z518⟩,Z1937,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z6784 u80 80),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,(R Z2162 u44 44),Z3617,(R (R (R Z5124 u20 20) u84 84) u120 120)⟩,⟨⟨Z1358,(R Z7045 u74 74),Z1358,Z1358⟩,(R u57 Z2512 57),Z3863,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5303 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u62 Z1516 62),(R Z7143 u74 74),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2613,(R (R Z4121 u20 20) u84 84)⟩,⟨⟨(R u71 Z318 71),(R (R Z5676 u107 107) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1815 u107 107),Z7780,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u55 Z2888 55),(R (R Z4829 u76 76) u107 107)⟩,⟨⟨Z657,(R (R Z5825 u109 109) u120 120),Z657,Z657⟩,(R u7 Z1992 7),Z3359,(R Z5030 u109 109)⟩,⟨⟨(R u93 Z1054 93),Z6869,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R Z2321 u61 61),Z3708,(R (R (R Z5154 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z5478 u107 107) u120 120),Z35,Z35⟩,⟨(R (R Z1629 u28 28) u64 64),Z7239,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R Z2665 u119 119),(R (R (R Z4180 u20 20) u84 84) u120 120)⟩,⟨⟨(R u7 Z336 7),(R Z5718 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1847,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4873 u76 76) u107 107) u120 120)⟩,⟨⟨(R u7 Z722 7),(R Z5860 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2044,Z3443,(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z6899 u74 74),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 Z2393 126),Z3760,(R (R Z5173 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5601,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z1703 65),(R Z7420 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2700,(R Z4679 u117 117)⟩,⟨⟨(R u1 Z389 1),(R Z5761 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1879,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z783,(R Z6741 u74 74),Z783,Z783⟩,(R Z2082 u120 120),Z3530,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨Z1196,Z6985,Z1196,Z1196⟩,Z2463,Z3823,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5628 u109 109) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1757,Z7597,Z1757,Z1757⟩,(R u62 Z2787 62),(R (R (R Z4756 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5796 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,Z1961,(R u126 Z3303 126),Z4930⟩,⟨⟨Z935,(R Z6791 u80 80),Z935,Z935⟩,Z2207,Z3635,(R (R Z5132 u20 20) u84 84)⟩,⟨⟨(R u92 Z1374 92),(R Z7051 u74 74),(R u92 Z1374 92),(R u92 Z1374 92)⟩,(R u121 Z2541 121),Z3873,Z5271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5310 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u63 Z1563 63),(R Z7156 u74 74),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u55 Z2632 55),(R (R Z4149 u20 20) u84 84)⟩,⟨⟨(R u71 Z322 71),Z5693,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1819,Z7810,Z1819,Z1819⟩,(R u57 Z2933 57),(R (R Z4834 u76 76) u117 117)⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R (R Z5833 u109 109) u117 117),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,(R u55 (R u7 Z1997 7) 55),Z3384,Z5036⟩,⟨⟨(R Z1102 u18 18),(R Z6884 u74 74),(R Z1102 u18 18),(R Z1102 u18 18)⟩,(R u62 Z2356 62),Z3716,(R (R (R Z5159 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5484 u109 109) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1656 u80 80) u94 94),Z7262,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,Z2669,(R Z4455 u117 117)⟩,⟨⟨(R u7 Z340 7),(R Z5725 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u108 Z1852 108),(R u57 Z3020 57),(R (R (R Z4880 u76 76) u109 109) u120 120)⟩,⟨⟨(R u71 Z745 71),(R Z6029 u74 74),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2053,Z3471,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u55 (R u7 Z1145 7) 55),Z6912,(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,(R u63 Z2404 63),Z3776,(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,Z5610,Z163,Z163⟩,⟨Z1729,(R Z7456 u80 80),Z1729,Z1729⟩,(R Z2716 u84 84),(R Z4738 u76 76)⟩,⟨⟨(R u65 Z431 65),(R Z5771 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1921 u109 109) u117 117),(R u108 (R u92 Z3117 92) 108),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z6755,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R u57 Z2095 57),Z3551,(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R Z1207 u20 20),Z7004,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R Z2480 u44 44) u64 64),Z3830,Z5240⟩⟩,⟨⟨⟨Z268,Z5633,Z268,Z268⟩,⟨Z1762,Z7625,Z1762,Z1762⟩,(R u126 Z2815 126),(R (R (R Z4761 u20 20) u76 76) u84 84)⟩,⟨⟨Z551,(R Z5800 u107 107),Z551,Z551⟩,Z1971,Z3322,Z4986⟩,⟨⟨Z943,Z6837,Z943,Z943⟩,(R u108 Z2280 108),Z3647,(R (R Z5136 u20 20) u84 84)⟩,⟨⟨Z1384,(R (R Z7074 u74 74) u80 80),Z1384,Z1384⟩,(R Z2556 u117 117),Z3877,(R Z5278 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5440 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1580 93),(R Z7170 u74 74),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2649,(R (R Z4163 u20 20) u84 84)⟩,⟨⟨(R u71 Z327 71),(R Z5699 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1825,Z7846,Z1825,Z1825⟩,(R u57 Z2945 57),(R (R Z4850 u76 76) u107 107)⟩,⟨⟨Z705,(R Z5844 u120 120),Z705,Z705⟩,(R u71 Z2016 71),Z3390,Z5040⟩,⟨⟨(R u82 Z1109 82),(R Z6889 u74 74),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u62 Z2364 62),Z3733,(R (R (R Z5163 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5494,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u1 Z1672 1),Z7267,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2677,(R Z4579 u120 120)⟩,⟨⟨(R u7 Z344 7),(R Z5735 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u108 Z1858 108),(R u63 (R u57 Z3031 57) 63),(R (R Z4886 u76 76) u120 120)⟩,⟨⟨(R u71 Z751 71),(R Z6716 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2061,Z3501,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u71 Z1158 71),(R Z6938 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u63 Z2413 63),Z3795,(R (R (R Z5183 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5617 u107 107) u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1744,(R Z7468 u80 80),Z1744,Z1744⟩,(R Z2744 u61 61),(R (R Z4743 u76 76) u109 109)⟩,⟨⟨Z499,(R Z5784 u117 117),Z499,Z499⟩,Z1925,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),Z6761,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2131 u107 107) u109 109),Z3611,(R (R (R Z5118 u20 20) u84 84) u107 107)⟩,⟨⟨(R (R Z1231 u84 84) u120 120),Z7024,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u108 Z2497 108),Z3859,Z5258⟩⟩,⟨⟨⟨Z293,(R Z5639 u117 117),Z293,Z293⟩,⟨Z1788,Z7703,Z1788,Z1788⟩,(R u63 (R u55 Z2827 55) 63),(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨Z626,(R (R Z5812 u107 107) u117 117),Z626,Z626⟩,Z1975,Z3335,(R Z5008 u117 117)⟩,⟨⟨(R Z966 u84 84),Z6854,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u108 (R (R Z2291 u76 76) u107 107) 108),Z3665,(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R u92 (R u90 Z1433 90) 92),(R Z7098 u74 74),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,(R Z2585 u18 18),Z3881,(R Z5286 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18323 ok18323)
