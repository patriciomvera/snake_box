import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s22085 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7896107278036934131756) (lf 90117) (lf 90117)) (node (lf 12416491669) (lf 9150611997831264501844) (lf 12416491669) (lf 12416491669)) (node (lf 15101304989) (lf 1071953475719970864) (lf 15101304989) (lf 15101304989)) (lf 3350935)) (node (node (lf 2214731785) (lf 9150485880549023481910) (lf 2214731785) (lf 2214731785)) (node (lf 46734412161093) (lf 138001461182484) (lf 46734412161093) (lf 46734412161093)) (lf 843877) (lf 3506547)) (node (node (lf 1269787) (lf 1117024657037197370) (lf 1269787) (lf 1269787)) (node (lf 42336231399437) (lf 6272568601973985820684) (lf 42336231399437) (lf 42336231399437)) (lf 958547) (lf 1117002666804314123)) (node (node (lf 401447) (lf 8855401035659521736776) (lf 401447) (lf 401447)) (node (lf 52232641372183) (lf 104463671541782) (lf 52232641372183) (lf 52232641372183)) (lf 17248952513) (lf 9150449837458353291292))) (node (node (node (lf 1409359877) (lf 1008922876306948140) (lf 1409359877) (lf 1409359877)) (node (lf 135802505322647) (lf 9150611998930776129622) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025212113) (lf 130854232637510) (lf 123710025212113) (lf 123710025212113)) (lf 3162443)) (node (node (lf 14161207443) (lf 1035951071812173878) (lf 14161207443) (lf 14161207443)) (node (lf 954873085387358340) (lf 101166881873968) (lf 954873085387358340) (lf 954873085387358340)) (lf 991305) (lf 3359103)) (node (node (lf 85837127663781805736280084) (lf 1008922877649125440) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7449731143) (lf 7453232280287582666764) (lf 7449731143) (lf 7449731143)) (lf 1859763) (lf 1117010363385823243)) (node (node (lf 90673421238059478307651620) (lf 8855473093253559795784) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311441764553) (lf 882809990904578074) (lf 119311441764553) (lf 119311441764553)) (lf 3244301) (lf 8043735265026314502172))) (node (node (node (lf 13221798021) (lf 1117015864433901612) (lf 13221798021) (lf 13221798021)) (node (lf 32439015923739) (lf 1080983764853407834) (lf 32439015923739) (lf 32439015923739)) (lf 15369789635) (lf 3490135)) (node (node (lf 14295474325) (lf 109956263641146) (lf 14295474325) (lf 14295474325)) (node (lf 44535120453641) (lf 138003206357080) (lf 44535120453641) (lf 44535120453641)) (lf 7584194637) (lf 85769020735499)) (node (node (lf 35736342732817) (lf 1026943873228505152) (lf 35736342732817) (lf 35736342732817)) (node (lf 6107619411) (lf 855766402504769556) (lf 6107619411) (lf 6107619411)) (lf 16712130743) (lf 1117018059967332363)) (node (node (lf 1062946280693858444) (lf 1080983764853276748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101272265) (lf 8781442902787499622436) (lf 15101272265) (lf 15101272265)) (lf 3326231) (lf 1080987066341130268))) (node (node (node (lf 81000833945388945089052676) (lf 1116992771199549494) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 175926223011872) (lf 9150666049822886068324) (lf 175926223011872) (lf 175926223011872)) (lf 129757741613220) (lf 3375461)) (node (node (lf 10134659209) (lf 1117010363385823290) (lf 10134659209) (lf 10134659209)) (node (lf 119311039013001) (lf 101164197134344) (lf 119311039013001) (lf 119311039013001)) (lf 1974385) (lf 136347495383051)) (node (node (lf 11611185315) (lf 1026930672914759752) (lf 11611185315) (lf 11611185315)) (node (lf 102762974726246480931749908) (lf 104463671230486) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1711431637323710524) (lf 9150359765465805717532)) (node (node (lf 7583834161) (lf 1117024657037197388) (lf 7583834161) (lf 7583834161)) (node (lf 9224371956933029675210) (lf 909818389160575014) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309867) (lf 981879282807029804)))) (node (node (node (node (lf 548875) (lf 900814490588217388) (lf 548875) (lf 548875)) (node (lf 11946721428) (lf 1117009263874359380) (lf 11946721428) (lf 11946721428)) (node (lf 6376087639) (lf 107764891713604) (lf 6376087639) (lf 6376087639)) (lf 3473729)) (node (node (lf 5436088337) (lf 8412670160794827784246) (lf 5436088337) (lf 5436088337)) (node (lf 55531042021381) (lf 1130496975293464602) (lf 55531042021381) (lf 55531042021381)) (lf 8121016393) (lf 3424633)) (node (node (lf 120407060603027) (lf 8043681241621995257920) (lf 120407060603027) (lf 120407060603027)) (node (lf 100344827885064449117683724) (lf 8781325796003048243212) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 974899) (lf 126450682920971)) (node (node (lf 303113) (lf 8486484168583169130568) (lf 303113) (lf 303113)) (node (lf 999917878962176150) (lf 999903580947988502) (lf 999917878962176150) (lf 999917878962176150)) (lf 3195139) (lf 8043681221830785957916))) (node (node (node (lf 4630618117) (lf 1008923975818592300) (lf 4630618117) (lf 4630618117)) (node (lf 9076626847213796245654) (lf 1117010363385987158) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345441489) (lf 118760007204934) (lf 141302345441489) (lf 141302345441489)) (lf 3440973)) (node (node (lf 1220629) (lf 9150611981338590085174) (lf 1220629) (lf 1220629)) (node (lf 1026937276696404100) (lf 16845881528) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 61030076604459) (lf 3473791)) (node (node (lf 86321998758028) (lf 1008923977160769600) (lf 86321998758028) (lf 86321998758028)) (node (lf 12396576851988690042896) (lf 765688907164893196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 958565) (lf 119853881704459)) (node (node (lf 90673421238059478307602444) (lf 9150666034429723279432) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 136904298930391) (lf 101166881308704) (lf 136904298930391) (lf 136904298930391)) (lf 3211535) (lf 9150539909450900865052))) (node (node (node (lf 581639) (lf 9150611975841031946284) (lf 581639) (lf 581639)) (node (lf 11584825526706189451290) (lf 1080989269927788644) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1876069) (lf 3342681)) (node (node (lf 10537312389) (lf 1026930672914726970) (lf 10537312389) (lf 10537312389)) (node (lf 48933703852101) (lf 138004682096710) (lf 48933703852101) (lf 48933703852101)) (lf 7315497005) (lf 864785690750451723)) (node (node (lf 2885984291) (lf 8486529200181396406336) (lf 2885984291) (lf 2885984291)) (node (lf 14295916739) (lf 855768601528057876) (lf 14295916739) (lf 14295916739)) (lf 2039929) (lf 131948912394251)) (node (node (lf 1958065) (lf 15033253964) (lf 1958065) (lf 1958065)) (node (lf 1794139) (lf 8781442903887011250214) (lf 1794139) (lf 1794139)) (lf 3490077) (lf 9150611967044938924060))) (node (node (node (lf 10470137988) (lf 8043645207327418089526) (lf 10470137988) (lf 10470137988)) (node (lf 140750441873584) (lf 1117024657037197418) (lf 140750441873584) (lf 140750441873584)) (lf 6912794663) (lf 3359083)) (node (node (lf 14563860617) (lf 125359358771258) (lf 14563860617) (lf 14563860617)) (node (lf 118761216090248) (lf 104462732017672) (lf 118761216090248) (lf 118761216090248)) (lf 13577312605488510795824) (lf 981890277923356683)) (node (node (lf 15369347237) (lf 1117002666804346952) (lf 15369347237) (lf 15369347237)) (node (lf 121510330671253) (lf 828753600967917590) (lf 121510330671253) (lf 121510330671253)) (lf 2105581) (lf 9150404801462079504412)) (node (node (lf 132504104607917) (lf 8855401042256591503444) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956382669815962) (lf 104465954062378) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457325) (lf 1080958476085575724)))) (node (node (node (node (lf 1204357) (lf 981879282807177260) (lf 1204357) (lf 1204357)) (node (lf 1396180759362289702) (lf 9150566962934502342742) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 12913148743045081579550) (lf 118760007991384) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260741)) (node (node (lf 3422724115) (lf 8486466144289054965814) (lf 3422724115) (lf 3422724115)) (node (lf 117111478853827) (lf 1130514567479771162) (lf 117111478853827) (lf 117111478853827)) (lf 7584129097) (lf 3219847)) (node (node (lf 119857237680274) (lf 900825485704495168) (lf 119857237680274) (lf 119857237680274)) (node (lf 5436465227) (lf 6493947545257412608012) (lf 5436465227) (lf 5436465227)) (lf 2056439) (lf 1035944469373550603)) (node (node (lf 58827831877675) (lf 123158724952136) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777753) (lf 104463939665946) (lf 1777753) (lf 1777753)) (lf 3547567) (lf 900805694495195164))) (node (node (node (lf 10000343173) (lf 1008926174841880620) (lf 10000343173) (lf 10000343173)) (node (lf 16711622839) (lf 1080987070501879898) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564942032) (lf 972891881472720976) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211601)) (node (node (lf 1243039678052057092) (lf 9150666024534118629430) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 98531217821735768226848774) (lf 138001864179780) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 13355929156955920744490) (lf 819740897712504843)) (node (node (lf 120956816359564) (lf 8855401031261475225664) (lf 120956816359564) (lf 120956816359564)) (node (lf 131956429430984) (lf 104465953816588) (lf 131956429430984) (lf 131956429430984)) (lf 8121147479) (lf 126458870415371)) (node (node (lf 130303739125925) (lf 116555346772044) (lf 130303739125925) (lf 130303739125925)) (node (lf 16711885015) (lf 12751257632) (lf 16711885015) (lf 16711885015)) (lf 3326223) (lf 8855401011470265925660))) (node (node (node (lf 13422895236) (lf 1080958476085968940) (lf 13422895236) (lf 13422895236)) (node (lf 4094124061) (lf 131956428636266) (lf 4094124061) (lf 4094124061)) (lf 6778560549) (lf 3473755)) (node (node (lf 1237015) (lf 15033008186) (lf 1237015) (lf 1237015)) (node (lf 4899512329) (lf 828753600028393480) (lf 4899512329) (lf 4899512329)) (lf 1957999) (lf 864791188308672523)) (node (node (lf 11476967587) (lf 1035933474525855808) (lf 11476967587) (lf 11476967587)) (node (lf 14430134419) (lf 104465953882132) (lf 14430134419) (lf 14430134419)) (lf 140754200477880) (lf 774704901707366428)) (node (node (lf 1564839) (lf 125351439925324) (lf 1564839) (lf 1564839)) (node (lf 12765570287955624935450) (lf 909828290939273254) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244321) (lf 1116978477548781596))) (node (node (node (lf 139275) (lf 900819986133090358) (lf 139275) (lf 139275)) (node (lf 5033746499) (lf 1130500272620437512) (lf 5033746499) (lf 5033746499)) (lf 1108016365720846502) (lf 3539307)) (node (node (lf 14564139157) (lf 136354475212858) (lf 14564139157) (lf 14564139157)) (node (lf 99740291233317385788735498) (lf 7969876220142187741192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1153054011731837136) (lf 105560230330379)) (node (node (lf 1368103) (lf 8486457146985404858440) (lf 1368103) (lf 1368103)) (node (lf 990909030104334484) (lf 7231916392896497319958) (lf 990909030104334484) (lf 990909030104334484)) (lf 210014640652382) (lf 123155771768860)) (node (node (lf 3959840787) (lf 8486484175180238897236) (lf 3959840787) (lf 3959840787)) (node (lf 6241869853) (lf 104465954111536) (lf 6241869853) (lf 6241869853)) (lf 3424567) (lf 8043645201829859950636)))) (node (node (node (node (lf 1597587) (lf 94565114150956) (lf 1597587) (lf 1597587)) (node (lf 11437512780695877238806) (lf 1080987070233444438) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15034212570) (lf 936856486981271620) (lf 15034212570) (lf 15034212570)) (lf 3227975)) (node (node (lf 10403094675) (lf 8412697182392592056374) (lf 10403094675) (lf 10403094675)) (node (lf 117111478853765) (lf 138001058676774) (lf 117111478853765) (lf 117111478853765)) (lf 827465) (lf 3441021)) (node (node (lf 18143888236557) (lf 123158187835456) (lf 18143888236557) (lf 18143888236557)) (node (lf 5302214727) (lf 104463000141836) (lf 5302214727) (lf 5302214727)) (lf 2056419) (lf 1117009263874179083)) (node (node (lf 26941055131661) (lf 1026930673317609544) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426865737) (lf 7453250302382673575962) (lf 66526426865737) (lf 66526426865737)) (lf 3227913) (lf 123155771916316))) (node (node (node (lf 11074117765) (lf 9150566939844758159404) (lf 11074117765) (lf 11074117765)) (node (lf 1581241) (lf 9150612001129799385178) (lf 1581241) (lf 1581241)) (node (lf 6913040483) (lf 972885277557702724) (lf 6913040483) (lf 6913040483)) (lf 3375445)) (node (node (lf 10537312403) (lf 1026926274868150330) (lf 10537312403) (lf 10537312403)) (node (lf 4899528773) (lf 138002266832970) (lf 4899528773) (lf 4899528773)) (lf 7315742821) (lf 963856087935844363)) (node (node (lf 2080595991) (lf 8486484164185122619456) (lf 2080595991) (lf 2080595991)) (node (lf 131956429430984) (lf 909831587729326092) (lf 131956429430984) (lf 131956429430984)) (lf 974903) (lf 136354475212811)) (node (node (lf 130303739076749) (lf 1080981565829988428) (lf 130303739076749) (lf 130303739076749)) (node (lf 136903762026697) (lf 1071971067906097184) (lf 136903762026697) (lf 136903762026697)) (lf 3277077) (lf 8855419025868775440412))) (node (node (node (lf 614411) (lf 981884780365168694) (lf 614411) (lf 614411)) (node (lf 12953575607) (lf 8855473108646722584676) (lf 12953575607) (lf 12953575607)) (lf 129757741859012) (lf 3277151)) (node (node (lf 14429642899) (lf 1117009263874179130) (lf 14429642899) (lf 14429642899)) (node (lf 5973286921) (lf 792708305905909768) (lf 5973286921) (lf 5973286921)) (lf 7449960527) (lf 5100748811)) (node (node (lf 12013887651) (lf 9150666030031676768320) (lf 12013887651) (lf 12013887651)) (node (lf 1744981) (lf 855768601662275606) (lf 1744981) (lf 1744981)) (lf 2056411) (lf 8412490002516081475612)) (node (node (lf 4362477613) (lf 1080990361923141708) (lf 4362477613) (lf 4362477613)) (node (lf 122610379350171) (lf 1071957877524906022) (lf 122610379350171) (lf 122610379350171)) (lf 3424553) (lf 8855256905078282829868))) (node (node (node (lf 1140957193) (lf 1008916279908171830) (lf 1140957193) (lf 1140957193)) (node (lf 14161633475) (lf 1130522262853320712) (lf 14161633475) (lf 14161633475)) (lf 1108016365720846502) (lf 3408241)) (node (node (lf 118759605059732) (lf 1117018059967332410) (lf 118759605059732) (lf 118759605059732)) (node (lf 14631395522) (lf 6493920523659648335884) (lf 14631395522) (lf 14631395522)) (lf 1153054011731607728) (lf 1026930672914726923)) (node (node (lf 126456052375714) (lf 1008923977697640520) (lf 126456052375714) (lf 126456052375714)) (node (lf 52232775720983) (lf 8781442895090918227990) (lf 52232775720983) (lf 52232775720983)) (lf 17249018097) (lf 8043645193033766928412)) (node (node (lf 12282388643) (lf 123159530258516) (lf 12282388643) (lf 12282388643)) (node (lf 15101305051) (lf 936853187909517360) (lf 15101305051) (lf 15101305051)) (lf 3440955) (lf 8855301941074556616748))))) (node (node (node (node (node (lf 155653) (lf 1008916279237083180) (lf 155653) (lf 155653)) (node (lf 12349489316) (lf 8855473099850629562452) (lf 12349489316) (lf 12349489316)) (node (lf 14832803997) (lf 7969903263730184568880) (lf 14832803997) (lf 14832803997)) (lf 3375425)) (node (node (lf 3288473609) (lf 123157516746806) (lf 3288473609) (lf 3288473609)) (node (lf 55530505183301) (lf 1130494776001740822) (lf 55530505183301) (lf 55530505183301)) (lf 8121098343) (lf 3252619)) (node (node (lf 32437539397651) (lf 900825483691229248) (lf 32437539397651) (lf 32437539397651)) (node (lf 44535388872717) (lf 6493929530858903093260) (lf 44535388872717) (lf 44535388872717)) (lf 958515) (lf 119852807847947)) (node (node (lf 319497) (lf 9150548940839411433544) (lf 319497) (lf 319497)) (node (lf 103367511432038939215151126) (lf 909831588400414742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248821441) (lf 900805692481929244))) (node (node (node (lf 2483101701) (lf 954857686116761644) (lf 2483101701) (lf 2483101701)) (node (lf 135801968320663) (lf 8855473100950141190230) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025179345) (lf 972891881070067792) (lf 123710025179345) (lf 123710025179345)) (lf 3195211)) (node (node (lf 12013756563) (lf 1080987068085960758) (lf 12013756563) (lf 12013756563)) (node (lf 1026930679425286276) (lf 138001058758704) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13282196226605658701896) (lf 3383707)) (node (node (lf 85837127663780156267462668) (lf 8486457142587358347328) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7449862223) (lf 8781397853597086302220) (lf 7449862223) (lf 7449862223)) (lf 1728691) (lf 123159932780555)) (node (node (lf 90673421184014633310388236) (lf 9150620998433449492552) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 136903762043093) (lf 909831588668850202) (lf 136903762043093) (lf 136903762043093)) (lf 3260685) (lf 1008922875233206300))) (node (node (node (lf 73735) (lf 8486529189186280128556) (lf 73735) (lf 73735)) (node (lf 1414163272303001642) (lf 1117012562409242714) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 15369789603) (lf 3178841)) (node (node (lf 1220741) (lf 954873077803057210) (lf 1220741) (lf 1220741)) (node (lf 5973286983) (lf 138003609010270) (lf 5973286983) (lf 5973286983)) (lf 7584194605) (lf 1080949679992307723)) (node (node (lf 10625612834976808796176) (lf 1035951072483262528) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5839151123) (lf 7231799298206673846292) (lf 5839151123) (lf 5839151123)) (lf 16577781975) (lf 126450951569419)) (node (node (lf 1450155) (lf 1117012562409111628) (lf 1450155) (lf 1450155)) (node (lf 16711950553) (lf 828755801064947750) (lf 16711950553) (lf 16711950553)) (lf 3195163) (lf 1117015863360159772))) (node (node (node (lf 81000834017446539126980612) (lf 7379562420672666271798) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106115691389105) (lf 1080990361923174502) (lf 106115691389105) (lf 106115691389105)) (lf 1892455) (lf 3424613)) (node (node (lf 12416376981) (lf 1026940568519524410) (lf 12416376981) (lf 12416376981)) (node (lf 118761216090308) (lf 936849886690279432) (lf 118761216090308) (lf 118761216090308)) (lf 7584211025) (lf 105558217064459)) (node (node (lf 125905692565667) (lf 1035937872303718472) (lf 125905692565667) (lf 125905692565667)) (node (lf 117112149942421) (lf 882787994900365334) (lf 117112149942421) (lf 117112149942421)) (lf 2105595) (lf 7379517370382741323804)) (node (node (lf 12953460909) (lf 1008923978502946900) (lf 12953460909) (lf 12953460909)) (node (lf 9224371956933029675162) (lf 7969903258232626429990) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326251) (lf 123156845510700)))) (node (node (node (node (lf 286739) (lf 8855337969871575646252) (lf 286739) (lf 286739)) (node (lf 12349374612) (lf 9150666041026793046100) (lf 12349374612) (lf 12349374612)) (node (lf 6376087631) (lf 12752191558) (lf 6376087631) (lf 6376087631)) (lf 3522881)) (node (node (lf 5436219409) (lf 8855392018564662329398) (lf 5436219409) (lf 5436219409)) (node (lf 97926090784102505085681668) (lf 138001058578458) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 991335) (lf 3449251)) (node (node (lf 10470252690) (lf 1008916280579260480) (lf 10470252690) (lf 10470252690)) (node (lf 100344827939109294114947084) (lf 6051225687487578062860) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 811091) (lf 7114162187)) (node (node (lf 401417) (lf 9150566955237920948296) (lf 401417) (lf 401417)) (node (lf 9076798002144061571222) (lf 1071961174986047510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3252619) (lf 1008916278163341340))) (node (node (node (lf 4630683653) (lf 8486466138791496826924) (lf 4630683653) (lf 4630683653)) (node (lf 9076653868811560468630) (lf 9150666042126304673878) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9445746397716005191888) (lf 122058542137414) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3457357)) (node (node (lf 46731190509587) (lf 8855473083357955145782) (lf 46731190509587) (lf 46731190509587)) (node (lf 56630687899719) (lf 138002266783818) (lf 56630687899719) (lf 56630687899719)) (lf 13355938164705535475786) (lf 3506559)) (node (node (lf 120956816408724) (lf 8412679173491640680512) (lf 120956816408724) (lf 120956816408724)) (node (lf 101553901283135817486237712) (lf 7453250294686092181516) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 958549) (lf 1080983764853276683)) (node (node (lf 97318390292621) (lf 963886874261880908) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101272279) (lf 104465416192032) (lf 15101272279) (lf 15101272279)) (lf 3244303) (lf 8043744272225569259548))) (node (node (node (lf 1122313) (lf 1035922479409578028) (lf 1122313) (lf 1122313)) (node (lf 1414162721943142426) (lf 1117018066946818148) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 7315693667) (lf 3359067)) (node (node (lf 117108525670533) (lf 1035937872303685690) (lf 117108525670533) (lf 117108525670533)) (node (lf 44535120437257) (lf 1130534361910591562) (lf 44535120437257) (lf 44535120437257)) (lf 16175177957) (lf 123156845395979)) (node (node (lf 2886000675) (lf 1026926275271098432) (lf 2886000675) (lf 2886000675)) (node (lf 14295916691) (lf 101165002129428) (lf 14295916691) (lf 14295916691)) (lf 8121147481) (lf 136347495776263)) (node (node (lf 1400999) (lf 131956428636236) (lf 1400999) (lf 1400999)) (node (lf 52232909840411) (lf 104465954029606) (lf 52232909840411) (lf 52232909840411)) (lf 3522845) (lf 1035913683316555804))) (node (node (node (lf 11543879812) (lf 1008911881861595190) (lf 11543879812) (lf 11543879812)) (node (lf 1597507) (lf 137997837049864) (lf 1597507) (lf 1597507)) (lf 61029808365639) (lf 3391851)) (node (node (lf 14564139159) (lf 126458870415418) (lf 14564139159) (lf 14564139159)) (node (lf 1663051) (lf 936853185225162760) (lf 1663051) (lf 1663051)) (lf 132507192107217) (lf 123158187737099)) (node (node (lf 125905692565637) (lf 8043735289215570313288) (lf 125905692565637) (lf 125905692565637)) (node (lf 990910679573217476) (lf 855777397755428886) (lf 990910679573217476) (lf 990910679573217476)) (lf 2105565) (lf 864776894657544220)) (node (node (lf 131954281685164) (lf 9150548947436481200212) (lf 131954281685164) (lf 131954281685164)) (node (lf 1810525) (lf 936853187506864170) (lf 1810525) (lf 1810525)) (lf 3522861) (lf 1116987273641410604)))) (node (node (node (node (lf 1335429) (lf 123156845658156) (lf 1335429) (lf 1335429)) (node (lf 1396180759362289686) (lf 1026943874704900182) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 123710025195735) (lf 122058542874718) (lf 123710025195735) (lf 123710025195735)) (lf 3342661)) (node (node (lf 5570207763) (lf 963870382929657910) (lf 5570207763) (lf 5570207763)) (node (lf 125907571876035) (lf 1130534358689366042) (lf 125907571876035) (lf 125907571876035)) (lf 925797) (lf 3375485)) (node (node (lf 14631002258) (lf 8855337980866691924032) (lf 14631002258) (lf 14631002258)) (node (lf 5436465223) (lf 828747003226963980) (lf 5436465223) (lf 5436465223)) (lf 2023651) (lf 116555346771979)) (node (node (lf 10994736873683535806474) (lf 1080987069293920328) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 48934106603593) (lf 828753601236353050) (lf 48934106603593) (lf 48934106603593)) (lf 3383707) (lf 8855337961075482624028))) (node (node (node (lf 11074084997) (lf 8412697176895033917484) (lf 11074084997) (lf 11074084997)) (node (lf 12953526455) (lf 1117015867520909402) (lf 12953526455) (lf 12953526455)) (node (lf 1153045214564909264) (lf 1071971073275052112) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3244369)) (node (node (lf 1243039678521843716) (lf 900825483422728250) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1646665) (lf 12751642694) (lf 1646665) (lf 1646665)) (lf 13355938164155175485482) (lf 85765799510027)) (node (node (lf 2214846491) (lf 9150548936441364922432) (lf 2214846491) (lf 2214846491)) (node (lf 15034097864) (lf 882806691430170636) (lf 15034097864) (lf 15034097864)) (lf 8121147447) (lf 15033253899)) (node (node (lf 130303739125901) (lf 1080980466318344268) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709622493385) (lf 111063425695776) (lf 123709622493385) (lf 123709622493385)) (lf 3178773) (lf 1008926173768138780))) (node (node (node (lf 106507) (lf 1116987273641803820) (lf 106507) (lf 106507)) (node (lf 4362575917) (lf 136354475212906) (lf 4362575917) (lf 4362575917)) (lf 107598678076771388835266596) (lf 3490139)) (node (node (lf 10256632915856606773254) (lf 136347495530554) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5973352521) (lf 747672309632122888) (lf 5973352521) (lf 5973352521)) (lf 7584211051) (lf 123157516566539)) (node (node (lf 12013838499) (lf 8855473088855513284672) (lf 12013838499) (lf 12013838499)) (node (lf 14698569923) (lf 882809990501924884) (lf 14698569923) (lf 14698569923)) (lf 1153058410315055288) (lf 7084324429206577840156)) (node (node (lf 1958055) (lf 1080989262411497548) (lf 1958055) (lf 1958055)) (node (lf 12765561280206010400794) (lf 936849888703545382) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3277089) (lf 9150666010240467468316))) (node (node (node (lf 647185) (lf 7822320307239519846454) (lf 647185) (lf 647185)) (node (lf 13624713411) (lf 138001058430984) (lf 13624713411) (lf 13624713411)) (lf 130857387704486) (lf 3285391)) (node (node (lf 14564139145) (lf 1035953265466703930) (lf 14564139145) (lf 14564139145)) (node (lf 14631395522) (lf 972852292208869384) (lf 14631395522) (lf 14631395522)) (lf 1153054011731837104) (lf 1080969471201902603)) (node (node (lf 6912663591) (lf 954873079279550536) (lf 6912663591) (lf 6912663591)) (node (lf 990910679573102740) (lf 792716002487304214) (lf 990910679573102740) (lf 990910679573102740)) (lf 25636552814) (lf 1080949679992553500)) (node (node (lf 1499315) (lf 9150566961834990714964) (lf 1499315) (lf 1499315)) (node (lf 6241820749) (lf 101166881488944) (lf 6241820749) (lf 6241820749)) (lf 3522871) (lf 1008911881190506540)))) (node (node (node (node (lf 1597603) (lf 1080958476085723180) (lf 1597603) (lf 1597603)) (node (lf 101717107957927) (lf 1117015867252473942) (lf 101717107957927) (lf 101717107957927)) (node (lf 15034212566) (lf 972885284000301124) (lf 15034212566) (lf 15034212566)) (lf 3260743)) (node (node (lf 14161191059) (lf 981884781439172662) (lf 14161191059) (lf 14161191059)) (node (lf 125907571875973) (lf 138001461329958) (lf 125907571875973) (lf 125907571875973)) (lf 8121098313) (lf 3473789)) (node (node (lf 51129505521691) (lf 1080969471202000960) (lf 51129505521691) (lf 51129505521691)) (node (lf 6375989323) (lf 7453223273088327909388) (lf 6375989323) (lf 6375989323)) (lf 2056403) (lf 123159664312331)) (node (node (lf 59926672416811) (lf 8855464086054305038408) (lf 59926672416811) (lf 59926672416811)) (node (lf 1549287205854937160) (lf 8781415875692177211418) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3260681) (lf 1080949679992700956))) (node (node (node (lf 13221601413) (lf 1026943871886327852) (lf 13221601413) (lf 13221601413)) (node (lf 16711688377) (lf 1035947768177016922) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 972888576092618822) (lf 7181475939) (lf 7181475939)) (lf 3391829)) (node (node (lf 117108525670547) (lf 105560230330426) (lf 117108525670547) (lf 117108525670547)) (node (lf 40136939708425) (lf 114361960931408) (lf 40136939708425) (lf 40136939708425)) (lf 7315742797) (lf 981870486713761803)) (node (node (lf 6375596059) (lf 981890278997311552) (lf 6375596059) (lf 6375596059)) (node (lf 1728595) (lf 1071961174314958860) (lf 1728595) (lf 1728595)) (lf 7986798679) (lf 1035953265466703883)) (node (node (lf 1062946280693907620) (lf 1117010363385823308) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14564368585) (lf 828753601907441700) (lf 14564368585) (lf 14564368585)) (lf 3162391) (lf 9150566931048665137180))) (node (node (node (lf 1155085) (lf 123157516599350) (lf 1155085) (lf 1155085)) (node (lf 12886466742) (lf 9150621013826612281444) (lf 12886466742) (lf 12886466742)) (lf 129757741858980) (lf 3318163)) (node (node (lf 14429905047) (lf 123159664312378) (lf 14429905047) (lf 14429905047)) (node (lf 119311039013061) (lf 8781442887394336833544) (lf 119311039013061) (lf 119311039013061)) (lf 13503521126143666995278) (lf 126450682773515)) (node (node (lf 15235113123) (lf 954873077803089992) (lf 15235113123) (lf 15235113123)) (node (lf 48933972254741) (lf 8781343815899115896854) (lf 48933972254741) (lf 48933972254741)) (lf 893021) (lf 8486276978811053899804)) (node (node (lf 7583703085) (lf 1117019159478976588) (lf 7583703085) (lf 7583703085)) (node (lf 122610245066907) (lf 104464745283622) (lf 122610245066907) (lf 122610245066907)) (lf 3162411) (lf 9150404810258172526636))) (node (node (node (lf 2214731789) (lf 8412616117599299239990) (lf 2214731789) (lf 2214731789)) (node (lf 15235375299) (lf 1130496974353940492) (lf 15235375299) (lf 15235375299)) (lf 7584145509) (lf 3482023)) (node (node (lf 972878684649324680) (lf 126450951569466) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14631395522) (lf 828743704692031500) (lf 14631395522) (lf 14631395522)) (lf 1153054011597390000) (lf 1035937872303685643)) (node (node (lf 3288653861) (lf 8412679177889687191624) (lf 3288653861) (lf 3288653861)) (node (lf 48934106488855) (lf 104465953898518) (lf 48934106488855) (lf 48934106488855)) (lf 17249018081) (lf 1008911880116764700)) (node (node (lf 12282388627) (lf 1080987070099226708) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 972881984928546864) (lf 14832853205) (lf 14832853205)) (lf 3473723) (lf 9150449846254446313516))))) (node (node (node (node (node (lf 548869) (lf 8412616112101741101100) (lf 548869) (lf 548869)) (node (lf 12349489300) (lf 9150621005030519259220) (lf 12349489300) (lf 12349489300)) (node (lf 1008927827197329564) (lf 8781560002974881234992) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3408193)) (node (node (lf 5435957257) (lf 1116992771199696950) (lf 5435957257) (lf 5435957257)) (node (lf 55531042054213) (lf 138001461198870) (lf 55531042054213) (lf 55531042054213)) (lf 7584145481) (lf 3375481)) (node (node (lf 50031738724379) (lf 7822320312737077985344) (lf 50031738724379) (lf 50031738724379)) (node (lf 51132727140365) (lf 855766401967898636) (lf 51132727140365) (lf 51132727140365)) (lf 974947) (lf 15033008139)) (node (node (lf 3288637449) (lf 1008926176720928840) (lf 3288637449) (lf 3288637449)) (node (lf 122610110881943) (lf 936853186164686870) (lf 122610110881943) (lf 122610110881943)) (lf 3162371) (lf 7822320292945868685340))) (node (node (node (lf 4630585349) (lf 8855392013067104190508) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651925158) (lf 9150621006130030886998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490641) (lf 1071971072872398928) (lf 141302345490641) (lf 141302345490641)) (lf 3375437)) (node (node (lf 14161240211) (lf 1117015865104990262) (lf 14161240211) (lf 14161240211)) (node (lf 8412670170696942895236) (lf 104465416757296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 61030211084331) (lf 3408255)) (node (node (lf 86322065875085) (lf 8855392024062220468288) (lf 86322065875085) (lf 86322065875085)) (node (lf 1712209) (lf 828755799320117260) (lf 1712209) (lf 1712209)) (lf 1126035161941164210) (lf 1026940568519524363)) (node (node (lf 90673421238059478307651596) (lf 1080973869248757832) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564384981) (lf 101166210138144) (lf 14564384981) (lf 14564384981)) (lf 3326221) (lf 8412670146501176623132))) (node (node (node (lf 188423) (lf 1026915280154820652) (lf 188423) (lf 188423)) (node (lf 1414163272303001626) (lf 9150666044325327929434) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 15504007363) (lf 3227993)) (node (node (lf 14295408773) (lf 963880277192015930) (lf 14295408773) (lf 14295408773)) (node (lf 48933166964745) (lf 138004682752110) (lf 48933166964745) (lf 48933166964745)) (lf 7315693645) (lf 1116978477548142599)) (node (node (lf 1297054836638056464) (lf 123158188081216) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14430150867) (lf 8781325800401094754324) (lf 14430150867) (lf 14430150867)) (lf 16577781943) (lf 1080990361923141643)) (node (node (lf 1450151) (lf 125359358771276) (lf 1450151) (lf 1450151)) (node (lf 16711885001) (lf 828759099599880230) (lf 16711885001) (lf 16711885001)) (lf 3244315) (lf 1026906484061798428))) (node (node (node (lf 95118293049477) (lf 7822284278442500816950) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115624272048) (lf 1117019159479009382) (lf 106115624272048) (lf 106115624272048)) (lf 7449927751) (lf 3457381)) (node (node (lf 14563860629) (lf 1035947767908483130) (lf 14563860629) (lf 14563860629)) (node (lf 972891882211803272) (lf 972878683709308936) (lf 972891882211803272) (lf 972891882211803272)) (lf 7584210993) (lf 954868679756480523)) (node (node (lf 15369281699) (lf 109958276939848) (lf 15369281699) (lf 15369281699)) (node (lf 121510599237829) (lf 82468069965846) (lf 121510599237829) (lf 121510599237829)) (lf 2056429) (lf 8043600157037493141532)) (node (node (lf 16174686381) (lf 8486466160781729382484) (lf 16174686381) (lf 16174686381)) (node (lf 9224371956933029609626) (lf 8781559997477323096102) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375405) (lf 1026915279751823404)))) (node (node (node (node (lf 548883) (lf 9150485875051465343020) (lf 548883) (lf 548883)) (node (lf 1499191) (lf 8486484176279750525014) (lf 1499191) (lf 1499191)) (node (lf 6376087583) (lf 111063426596938) (lf 6376087583) (lf 6376087583)) (lf 3547567)) (node (node (lf 1543675923) (lf 9150539923744552026166) (lf 1543675923) (lf 1543675923)) (node (lf 97926681079912863791333380) (lf 138001461231642) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 843849) (lf 3539321)) (node (node (lf 119857237680274) (lf 8412616123096857378880) (lf 119857237680274) (lf 119857237680274)) (node (lf 100344827939107644646129676) (lf 6125012663782550487052) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 679987) (lf 136347495530507)) (node (node (lf 1333091880531165192) (lf 1026943873765376072) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 1108004270019068054) (lf 8191237156723686408214) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3350935) (lf 8412616103305648078876))) (node (node (node (lf 4630814725) (lf 8855401020266358947884) (lf 4630814725) (lf 4630814725)) (node (lf 12953526455) (lf 1026943874973335642) (lf 12953526455) (lf 12953526455)) (node (lf 1013431976714764496) (lf 130854635290694) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490125)) (node (node (lf 1243008891726479364) (lf 1080963973644107830) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 98530627489893313900199942) (lf 130854232694894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13355938164705535475754) (lf 3539327)) (node (node (lf 120956816408716) (lf 8486466149786613104704) (lf 120956816408716) (lf 120956816408716)) (node (lf 12396716465226540187664) (lf 7453277316283856453644) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2023543) (lf 1117012562409111563)) (node (node (lf 130304007577771) (lf 981901273039798348) (lf 130304007577771) (lf 130304007577771)) (node (lf 136903762043081) (lf 936845484885409824) (lf 136903762043081) (lf 136903762043081)) (lf 3260687) (lf 1008923974744850460))) (node (node (node (lf 9740205138888510980100) (lf 8855473077860397006892) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362575931) (lf 1080990369439416422) (lf 4362575931) (lf 4362575931)) (lf 6778806341) (lf 3391835)) (node (node (lf 14295474325) (lf 1080973869248479290) (lf 14295474325) (lf 14295474325)) (node (lf 5973286981) (lf 828752500516749320) (lf 5973286981) (lf 5973286981)) (lf 16175177901) (lf 1035922479140667403)) (node (node (lf 3422904355) (lf 8855464081656258527296) (lf 3422904355) (lf 3422904355)) (node (lf 14698602707) (lf 104463537012756) (lf 14698602707) (lf 14698602707)) (lf 1693419988264583256) (lf 136347495776267)) (node (node (lf 1564843) (lf 136354475212876) (lf 1564843) (lf 1564843)) (node (lf 12765570287955625001034) (lf 882806693175001126) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178785) (lf 8855473069064303984668))) (node (node (node (lf 11544002701) (lf 864791191127326774) (lf 11544002701) (lf 11544002701)) (node (lf 4765294659) (lf 16845881461) (lf 4765294659) (lf 4765294659)) (lf 61029808136231) (lf 3457387)) (node (node (lf 12416360585) (lf 15033253946) (lf 12416360585) (lf 12416360585)) (node (lf 58829979623499) (lf 972881982244192264) (lf 58829979623499) (lf 58829979623499)) (lf 141303419363537) (lf 1026926274868150283)) (node (node (lf 15369281669) (lf 1008922878185996360) (lf 15369281669) (lf 15369281669)) (node (lf 990910679573217428) (lf 8781415873493153955862) (lf 990910679573217428) (lf 990910679573217428)) (lf 1941725) (lf 900805692213379100)) (node (node (lf 3959873587) (lf 1008926177526235220) (lf 3959873587) (lf 3959873587)) (node (lf 6241869909) (lf 972881984525893674) (lf 6241869909) (lf 6241869909)) (lf 3359031) (lf 7379562415175108132908)))) (node (node (node (node (lf 1597573) (lf 1026915279751970860) (lf 1597573) (lf 1597573)) (node (lf 11437512780695877238806) (lf 1035951073959657558) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123160269373654) (lf 130854635896942) (lf 123160269373654) (lf 123160269373654)) (lf 3162439)) (node (node (lf 1812127763) (lf 8855401025763917086774) (lf 1812127763) (lf 1812127763)) (node (lf 125908377182403) (lf 16845881376) (lf 125908377182403) (lf 125908377182403)) (lf 8121000009) (lf 3391869)) (node (node (lf 1286173) (lf 9150485886046581620800) (lf 1286173) (lf 1286173)) (node (lf 6376005711) (lf 855768600991186956) (lf 6376005711) (lf 6376005711)) (lf 2023635) (lf 1080980466318344199)) (node (node (lf 11544125602) (lf 1117015866312949832) (lf 11544125602) (lf 11544125602)) (node (lf 66526426882133) (lf 855777398023864346) (lf 66526426882133) (lf 66526426882133)) (lf 3178761) (lf 9150485866255372320796))) (node (node (node (lf 13221568645) (lf 8486484153190006341676) (lf 13221568645) (lf 13221568645)) (node (lf 136902151184567) (lf 8486529214475047567450) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214430691536) (lf 999917877283504216) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3260753)) (node (node (lf 1220755) (lf 981890277923356730) (lf 1220755) (lf 1220755)) (node (lf 44535120453701) (lf 16845881414) (lf 44535120453701) (lf 44535120453701)) (lf 1941613) (lf 864776894657298443)) (node (node (lf 2214846487) (lf 1008926176184057920) (lf 2214846487) (lf 2214846487)) (node (lf 16107839688) (lf 909828289194442764) (lf 16107839688) (lf 16107839688)) (lf 974951) (lf 131956428636171)) (node (node (lf 97318390243469) (lf 1117009263874179148) (lf 97318390243469) (lf 97318390243469)) (node (lf 136904298930389) (lf 114361960628256) (lf 136904298930389) (lf 136904298930389)) (lf 3195157) (lf 8412697168098940895260))) (node (node (node (lf 221195) (lf 9150666019036560490540) (lf 221195) (lf 221195)) (node (lf 4362575901) (lf 1117024664016584816) (lf 4362575901) (lf 4362575901)) (lf 125909316706469) (lf 3539291)) (node (node (lf 10256777031044682629126) (lf 123159530078266) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 48933703852041) (lf 8781397851398063046664) (lf 48933703852041) (lf 48933703852041)) (lf 7584211047) (lf 100062672109579)) (node (node (lf 15235063971) (lf 9150620994035402981440) (lf 15235063971) (lf 15235063971)) (node (lf 14698569875) (lf 909831588266197012) (lf 14698569875) (lf 14698569875)) (lf 136905708208312) (lf 7379472334386467536924)) (node (node (lf 1958079) (lf 1117018059967332428) (lf 1958079) (lf 1958079)) (node (lf 12765570287405265141786) (lf 972878685722574886) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326241) (lf 7379517379178834346028))) (node (node (node (lf 647199) (lf 7896107283534492270646) (lf 647199) (lf 647199)) (node (lf 14161584323) (lf 138001461084168) (lf 14161584323) (lf 14161584323)) (lf 135255434215590) (lf 3309935)) (node (node (lf 101165137297544) (lf 125351439925306) (lf 101165137297544) (lf 101165137297544)) (node (lf 1663170) (lf 7969903241739952013320) (lf 1663170) (lf 1663170)) (lf 1085498367919390896) (lf 1116998268757737483)) (node (node (lf 127005875298467) (lf 8855392028460266979400) (lf 127005875298467) (lf 127005875298467)) (node (lf 1761367) (lf 7969786155846221561878) (lf 1761367) (lf 1761367)) (lf 25636552798) (lf 1116978477548388380)) (node (node (lf 1466531) (lf 1026943874570682452) (lf 1466531) (lf 1466531)) (node (lf 6241820701) (lf 1071957878195994672) (lf 6241820701) (lf 6241820701)) (lf 3359035) (lf 8412580083304722071596)))) (node (node (node (node (lf 106663500726404) (lf 1116987273641558060) (lf 106663500726404) (lf 106663500726404)) (node (lf 105015642841239) (lf 8486529212276024311894) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967062742) (lf 114361557975110) (lf 14967062742) (lf 14967062742)) (lf 3293511)) (node (node (lf 10403111059) (lf 9150566945342316298294) (lf 10403111059) (lf 10403111059)) (node (lf 125908377182341) (lf 138001461362730) (lf 125908377182341) (lf 125908377182341)) (lf 991345) (lf 3506557)) (node (node (lf 15944730714125) (lf 1116998268757835840) (lf 15944730714125) (lf 15944730714125)) (node (lf 7449731147) (lf 828753600296828940) (lf 7449731147) (lf 7449731147)) (lf 2056371) (lf 1035945568885194763)) (node (node (lf 24741897609229) (lf 9150611991234194735176) (lf 24741897609229) (lf 24741897609229)) (node (lf 1549304248486510664) (lf 104465953931290) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3326217) (lf 1116978477548535836))) (node (node (node (lf 11074183301) (lf 1035951071141085228) (lf 11074183301) (lf 11074183301)) (node (lf 2039993) (lf 8855473103149164445786) (lf 2039993) (lf 2039993)) (node (lf 7181492323) (lf 1071967769371164742) (lf 7181492323) (lf 7181492323)) (lf 3424597)) (node (node (lf 14295408787) (lf 1080969471201902650) (lf 14295408787) (lf 14295408787)) (node (lf 48933703852103) (lf 138002669486160) (lf 48933703852103) (lf 48933703852103)) (lf 7315742765) (lf 123155771523083)) (node (node (lf 6375596055) (lf 8855419045659984740416) (lf 6375596055) (lf 6375596055)) (node (lf 5839167571) (lf 8781587004781436207116) (lf 5839167571) (lf 5839167571)) (lf 16712130791) (lf 125351439925259)) (node (node (lf 1062946280693907596) (lf 123159932780620) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16711885013) (lf 8781397866791225835556) (lf 16711885013) (lf 16711885013)) (lf 3227927) (lf 1026943870812586012))) (node (node (node (lf 42334217805837) (lf 100062672142390) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581121) (lf 1080989262411546724) (lf 1581121) (lf 1581121)) (lf 125909249589412) (lf 3342687)) (node (node (lf 118209782145171) (lf 1035945568885194810) (lf 118209782145171) (lf 118209782145171)) (node (lf 114912455598217) (lf 104465953783816) (lf 114912455598217) (lf 114912455598217)) (lf 16175194343) (lf 7114014731)) (node (node (lf 1351717) (lf 963880277192048712) (lf 1351717) (lf 1351717)) (node (lf 102762974726248130400632900) (lf 765694402843901974) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 892989) (lf 774704904928591900)) (node (node (lf 62126769446957) (lf 131948912394316) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245001371) (lf 909831589474156582) (lf 122610245001371) (lf 122610245001371)) (lf 3195179) (lf 864785690750566444))) (node (node (node (lf 3288473613) (lf 900819988146356278) (lf 3288473613) (lf 3288473613)) (node (lf 1017928978064244931) (lf 792710508083281932) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 8121016421) (lf 3359091)) (node (node (lf 118759605059720) (lf 1117019159478976570) (lf 118759605059720) (lf 118759605059720)) (node (lf 44535388921925) (lf 855765302456254476) (lf 44535388921925) (lf 44535388921925)) (lf 974965) (lf 109958276907019)) (node (node (lf 319525) (lf 8486466154184659615816) (lf 319525) (lf 319525)) (node (lf 52232641470487) (lf 1071957876451164182) (lf 52232641470487) (lf 52232641470487)) (lf 17249018049) (lf 8412580074508629049372)) (node (node (lf 12416606373) (lf 1117015867118256212) (lf 12416606373) (lf 12416606373)) (node (lf 14832853149) (lf 999903582692818992) (lf 14832853149) (lf 14832853149)) (lf 3506491) (lf 900814488574951468))))) (node (node (node (node (node (lf 155659) (lf 8486403088396713525292) (lf 155659) (lf 155659)) (node (lf 101167016476820) (lf 1080980466318524500) (lf 101167016476820) (lf 101167016476820)) (node (lf 1826911) (lf 8781623053369664536624) (lf 1826911) (lf 1826911)) (lf 3440961)) (node (node (lf 3288604689) (lf 1008922876978036790) (lf 3288604689) (lf 3288604689)) (node (lf 55531042086981) (lf 1130494776270176282) (lf 55531042086981) (lf 55531042086981)) (lf 925799) (lf 3408249)) (node (node (lf 85232590831888008332066826) (lf 7896107289032050409536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 59928820162573) (lf 7231799293808627335180) (lf 59928820162573) (lf 59928820162573)) (lf 974931) (lf 125351037075467)) (node (node (lf 401445) (lf 8412697192288196706376) (lf 401445) (lf 401445)) (node (lf 1108007568621101266) (lf 972881983183716374) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3187075) (lf 7896107269240841109532))) (node (node (node (lf 1409392645) (lf 9150539918246993887276) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651925142) (lf 1080981565830152278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890961617) (lf 114361960628294) (lf 123709890961617) (lf 123709890961617)) (lf 3391821)) (node (node (lf 7748434236364146507923) (lf 8855464076158700388406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1026937276495052932) (lf 138001461411888) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 61030076801067) (lf 3441023)) (node (node (lf 121506572230797) (lf 9150539929242110165056) (lf 121506572230797) (lf 121506572230797)) (node (lf 62127843418185) (lf 855777397084340236) (lf 62127843418185) (lf 62127843418185)) (lf 991349) (lf 1035947767908483083)) (node (node (lf 90673421238057828838834188) (lf 1117002666804592712) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709622509769) (lf 936839987327189024) (lf 123709622509769) (lf 123709622509769)) (lf 3162383) (lf 8855392004271011168284))) (node (node (node (lf 319495) (lf 8855464070661142249516) (lf 319495) (lf 319495)) (node (lf 1414163272302936090) (lf 1035953273654001764) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 15504007331) (lf 3277145)) (node (node (lf 1745045) (lf 123158724673594) (lf 1745045) (lf 1745045)) (node (lf 4899528713) (lf 138002265882694) (lf 4899528713) (lf 4899528713)) (lf 7315693613) (lf 1116978477548142603)) (node (node (lf 1335331) (lf 1117015865776078912) (lf 1335331) (lf 1335331)) (node (lf 14698586323) (lf 828747003763834900) (lf 14698586323) (lf 14698586323)) (lf 16577650871) (lf 1117019159478976523)) (node (node (lf 1564849) (lf 126458870415436) (lf 1564849) (lf 1564849)) (node (lf 9150593986187843240136) (lf 792724798580326438) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3375389) (lf 8855464061865049227292))) (node (node (node (lf 94568470126724) (lf 7896071254737473241142) (lf 94568470126724) (lf 94568470126724)) (node (lf 140750441922744) (lf 9150666050922397696102) (lf 140750441922744) (lf 140750441922744)) (lf 7449927719) (lf 3228009)) (node (node (lf 12416376969) (lf 1117012562409111610) (lf 12416376969) (lf 12416376969)) (node (lf 118760746287240) (lf 1071957875511640072) (lf 118760746287240) (lf 118760746287240)) (lf 7583965233) (lf 963875879145439243)) (node (node (lf 11611185285) (lf 1080973869248512072) (lf 11611185285) (lf 11611185285)) (node (lf 119311307415701) (lf 1071939182068498454) (lf 119311307415701) (lf 119311307415701)) (lf 2056413) (lf 8412535038512355262492)) (node (node (lf 16174817457) (lf 963886875604074580) (lf 16174817457) (lf 16174817457)) (node (lf 9224362949183415074970) (lf 8781587019075087368230) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391789) (lf 94565114003500)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857684640301100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1396146124410372118) (lf 981902373625217110) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6376054863) (lf 114361961480272) (lf 6376054863) (lf 6376054863)) (lf 3195205)) (node (node (lf 1812111379) (lf 1008923976489680950) (lf 1812111379) (lf 1812111379)) (node (lf 97926681115941660810297348) (lf 137999044624410) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8121098341) (lf 3187075)) (node (node (lf 14631010459) (lf 8486403099391829803072) (lf 14631010459) (lf 14631010459)) (node (lf 100344827939109294114897932) (lf 6272586616372495335436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13651122103079349665842) (lf 1026937269984591883)) (node (node (lf 1400875) (lf 1035951073020133448) (lf 1400875) (lf 1400875)) (node (lf 1108007568621101206) (lf 101165404782618) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3449251) (lf 8486403079600620503068))) (node (node (node (lf 9463472261) (lf 9150548925446248644652) (lf 9463472261) (lf 9463472261)) (node (lf 1515703) (lf 1035951074228093018) (lf 1515703) (lf 1515703)) (node (lf 1153045214564942040) (lf 972888582937837642) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178833)) (node (node (lf 10182981046450943836164) (lf 1116992771199942710) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 98531217785703672605851654) (lf 138004682702958) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13355938164705535279146) (lf 774704900767711243)) (node (node (lf 990878240020267148) (lf 963875880487796800) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 132506252353737) (lf 8781442889593360089100) (lf 132506252353737) (lf 132506252353737)) (lf 991351) (lf 125359358771211)) (node (node (lf 95119232770189) (lf 123159530078284) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564384969) (lf 1071953475719790624) (lf 14564384969) (lf 14564384969)) (lf 3293455) (lf 8486466129995403804700))) (node (node (node (lf 13490004101) (lf 9150620983040286703660) (lf 13490004101) (lf 13490004101)) (node (lf 4094124077) (lf 1117019166458445926) (lf 4094124077) (lf 4094124077)) (lf 7315693637) (lf 3440987)) (node (node (lf 14295408773) (lf 1117002666804314170) (lf 14295408773) (lf 14295408773)) (node (lf 48933166948361) (lf 8781388844198808289288) (lf 48933166948361) (lf 48933166948361)) (lf 15906676909) (lf 1116987273641295883)) (node (node (lf 11208532131) (lf 9150611986836148224064) (lf 11208532131) (lf 11208532131)) (node (lf 14430134467) (lf 828753600833699860) (lf 14430134467) (lf 14430134467)) (lf 140754200477912) (lf 1117024657037197323)) (node (node (lf 1958059) (lf 1035953265466703948) (lf 1958059) (lf 1958059)) (node (lf 12765570287955625000986) (lf 101166210400294) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211553) (lf 9150620974244193681436))) (node (node (node (lf 94568470126724) (lf 9150449851752004452406) (lf 94568470126724) (lf 94568470126724)) (node (lf 5033730115) (lf 1130496974085505032) (lf 5033730115) (lf 5033730115)) (lf 135255904018658) (lf 3506539)) (node (node (lf 14563844233) (lf 131956428636218) (lf 14563844233) (lf 14563844233)) (node (lf 99739700883462732043010058) (lf 882780298453483528) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507191877809) (lf 1035933474257109003)) (node (node (lf 1026915284114751620) (lf 8412670170690432434248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972894631594852500) (lf 855780696290361366) (lf 972894631594852500) (lf 972894631594852500)) (lf 140754267504860) (lf 981870486714007580)) (node (node (lf 3691405331) (lf 8412697198885266473044) (lf 3691405331) (lf 3691405331)) (node (lf 6241869901) (lf 972870983906541610) (lf 6241869901) (lf 6241869901)) (lf 3408183) (lf 864785691555921964)))) (node (node (node (node (lf 1335443) (lf 1035922479140929580) (lf 1335443) (lf 1335443)) (node (lf 1396180759362191382) (lf 123159664476246) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 123160269373654) (lf 107764488126532) (lf 123160269373654) (lf 123160269373654)) (lf 3211591)) (node (node (lf 10134659219) (lf 9150548930943806783542) (lf 10134659219) (lf 10134659219)) (node (lf 125908377215173) (lf 101166210785318) (lf 125908377215173) (lf 125908377215173)) (lf 991333) (lf 3416479)) (node (node (lf 18143888236565) (lf 981890277923455040) (lf 18143888236565) (lf 18143888236565)) (node (lf 7449747535) (lf 101164465258508) (lf 7449747535) (lf 7449747535)) (lf 2023603) (lf 1080980466318344203)) (node (node (lf 1417261) (lf 8486529204579442917448) (lf 1417261) (lf 1417261)) (node (lf 66526426882121) (lf 765696603746287642) (lf 66526426882121) (lf 66526426882121)) (lf 3211529) (lf 981870486714155036))) (node (node (node (lf 10000375941) (lf 8855419034664868462636) (lf 10000375941) (lf 10000375941)) (node (lf 16711622839) (lf 8855464095949909688410) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 1071975471321563224) (lf 1859683) (lf 1859683)) (lf 3342673)) (node (node (lf 14295408787) (lf 123158187737146) (lf 14295408787) (lf 14295408787)) (node (lf 48933166964805) (lf 111063426048074) (lf 48933166964805) (lf 48933166964805)) (lf 7584194667) (lf 954848888546885643)) (node (node (lf 6375612447) (lf 8412697187890150195264) (lf 6375612447) (lf 6375612447)) (node (lf 16107962577) (lf 104463000453132) (lf 16107962577) (lf 16107962577)) (lf 974935) (lf 136354475212807)) (node (node (lf 130304007577741) (lf 1035945568885194828) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101272277) (lf 118760007204896) (lf 15101272277) (lf 15101272277)) (lf 3227925) (lf 8486484144393913319452))) (node (node (node (lf 352267) (lf 900819985864540214) (lf 352267) (lf 352267)) (node (lf 4094009373) (lf 1035953265735155812) (lf 4094009373) (lf 4094009373)) (lf 130307497435301) (lf 3211615)) (node (node (lf 12282159251) (lf 1080980466318344250) (lf 12282159251) (lf 12282159251)) (node (lf 5436416009) (lf 828759097586614280) (lf 5436416009) (lf 5436416009)) (lf 7449960551) (lf 105557411708939)) (node (node (lf 12013854883) (lf 1116998268758081600) (lf 12013854883) (lf 12013854883)) (node (lf 8043744303020015894674) (lf 936853186030469140) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140754200232120) (lf 8043555121041219354652)) (node (node (lf 1450033) (lf 126450951569484) (lf 1450033) (lf 1450033)) (node (lf 122610379350219) (lf 999900283486847014) (lf 122610379350219) (lf 122610379350219)) (lf 3375401) (lf 1008906383632285740))) (node (node (node (lf 9961593097067841011718) (lf 8043681236124437119030) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 15235326147) (lf 1130514566271811592) (lf 15235326147) (lf 15235326147)) (lf 135255904018598) (lf 3342703)) (node (node (lf 118757323341960) (lf 1080989262411497530) (lf 118757323341960) (lf 118757323341960)) (node (lf 1786059) (lf 6124985642184786214924) (lf 1786059) (lf 1786059)) (lf 9445818464107209818288) (lf 954873077803057163)) (node (node (lf 15503646887) (lf 9150539933640156676168) (lf 15503646887) (lf 15503646887)) (node (lf 52232775721031) (lf 8191147084731138834454) (lf 52232775721031) (lf 52232775721031)) (lf 25636487262) (lf 7379562406379015110684)) (node (node (lf 1466515) (lf 1035951073825439828) (lf 1466515) (lf 1466515)) (node (lf 6241755165) (lf 104465416372272) (lf 6241755165) (lf 6241755165)) (lf 3391803) (lf 864785693569187884)))) (node (node (node (node (lf 872488965) (lf 7896161321232462676012) (lf 872488965) (lf 872488965)) (node (lf 100617327796375) (lf 8855464093750886432854) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025212121) (lf 118759604551750) (lf 123710025212121) (lf 123710025212121)) (lf 3342663)) (node (node (lf 12013723795) (lf 1026943872557416502) (lf 12013723795) (lf 12013723795)) (node (lf 1026937276696404162) (lf 1130514568553513002) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 925769) (lf 3539325)) (node (node (lf 18143888187405) (lf 7896161332227578953792) (lf 18143888187405) (lf 18143888187405)) (node (lf 6375989319) (lf 855775198061051916) (lf 6375989319) (lf 6375989319)) (lf 1859795) (lf 117654858416139)) (node (node (lf 90671650296583557193433100) (lf 1035937872572366920) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 123709622509781) (lf 909828290133966874) (lf 123709622509781) (lf 123709622509781)) (lf 3195149) (lf 7896161312436369653788))) (node (node (node (lf 13221666949) (lf 123156845903916) (lf 13221666949) (lf 13221666949)) (node (lf 16711688377) (lf 9150621008329054142554) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 1071971067906097222) (lf 15504023779) (lf 15504023779)) (lf 3490133)) (node (node (lf 1286293) (lf 1116998268757737530) (lf 1286293) (lf 1286293)) (node (lf 5436416071) (lf 118760007442520) (lf 5436416071) (lf 5436416071)) (lf 7584194661) (lf 1035913683047514123)) (node (node (lf 35736342749213) (lf 9150566950839874437184) (lf 35736342749213) (lf 35736342749213)) (node (lf 6107603027) (lf 6493929535256949604372) (lf 6107603027) (lf 6107603027)) (lf 16712130775) (lf 1080989262411497483)) (node (node (lf 1062944631225090188) (lf 1026940568519524428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136904298930377) (lf 828759099465662500) (lf 136904298930377) (lf 136904298930377)) (lf 3277079) (lf 1035951070067343388))) (node (node (node (lf 80999653353768227677749252) (lf 1080963973643714614) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 175926223011888) (lf 1117018059967381604) (lf 175926223011888) (lf 175926223011888)) (lf 1062975421309026468) (lf 3514795)) (node (node (lf 117659959222418) (lf 1080981565829988410) (lf 117659959222418) (lf 117659959222418)) (node (lf 119310502109321) (lf 882806691161735176) (lf 119310502109321) (lf 119310502109321)) (lf 16108085478) (lf 131948912001035)) (node (node (lf 6778363941) (lf 123158724706376) (lf 6778363941) (lf 6778363941)) (node (lf 102762974726248130400632852) (lf 792716001010778134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 761917) (lf 8855211860285916020764)) (node (node (lf 4362477585) (lf 136347495776332) (lf 4362477585) (lf 4362477585)) (node (lf 120410684874907) (lf 936853187238428710) (lf 120410684874907) (lf 120410684874907)) (lf 3244331) (lf 900814488306401324))) (node (node (node (lf 5435957261) (lf 8855337975369133785142) (lf 5435957261) (lf 5435957261)) (node (lf 1613893) (lf 104463000838156) (lf 1613893) (lf 1613893)) (lf 6913040457) (lf 3391859)) (node (node (lf 118759605043336) (lf 136347495776314) (lf 118759605043336) (lf 118759605043336)) (node (lf 44535388921869) (lf 675616912067182604) (lf 44535388921869) (lf 44535388921869)) (lf 958563) (lf 1117002666804314119)) (node (node (lf 3288653833) (lf 963880278534307912) (lf 3288653833) (lf 3288653833)) (node (lf 47834326425623) (lf 882809990636142614) (lf 47834326425623) (lf 47834326425623)) (lf 17248952545) (lf 8855301932278463594524)) (node (node (lf 12013838485) (lf 8855464092651374805076) (lf 12013838485) (lf 12013838485)) (node (lf 15101305045) (lf 1071961176730878000) (lf 15101305045) (lf 15101305045)) (lf 3522875) (lf 7822320301741961707564))))))
set_option maxRecDepth 524288 in
private def p22085 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ae40e18101197e1474288822b01a62a7425481c9155d098e01885670ab2098a51dc045008e2a0a3e5c7cb039628ec55c8a9d03a62abc2548aaf154e146428885630aca13cc2378ab509ca33aa561c0d7014d2a460a7816e947707143e54a25943a125c512485d857e33823e5c7cb10ba2a6a47dc03300a121760c08aa68b5b16b403b47e7862233ba3e5c1c3153a07243f385110f9631bc28d8a7515722abc2548a3b07962b0c55480f3071a21723e5c1c90f961f9e54887e68f9734243e580e715551f2e28881c90a322a74684847915362ad4557846d095228ec47d8105158e1f2a684cc6f14e916e633985b89a0f044c00c82fa9a070cbc27d4d018c2a165251dca9b155e156428c851108f22ad42368a3a98df062c6378d0119922a8a680cc6f154d187e30f82ac98df071463742f184e20bc2637c1c718dd336e30b86238d22188a30cc0431a0116ae03b8cdb01a9169e03b85a70b561a3c34185950c3234060268005055933de2ac82fa99a30b2c194466b8cd61a5c3528570959711240b74ac580860352548ca9115250bc625482f0955f2abc5624ac98b3218ca18ec31d15920c645654cbb8b4e01da637c183153519fe34b867f0a1d2a7e02b805919ba2a7a545c22f044d29b6021802505a201322f0c65b0bc1187e300861e8b5316a403b493b80ee0cb463785a6925f072427848f58b6a02b245dc04300f2017c02685d98b3216822c7c58f0bb1226e126825e91271a942fbc6970bed21b62de85d090bb156420e47f78c6e18042d247e781a608bc5454067836a019a2faccfd0c0d15362b086870d2e1a52131c011005e04c408840d38a9a034c42e85f504c6146428881c503922a6c0b9847111f5098e131825a8beb17d41008cc901a61594546889b154e33dc45d81c103b21f9a2fac0d30a3a08246648aa7047208f445d88ff03b21f9c0b4849711e9034e06987f70bea21b23fbc0d3112617d412d8aa9150a034411e8957125e101c65686a50d2e17dc67a8497049e252c0b487f6925f156449d85110a362b0c204892f19762512449c51d0406082411c88929137147411c82029127156412d8a8d016a02fc08846d58d4a193634b864c8beb08e42a6c51d19a1034e12e824d04b62a140688aa901a607b412285f50bf217fc351868b0c1a180c2f886ad03e208f42a6468983c2097a2a6cca10ab2290c288851b080e10245148cbb14a507c629982110302097a069c55911361b5412e825b150a0344536824d0a22146c68088af0a5e340c1228247029a07c406986070c161a2c30686890d5a15346568391080e10241c5889281a7011412f826103b204d40c980d31a0b16f42ef4d038a5e158c2b285f50bfe1a8c30686030d5a097c2b981d703c2134427988ac9a03097467fc25b047a2aa2658ccf50bea1a8c6584cfd8d161a222d7c5af00ed2a165468cbf150918ee34b863a99f702fc1024cd1840a3344545459384be164c2fa4cf9832a005c2f94cf78ab20264092811099eb07b412246a18d461a8465645b58b6a1a442cb4a91951212a45484cf383a233240c08a9899a302642f945dd832601dc66885dc8bb71a3c2ed4cc9845e3322678c5d10b331a0c2cc4cef811601da676c6a30be933ae2328a628b3f1a442cf4c618a1e1584630867c99d333942ba4ce78a4e32b4672c56118c21a82033c03900cd2b1e2b380e102552136269884c863b0c741908ac68b1b187c03b858d0b61338e2d5807699c301dc15785ab19bf1a0c30c4cdd8ab20bda2dec6830b79336e2de86830b5516ee34785ba99b30114665484b90a213544254cd78c2a173266ac13901a508a60e882288b871a442e14cd38aca07340de46158d1e1852668c6910b51333e2ac810e999b071c1344ccb80ee161e2d385870b9a0512664c23904b5331e2e78cc58d2216d2557ccc504722aba662c25b045e2aba661c6a519831a5c3354cbf8ab232f22c5c5a10b1616dc0564cbd813a044a65dc3ab071532e61188550996f00d46354cb58ace146c14b836a8be7156408945918b2217ca659c3a30aa532c63018260995f036c1144121820a0482656c52f0ae932ae0f98204995315041188552994f15e42a74ca581b60e32651c1530039164e2c98602994314e42ba4c9f868a325a64ec6030bdb1a8c2f64c9b847a081264cc345074a325e2018c9581820db22c7c58f0c0d324e11c80c704093246293854c991f14fc1d8857d0476154a31ec68b0c793236329865f0bf9192e351864a9917163c2f8821299130ed42bd854e990f11642b6836a990b14e41084c838a560e4c19e835c9903004400c82a098ff15ec2ab4c7d8c3616fe33985be82ab1584331868b0d31054e0a981550a4931ee27881c909f5026e04d835698f3144c28f838a98ef15f42ab4c758a7a1552639c27504ee07fc2924c71877e155a637c68f0c5d31b60b0801c871f0e3c28a8388884b1094210856e85e709cc1794c6b85ba0142634c56104be1a5434b860498cf05b40b2801c98cb0fbc17684bb18c70f342b0864b18c31a8c3494c5f834231762b085e90cf61a6a62dc3ef05da0f4a62cc57318af1a1462ac6a30d41314e2bd823718a30f0c2a94c4f8a3e145423a8c4d83a611ba625c9fb072a2862624c5270a661532623c25504ae1fe23bfc77f04a61d7a622c34906960072621c1ed049a090a620c3271399) (q (ReplayFast.packedGroup 6 0x1d1c2bd8d410e22357c13187270ab219443368d1b1ac61d1268dc55d0e8e15ec68d42638ca219b42ae874704c609fc142873b0c4e356a6b1c6510cda358602c80570c9f1b6c3a1426387da193c31e855d04c61d1a6afc55d0e8e15ac1f587311a2e193c384863d0502098e64182630e39356e22c85130a9d35066a083ff0e61350669f872706da0d1468f871d0ca614dc20486ab0ae934fe1fd834706d915762ae84970e7534de25c8cea9a3f015402c833b068e0d14393871d07ab10241ea455d8aba1c2236dc4b71a7d157668f86871982189c2fb855d0abe34da313c05900ae12d42658d410e89157668f86870c9a1cc468b862719fa1574293805900a6355c33e830d04fe356c2b785830dde093436d4d5d82d208226adc05500b2146c2ac83710e4e33543884d598472082a6aac4bd0d2619a42574d518a8e089a68fcd1f0e61352e1a2836e9a3f352c6a88d550a5e347a6abc4bb0e8535566a9849d0e89354e2bf832f086935466a587090ada15ac68b86510ca619b43558d290722016402b8d510e8a13046a04d518a5e0cbc278842d09a2101c2b84d4b8a5e1bec6a58c909a9f1a0433684b09a9b147c22d8459008209d41504d4b8aba0e441cc83970e221c741ff8d47868a0db26a2c1f3040d34ae33485e48abb15746958d438e2234f61f987089a57157406686bf8d7e0fdc384455d815201540298d430aba34ac0918d4c9a57171c6768d430aba015402b8d3d0e4e01643258d2b07a5350e6a180bf1a5f34bc35f4d439a7a1c9c054852700aa016402986930d32192c2e48cd50246350a69ec52700b2014c69e8d4b1a8e1d142658cef099a1cec337866d0e121b343168d450d01352e69e873107f215646a5856f0b061bbc12a8d4d817e1afa6a5c5270d2633b469bcd370db5352620383e29a8f34f4293805900ae351c34986691a81351e247873b099e34843664d45861a095c1438d438d7e03343884d418e8634fe26984ae9a7b12d439883f90ab234e43a28d3b8afe15ba69cc4c10e1134de02a8057048d34d62c1826686170c2c3844d338cd21892643c297190d34c606086be9a5f094436d4d2d8c7a0d7a695c50d0493092436d4d298a5e3242693c4c10615349622184410039348e334869299ab0fb466a45f58bea0982690c24f0db5347e1c88c909a3b03341044d1b8ade33be25a8cee9a3307740d24d1780aa01641f583f907fe1c9c66a87109a2b0fac2b74d1383d213ea078c0f1025534462e585609a1f0ee46534ceb80b2015c6754d0d82be069a685ccfd192133be02c805709961cec3a18ceb887612c266cc5830add335619f83d299a300ec0344cbf827a2dba65dc401026132ce680804c993b02740854c6f87b2108420c4433878210b6219856b085931ae051810a988f0d341fc841307c12b1e0b781f504092b16085810f014a0f82560c56d085d2af6201856e957309dc15041b7836e01aa55ac1f304052ac62c08266955f0c543104aa9803e0b2c1818aa7809a17662ec8060953b327412f4a9b805e01a234ac6950b35168e02f86950b452a1601c8a84952b00dc0344a85836a01aa540c26d055929e604b80de94ef010415042a584ee0a9253ac3f30ac116ce2d980ac94e30c0c0304a6f837215ba45dcced0d2521b600d82a28eff0de40a2886d01a916ce2dd85b28d470d6c057469f822e0512120c24118c11a7631783288d3700e4035415582aa114a320c6410a1d1a5e2c5805e8d2b174c0a246918ac2182c130427784ee09d4292468f8af2155a345c13b19b11a0e0428cd08cf70c5419642f180b20bc233bc053117519d609a8ac4809b010c02644538a52114a031c05300c5064e02b8192820f015408342af80920aba02fc05300bd0ab602482ac8563012415840d5808a0352177c05905dd0186029806086c314ac1b0435f8a560d7a1aec52b06b919ce623877e8be31a2c2f846638d16198a333c6970d29189e34b86268bcf1a5c2f3465f8d06199a322c6830c8916de34185b68c431a3c65d45858d1e1612306c68f0c41182e306860a8bff18342ff45eb8c1a17aa2e5c60d0b95194e32f86528c83197c320463f8cbe18fa316c65f0c59172632f85c88cdb19ec336462b8cf618aa332c67b0cc9162635185888cd31a8c33446018c0219da32ec6010cb9192630086488c6f180431b46138c02184a32dc65b0ce9196633986588c8f19cc32345d38ce6174a007c691001d183e348860e8ac31a7c2b046998d3a158234ac6950ac11a4e34985608d031a6c2b0467d8d321582287c6810a1d162633e850e801f162400745858b0a003a535c095008a335251dc53f19650f8e2ac83e287cb15641f243e78ab20f9a1f0c55907c10fa62ac83e88fcf14f465347cb98de29e230fcc6f14ed17a66378a708b6331bc537458798de29aa18ec67b0bd1098e29f854e81a703841024077955231bc3f38a7501e62b043e58101150a2a540698aa7010e2ae402c8c6f14ea098c09a8045199e04542c38abd00a231ac159831d15622ad403b826f06f6187c2d8431d83a60c723f3c0d30f9632fc0808c6f150a29d455c8aa704c603b40798ccf0ace146c1b68ac1152a2a0454d8c6f14ea04d451d85190a2204542c38abd18d62ac455a8475071a0d6c234837b13c9161e04380590b0e1f9a069c1c501a52a0e00c82a694e731bc53940d38f96) (ReplayFast.packedGroup 6 0x1e5e1f687969bcf0a1c2294a5d9bce297426084bf13a129766f38a5d098a27726f3c4b7097612e44e9479787ea0fcc3cb4de587fe0db26f1c491090a126c52d4de18a8a10fc2374ddf893a121c4d1448f893e12744ce448388f6124424789a287b726742418996814b02941ed412187e204826eec44700390bbe13782fd05dd376e2bc8dd9847a15426ebc4011bab15fc6e145718ae2315c6484dd387ba04326e8c4230835373e09a80870b55373631d835c885310a4213856e9b9704f41c080d49b930bcc69f82a09b8f0d641504dc5823e01ec0304c1786020182577c19118852b865778ae1059e305a577c2c5056e2b7a166c2c3059a2bba61cc2d105b230e26e1c4cd0add370630d8cdf0b7e338c00380d49b7f10fc22d44778a3e144c1c6447388ee144c2394c19857630626dec2d715c136ee1ba841a9b730f7420c4db784e20bba6dacdaf15c136ce26584589b6307a41344daf85820b2c60b42358a8208d46c24dad899e15ba6d5c33d06b936a66508da784be369630586ac9b470ff42b74da1899e05a46b482029b3f10fc23a46198b36186c16086189b3b0ff40984d9b84da0adc15643db87b6044a27cc27b0a4913d627a856909f1194633686509b3304041224d9786920a8a6cac22f195519ae33584aa9b23095c6c84d93887e11626a0c45b08b201046a04d9189920174340862b061d02f60fb80bd0411363e149829b00392a0e0088a829b1b131c129815f03b206a26c5c3b71a7d36265688bcd05762f3a6c3c53d1b0b15f42a84d838afa0ef42a94d818cc617e26bfc45b0a42080a6bec53d0aa135ee29182048a1f143c31f835c96970fcc6854b47899615ba57dcb4b168e046457d4d679ace15826bcc3b306d535de2b681bc9aeb150c1c64d7387fe0e7c6a34d0b9a1619f26b8c2ed079935be06882129adb13340de4d6b8cda17ea6b2c1911a47348c2564d4399ca15ca0adc24f02b52d26290820896332c645a44b4d8a66359258ccd43169a047458c4c8b99161a9a5a4cb491721359e2ff8cf49acb084c64885910d1935861768c2e9abf14fc2a94d2d9a5a19f26abcd6706b92d265a4811f1629350e08b811915f934f601d806a82b712f40c8869319da090a0acc15902b614922d7c0570b5d06ae0d5806a9a7314d42b94d31892a123c4d044838906122423e899a8d431a843424c9588020e7c1a28c9488a710ec2294d2f8a4e348662482530a9932ce12981dd18d11b5665982ac8c931b541e74217873a19242ce420f841e142410b4d1f803e0bfc03046018c02178a351c02b0d4516d6167835b009a16d405740a38146044a2d5c0450b55346e020801c9a2f1114677c5450a491d1e1908465055d1d1604e80de8d57194c35586510cda134c25585050ae11d0e6248c570ae91cee217843107820cd2398c3c318fd1c9e1e18401085d1c7611e8cfa8e2315f411d85568e130ffc2b746cd87fe0daa314c5790aa115761a683e286170264085426389a615ca124c55d0e8e3594124830b0ca61b3413187311a2e354c384430b8492194c316862900b2014c36687311a2e10d4192830a8e1334e43a246bf8a2e326a124c2491aae1c22124c6290e221a642fe82488c5318a435f42498e22015402b850304911c4669786298e3a18a4337871119de1d12388c6290cde3582314c71d096a1cc420086cd0c521c9c02a805900a618b43298cd50e22347c1b5870904fe0fbc186471d8e6210042ae87470af61b346b746fb86d61bbe28f84588d9b15743a383c30e6118a605f86288c9f0d1c1b546298e6218a42ae87470c9e350a314c3fd0ab215743a386290e8a15e42b784b5099a132c67786cd0e7619b469085290d0118a61fe85591ad61cc431484b50aba1d1c02c805300ae1d0c36d866d0c9e1c4429586810e12348418686cd050e133c39d464f876a34fa314c05900ae1894334864e8c4f093412342638aba1d1c6b287310aba1d1c13186cd0c4e094c377830984760aa613481c704cd098e37d8d5f05520c2439d84cf0ade098c28d836b0e210c2637d8d5f00b2014c68d856f096a133438487450e860a0c18446278df6357c154855d0e8e189c39d8529098e18a43888d3d050a34c46b3871c8c530dac68f8651063a18a2698c55d047a1d1a313c55d0e8e153c37d8d5f055214542888d310ade0dac31387110cda14ac69e86809abf0ffc6af87109a6313243844d1b8aba35b43a342639abe15743a3857b04c61c9c2ac856e84c7015402c826319a933ae2bc856e8e3b320c2a9853f0e3918a6263805300ae3432154c2a90e1218a468d83f71a610c261938ceb1a660c2268dc7090c52355c13f805900a60c3431286691a360a5439d8ceb0e8535ae6b5856e9a3709fc38482a90c520da401f82a31a3615743a38d6b1adf15bc6b6c5110a9d35ae2ae87471acb15ec39846298e120aa401f827f0df60164029871105420fcc13986291aae0c32314c05500b218a4312863d0c96320c66a871d0e4e311c3984d1b80b2014c25a86271a660c32154cd1b0e610a7e14f80150551350613982a09a371bec6a087111abe15743a3805500b215ec68d8cd50e4e15646b2856e9ad3148422f4d678c7e1a626b2c6fb1a821c446af805900aa346c66a87271a7a15743a3857b00a612d43848281061a18a431e8c830e3a358e209842e9ab715ec2b74d1b8aba))) (q (ReplayFast.packedGroup 6 0x75427945e999e617a2778c4a9032533de67b80769ddf094c6854eed865a02b466286309da3036c65781d11aa13ad676880391d6a01aa768ced10996117c2908e809dd709341304ee9849a33d2773c24f19e93ad675a852102d23a02579c2b915e53b161fe8ec49d6b132c7688eb49d8b0d5408482f507cd3a7617a8ec494233a7450889f29dcb0ccc27d4edf98ce3b5c76f4ee38a8a07ec2924ee182d236fa76fc0b904093b76010804c9b7b13240d442bf857e36f2768ced11a793b6e22d85210882110c1048ed98172007276bc1f503ee00726c1c5271b0507ee0fc81fb00393b460b48ed098b314bc62c45718a5e15c2449c24d0aea224c1234ed180763b4476ac29501823b4e05e820903ea0072768c03b09963b3e150844108b53b36066820a9a77100469d4caf8a8e32ba765c0bf04153b264a389210732242a4f6c23d0415278e4f1840913d9169e02485a69d6f17c43534d5b8802356a754c52f1d512b5e75b8bc503062b5a763cddf1342122c4d44ec587fa0f82761c1ed02e63212760c1e11b513afe0b98a4e9d7b0c9c6934ebb86aa0f8a75cc4c107e631a275bc18103162b425a5c527072a2d2a75ac16908bd3ace15382e693cf279c1cc839512fd279e4b9839713cd247e4828397123d3ac662a8d4e9d5f150c238447f88fe299a74fc2871d3d3ab61e08d529d570e9c6a94e779cee1a4a754c5370a72225a753cd2b03493a9629e8ea38af60efc2a74ea19d420fb41f789b49d4327cc1f989c29d3f0a144b44e9d867e0d044f549c593ea0fcc4e2494199f6250274dc43d09593a662c081e704d1316e1f78c5a9d2f150c2928ddd888a377274ace4b00393a4e28683ce8d4314bc3504e6984a639a2748c5e70c093a3e26384b910a51fde3fb832893a314a44e84d5789a6355a746c5ad0cb21042745c53706821024324c6490ae93a261f78e12994f0f146534e878af232e62a08cb8875b0eb42aa4e8581820ef41b64e27887612b2426c4d71099194632884aa93a3274433e48459c4e2112741c15f0fe13a0605f820898b331646484e7f83c21fb273eccfb128939ee054820899f708e467d4e79846232aa73bc64b079d39d6064816d041139ce1e287109ce3134c6a74e6f846e1552736c29b08b939ae1f989ca9cd307646d44e678ad209a2732c2811905398e21f8e189cc304040954e5f887e1172705c5311c1513a617f84e89cb7132c6df49b189961182411ce331cb5203e40784c90976208a407c9b1097a203a72ec01300360a8272dc9af07de27b2677c43f19dd20fe41f84bb097a204a41fc9c9099220fa685c1d904bd25e6443839910f10e4e68589790725342e4f189fd072e25b24bcc395073225e21c9c9950726286a663c5271a1502be0578cc70289316e349864b18b5396613982f48f8b1f1425d84bd096e206a520ca41097a20da40cc819097a12dc42a4e579cae12ec25e881c9caf214c26489de9cab100c06083bb06e5394e2658cea9b4f369c2b94e5189a612ac282857293bb0f1463a485184f6116240cca690986214a3e2c7c513ba132442847c58982130c40c475d8f8a131c3ae4e4f838a13ca726ca3307de2732725c545088e1492724ca3307e21f0a723c409142539161fd834706d634fc139803f0545390e2658d929c8312e425e87589c7f1f0c1fb89cc9c7b0eec1b64e3b938a0fdc3de4e2b83b231a2661c4d71c56330c69c4e119c220e1a71cc4c70ccd38de19f8a11867a284230ec65b0c3911362268c609c6b0cfc3314e3387da0fcc4de4e31865e10ca2abc3c50aad13e61f9825309f136461f986809aaf369c6a746638a56355a27cc287097614ac34c867d1b2218b4331830d033a340a13cc27909f138be23981c509e938b61ca8a129c4f12e47134e2b887a135c2554e29865e13c24e8c6631a05211642284c7098a2062422c84509922742713c4bd09762052712cc5d034d388e71187a307ee26ba711c3f307ea1e62710c03900d1387e3d483f7136938760eb81ba9c3712ec25c89d49c33150c2374e1785c600d41744b3d872a1eb229ac52f0a6a296a597cb3d09ce2cba70ac1050f19384e29b840919d1384628f846e9a9f14e42b9450b991a3352258c50b09fe1404258865107a5142e3498d4f0c96142a707c3510039383628f8513070d382e1ca8d0a9c1310fc703c53d08dd381626984d71499380e1a885248efb125c3be4e01881228526ffc4b9128129e653c80fc8d431a8464844b3887a135c2594dfd8db6134c33686a90ae517d62fa8c489bf705ac22f4df989aa34e26f3c5291b21371644985729b2312e421d8d4e9b0714bc6854d7987ee36423a1c5390e85168e03d85a28eff04dc3bf4619810a1862698c0810289340e25c8de6824309440904c39858e30e2355c4b70d5532fe23e8d3094e301fc53843d586820f525feccbf17f931c62bf8d02955301fc554467b811219ea178c31905e119de00f867695270ffc6bc42ef86220bba547c0271b892a262c08db088a712e4229423f847e360a543c57b18e111e602a8a8f00ae2a240e58a87039e2a4c28c851108f137de05f8d949beb00bc028450b8a160f4a6f9c01b05e911e6236847904911be61d9842a8def0efc1da86f9050e1bda6f8cc5d034937be1d0836a9bdb179c0d24deb875e0e3a2d3c5a70002002436a4de9829e05e253cca7901fd) (q (ReplayFast.packedGroup 6 0xe547e7435d8a8a144c1ae8497113e1f5c14b8db3093a228a7e8c40306da0b6c672435d8a8a150c4478513110e0e5469486870c760d7444147d790f224bc24d88a286bb0cf41ca852707e60d7413f8287113e116425a84cf1c161f5c127885a9f9f0cf414383f306b93f3628b8cfa9f9702e409540cf82ce033c10442258a42144c1124cbf810e338a557c56b0261120e0448aae87b70f6c65f848313513f260a78d1a9f8f07f468d4f9184e23e427e2c1c508e53f061898135057a0dec7e080091f653f0615e8fc09f870f7420a4fc1826a0dec6e04fb9858e1d1a57ec3dd08392be61ee82fa95ef3ee457b8afd03022be257ec1c715f93efe040804c9b833704156435786ae10d27dec63706513eee15a8a808b2709342c943578ada13ea050c21f0a4a09dc0508c4506ad346e13b8d1a8117022c273832c8c03064c30084da9f73074457e4afb836a34f2354c6a915f535460fd8d509f6f09b43a34fb586260af41964fb38b563704566c00d055905f67d9818302fa2b327d9cbbb03122b427d8c3d9021d3ebe0be8183159d3eb612a824d0ed93eae12982550ea93ea601a805098b712ec62d4fa78a4e31a26a2c22f1a892d2e2988b4a9f4b1004756435f867a0e541af47098afe1c226a9c3b31aa51bbe14b86ef15253e8e1d98de48ca30d147a943cd85da12ec32883cc875b08f41d64fa1878a3e7e29e823d0aa93e762ac8f9b87f215ba646cc8d07a53e6628b852108dd32ce2618cb29f2f06442c94f95885213ea42ec27110b92f265e4846918010f9e1fc83e69f2704640a2485d809201fc42e4f9199be0aba1f4c34d07d13e3e28b82029f1b133467541c189760fdc33341bf837e070c0e04f8b87ee1dc26fdc4cf053a37ea7c4c3a7082610aa7c3c6150c8534066808f409f0b167c54746d5810a1b527c1c4dd09e53e066fa80f69eff14e41288d429c9f074c7274f7d8132374a70ec24d1886097c0c78e1c9ef70934634415782ae080a783c24f1e0d21b6009886c9ef307d41014ee1899e3b822d6c4cf08b5020e02180830b5932962a38ca4815f023409a80ae9bdf00bc0354d7199ee09cc03b4b8f83da090a589c3411ae11aa63548b8f16253396201837097cb0d146f746a9823e2c4a255c4b70d5219b42558e5109fe3392354c6a90d0213f42b945938b26310a5dfcbbf030e05f45e24bbf977e06045dd4be18a560fd43334b17962e2f842328be4962f11a42338c3c96272c5c08b8b12971f04745c74f779eee122c24b849d14b13dde7bb8a61090e296a7bbc4810926299a7bac49914c13dce10082688047008c0264f71803e017a7b7c09501a93db604a81069ed70f741794f69876e10ba722ce4507cd2c3e00f804c85470044151461380ae015458742a380320a8a2d2c6130b493d9e26784589ec315ec21a4f5d8112051240dc2bd0651187613d83e71cb2117210ac61d09b5011e02280470429205e26681ba875b14fc1d648159dae3d8400e46f987fe0cbc2bf86f88fdf205c7ae87ef103a125c24e84a1102a206c3fe8e5b1c8605940b68f658526363c7b1ced71ec302d410247ef9eba205c29e8d870aa21fbc2bc881b03d6124c0f0881517e210fc7afc1d108e93d767ae881b093a08f440e4f5d847a207424b84a1102a1ff426588131eb70cbc2bf8c7a902f205c245848d090e20743fe881b1eb308f42abc5790aad3d5e22284749eab07cc7684f53818e0eec1b7427b8a3e0f9c13d82f49ea315641fe8cea84c309541304f4f819a34fa32bc411020e170c32b4f4d86a20e327a5c3f11e9309443334f47845a2ad277ec0411df93b461178ed0879f32341e74f2f872a3cbc6944c8b8a72322c6504f4594be13144ef4f1b8042023c08b8081020e3c6c0264d9b863e366a7a1c31306f6366a7a0c31904e20ab2553c2cf06022a9a79fc1371a613cf604e8dd28b6b00842da4f3b85c23ce621183329b3301a400a82fa870707b46cc4343811a0d0c1c14e3d8806030471e41438102050c678804c9e6f0a5c6d94f3587022f5a799c1ed04213cc6266858103d213ca797c6870c7636aa796c4cb052e364a30cc3130c313a162018e849c4f12e471347278af61c9a781c3f91e053aee1fe8eba9e23133c788464f87f6193a629c54118a53cae2c182a88d1701543454dc1808a370277bc1351ded1b561658025009919d630c82c10b7e19d400680030da938e62948e389e5307846344e6587e63992793c0c71e453c9601f82a09e470edc6f24af395e629a426089de95e712dc25d89e095e330e45798af09e43145428b80a69e3f110414a84589d9f3b3c2304e3587da38d2487c90f09ae244278ec5210a26089a78dc5c30b2d3c6619f83609e2f101c2174f1592da0fcc4af4f138a8a11d24bcc97911493b5614e8ed49e23110c0b1845a9e1f3b1400e4f0d85ee01da785c34f04f93c260f281c09dbf05b476f4d1783e6345a783c19103413c16245890e923f247c1ca8399120d3c0e209855c9e0303046c54eff852a0d241b84e038a86380a75ac9fd07e62732497c0bf1d6a24bc0984ebb82123aea497c92f080215ac2658ee49807010422c4be38916263a497c401066615ac265892e95eb132c22d4a71805229c20a8c151032905fe5f18af502fe300a77ec27300393bee11c8eca9df305cc4fb4ef7811a035277ac1e903813bce0b4806a99e7) (ReplayFast.packedGroup 6 0x125c5154bb5996e07445da4b85a0020b7c65b81cb038a07440e98b85011a2fe2619c94d092e25625fccb8517f2309c6198beb186204d4043832100ae0dec2d5500181ce32ac1028de91fff074c7cc4baf845e03e21b1c3f90af6358a04dc36301352e466258a548327052c0c94b5996b204e409a8b9096b32d640998b6093972ebc4e54eaf86aa029a63ccc791d5d22861bc8f6e911f21e445082ab111d315e6248c571a9d200e1cc8802903f0e5c1cc881e9c3f387c1fa83f30f393ff60198ac69b3b09446744697804e01f40cc808f023a1a5a094cd9d02513fee094813107fa044a7fcc115153530761638c1c9b3b367465e4ff780ae338a7fac56908692ca602b80531651336e6db8cdb1e813f8e2678fe31e22363a7f9c0a506163ec41b64e8f9d1e212425e8a5e9fe313043494fef8a5212fc7a44a9d953a3b0a7f6ca07097626ca7f5c18711353fa604385dc9fcf122c3c74fe58c0a07c27f1c4591a4a05ac23043cf87ea041419f83ce9aa335442e843cf879e33d23a9c10507e21d4a114c1fb045135462de8f6e8453151c1148d508d9b0d143664fe1814e37725dcc69319d233b42848e4a975f0fdc3e04bad975e2eb42728bb8975f139c2718bae8ef724841fa877a9fbf12940c94dff9bfe25122aec34d0aba32741c44c8b83da322a7eec09f01bd3f6e24b897a818b02dc062801c9f2704cc7c94fd98a86296278dc1331e3539b60128e6c9f8302247e04fb581123ed2783c4bd1e0d2c4e1f78b128107015c0414db7863236da7e9c3bb1fa538ce11b8e329f770c4c7dd4d218a8634827dbc03315212c3e03c8b0e902f07a440b4f578a863d5a6cdc3771b353bd62668ef48c27014c309450f8a56143a784c4cd1e11274626289d09ca312dc7284e4b849a09120fcc1f91c95328e01e8ca29f2701ec7c94f6f82723dba7b8c1991ee136d615c8fb6947736d460e40cb819602ec6ee43a3818e126a071c3a301c628ea55ec4cd15793f5629e8e0903a6367a7e9c0c505320dba626c43f189a367a696c52b1a5934d629b889b1b4a15d2666cccd1a690dae148836a9f9f0edc64b4e7787e2041473b4f2f880210d2708c5431c210e1e2a18345070d196e12a8f2889b7196c26d495187e63cba426c435196e03da26ac84b09a613540ee8950909721344254fcd9f9a299c26b8a689f9b134c26a8a6498bb08bc40a80c3195506a612b805d07ee31740d445dd80ae17727d7ce59188d129e1f784a69f2f08a41134f8784622ad27b3c2030a2e154a071c3451a8e038c1c6467f817e03fa2d2c1ed0cfd0cae189832a851700a414585a500c13a6e26b8e9a9d2b0ec46af447180921632112c22508e13a4e1f98ce88ceb0c4c33a476b826a05123a9ccad0d4a17dc3268e9304891d463b58753049a1d423b5c253049e1daa05cc0c901723772039c39b0c86191430a85d1055a01d403981449cfb0c7c1bb82ad1f0e0e6a059c35b016539b61678f3f19e23efa2dac08f0b6904be01e8039025d36c62bf82391b61090e2568d6b0485345e0f98d171d2934466928f668243094468881209bc705a47694d6981320432207c1690ada103c6b4820899ef3b5c67b852494b30ebc1c6448989921314419447f9386132441c43db87b6378c23f84950912296223fcde314c211246f1847e8b1b3edc190858c977b09446634ad59f5e2b540c48bbc9c670f142a085549a2716042668d129c4b3b5c1044e0b969211726a4c43f1cd9081e0f9822f0186081a50bc0db075625040ba8caf142e0d3c1c64caf845e2ad250bc22f195e285a690c44508dd32be01e803301f5285e00e80b51b2925060f9822f195d1e2612a824d0edd1aae1fa8788894f0bb435583d089370e946a3440f852a0a741b4c3691da50e0e0fb80b91ab90d7612b84c900ba0fdc712424b899e117a078c24b06ba150c28b8515081e236c20184a71a521a1c2fb80cd040a0db47e7838301e1103e2078515049638f4463849b11471254474449b8a2a092c71e88c7125e126c477440f84960d7428a88a3192e0e4469486a108120454296851719f6103c49a48a38496228c1c88f4e91470d740f6852d1a52316434284d10bda08440b88472894f0e4464b424b86ba150c28b8515092e285c69083fd1282092c46a8d49094e3284356860b1dc2228c41044a783da14b428a840706f20f8c10981010bde17dc77384a69a9334a434385f71a92129e770882084970d7450b83951a521a1462a8ca1080e34841fe851507c6040450b83951a521a3430585170a860d7424b894104963b843f18cfb1dde22da125c39518b234a434385f7067a149c296851703da33d433f824b049a129c73e494187fa27d44748e2d1a521a8434384070bee0f8c0808cf5049a2502690ca17092e150c69089f5145a38b420486a09a433b8450b835d1f9a348441884090e8534862a1835d1f9a3e5c50b8e330a4e144c797827f08b212d46908e0b049e3f4a7e6ca1706ba150c1ca8f979faa2082207c68518aa3284207868d0c1617b434385f703da093444d8cf51dd63f645a681df0d15285e2a18a171f9a24a41ae8fdb1052094c0ec8f9711b53f6e2a184971dc2284a7ecc21306f232827e7c24d1f9d3f5e0c881ed049e090a7eac51713c633ec73489209a933b9c0808d490d413f4e28b8cfb116d3f3e67d8928914733ec77789208faf)))) (q (q (ReplayFast.packedGroup 6 0x1076019809f016a0014068841d0a8a108432f44ab820a3a2a210cddd1ebd1076019809f029e086406380ed0d2e0014068804b07ce0b8c19b8b85038a074413281d302e2136a0c6c09f029e086406380ed0d2e001406880330096364c2b481c504d21a9c1f381d31c860b8c19b8b8503a205c40c6842108390c5e26984aa831b2e14171833703a20c5c0c646a7800a034432f81d51bc11a5e077809e89ab135442581d9126102ce1ca8a22813f027c05945d783b2078442a458f8a5214ac500458d80ae014c02c8b2a84fb1334638422787660ffc1b940f3988a0dc204fc84d029e08640e8800501a200cc0ae80f3047208f41f38433044e09f4721832f0836163404f84971425163675a809f13d623844dd8933144228a412689d084fb00cc0a78219109a08bc219800501a20f9c0e981d1038a08f411c80f302e2012c13e84db831a0c5c210cea90842027c20385750d4e17c426d88bf1e6621ba26dc1e111623ccc4804421813e101c2ba86a10d4e0dec1ca85f1185a139444588d703da321218bcbfb06f62fda0c6c15d02e20c5c7548421031a12742eb889711c217b479944219262237c44d858f03190c5e20e831717f110766c981690ad215b439d8407176e0c5e0f0849d126509f619b82278432213407982e2813f027c1c083791851027e615837b186900160a78033000a038407384db040a027c0f9881503a6348406f400583a200140768b7a800b0014059cd951bd101f6501848b14150016019814f043207440e581c503a6118c159800501da02d405f830b003a2d641358a9500fa02cc20e8b668167184c5be831712362dca002c14f0432074432f869705c6071401984330396074c231858d056609f45b08005084202cc18b8b8a81672dd45b88b3f044e00ac30b8cc51ff202ca18bc08717022dfc18b8b6a884304dc5c38b8b16fe2dbc5a084e506b6222c64588d6800b001438a8b8717162dfc5b78b41160a31bc272835b023e04c43d340059716108403e841d1702001448d826d16e1108602b8053160100161908049123632fc002800d04da16dc5838b43023e02b220ecb5d16ca2d8c18bc05708e109f60a782190d2e074462781d31f320b8c0e281cb08c616341598033062e2d64053801d04d609f419b885d084204ac54d86131702107448d807d92762d7c03e8afe883b10745bc493b810e01ec581491b80920c84670485d843221747db8d930ad22b0242ec35315360bdc6bb83e28d2f03bc079884c8b1b16341708696909b3ffc1024697838a074c27a458d829e00cc2c683e71eaa37a22c6c1d1038a074c2c6465f8a8a197a2c6c219109a390c34b8033152213340a7832f056610cc0e58c4f037a2a6c20d80bf16c2163474e826b17122e045c38b7f16820d6c73e484d843200cc0e28de9039607441178df71e3a1ec654d8db31ada2a422c6cb8b0e2a16345b54715826e2e222c6cb8100ae012438a8b77171a021c2c6471593c62e1c5bf835b16811a5e10c82e28cbf07cc54544db9bd2128e0708d9488933fd40de43558ab20d52219cc451ea510765a28b0916b61a5c5b643558a4a0cb61aa832c87cf3f641a78e0e86a71004095432d86a6007218bc51f1fc1089e5bc8b731b6a2dc210cc14f043237a47198cb703a6071427a8f771b1e254405a82df175d086610c83170a8a25446ca81ff045e075411343178a8a053c23782f1888a317210cc033029e074c10c8efd1bba381c17842198432074c4a8844885e3053c0e98219039607444a881c505e2074465b8b5701da303a178c033196e13d416f8c4f1aea118c224801d04d60a4418b82b3180e136c5c8843307ce107408583c9022a0bc45d58089065a18cc31a8cdf0ba60abc7ae813516e50bc618b808b0c6618c431a8cdf0c46174c1578bb105e204d47ae44499f32313c16f80b5014e112454142f197162e045b582f11705112671e8d3f021d08664a882df029e313c0e981d1038a072c23182b302e2363c72c8c75043230dc27184da8433396418b845508de14b470482970526112465b84f505be35d4231827f0566086438a87b115362134216840710ba2ffc273808b0c66197c2518527072a1e9c44589b31fda235c1fb8f7e90bb138c42e808b0c66197c2518527072a1e9c4d98fed11ae0fdc6ce485d97da2d7a426c31709ea106c5c884e709c630145fe8b2f1802016442e47b19d8a10742168bad17211c566ba87151d8a107421680f114351c5627a871509ce138c5ff47159722289c4dc89e914561ec425d852b07e60f6448d858308660f9c7d8843487b3095434842199cb20c5c704829708ae0a4c2248cb709ea0b7c6ba846305662ed45c8843307ce101c20e80991d8a0f6454d884d1276160c10c81bd0e2a2eda18bc313062d1c56044832d0c6618bc32f84a3072a1c5c3d38715027e188249dc089008a3f0409a8b2912760c5e18b831118792fb61bd8bb0976f24c444a8e691059136e5db8c37170e0c5c0448045026a2fb461d8bef0b5e12a426d4bed826a01140448c2f17da3e447fb4c07975a139c2718bb5180d31d605a8b56976b139c2718b791f8230024a8c0e120010f9e21983e70839086613f8455052e3864237852d123622fc437895912ae07b41318eb70431246e24e8931123625444924b8598ea38cc6f44b57996e2e140e88b56970b2e145da4bf9943e) (q (ReplayFast.packedGroup 6 0x112c25c8193082219742f1444f84a225bc5358be10ab20fe425a8cd8882734a4343878d0eda31642688f310f0a136c3aa850f1c71090602380d110f603cc3b1887307ea14bc42b82410ec621cc54588570a4e0e54209887710e20cfc0828c5b10f9011e068810b008e2c0422785330fae149c2fa83910b5e0e4424b83ff0afe1e3421784071fe61d4c4c383471c8916be1ff857f0fae23243b6842f080e16bc46045f58d4204e620381388bc30ffc7b4444f8fae21ec3b18879089e0e4429785270afe0ffc2178871080e16be26283f719d1113e350840710f204e61db857f07fe10ba023c0d10216011c5818b0107221f5c09c849703da25bc486839512f6066c67a85f90bee17c47f2419b82023c0c53541398fae232446188b30eda0fd4594811b8afe149c3338c6919ce1a940eb84071a9e10bc268856d09e5011e06887d7089e14cc2d78c910d0e1a1434685f70c7617b430586a118b20c8c46381ed19ea2e3c5a680470422015409c80950296066c2f085f50d16097c08b811b1b9e0d7c4b645e18a66324434385270eee1dec4828bbd1c72112c7ef8d051edd16be22785330fae34a43508c590d0e1a1419185f70bda2cbc0f68cf5171e2d3402382110272052c0cd8b330bea1a2c0a0811b0b5e2ef471c85e11fbd2cce08085270eee241408283f51212112c7818906833734a4346860b0d423164191868712de1e344868be10bea097c252819b02821772597c7d71192230c3b68be116531314460444f90f6215c3b188730a5e0fd4120c44f17790346085824101a20e44582c0bf047235645448ffd01fd03460858241160a12540f68b4d01a22c2605f82391ab22a247fe80f4960b2c1443c4b07849e38e2582cac104812c0e24b887a84830904580c49713192bfe262895e84831254085825b04822c0457f468b83da31243a1868b18ad2c06200857f0fbe370c2ac8f0c95ff10042bf80bf0256040467a85f90bfe33f43568d29195a0e4478b4241821621ec43c8857048213e62bf80a48483090443c444f898a21c2120c87310c60934293887d097209042ac8dd70faa21c427c83f305d6311c2274241897221cc2938877048221c2565c23f1329284e1db8a12958f04141f88d6692f325dc48d8e348abb0fcc4b44413872225e443a83f908261572345c5f50d0e1a341918b4d0bee182c67a825f010e1a2a560c2391e552a2e42b82510ec529ae70a89868a97152c5358784950714e43338ce90bde1a942038211042615cc0b880d109a231e23c3c7870f0929ae1fa83f112d5284e2008cbb025637d465e80f682b305640ca49e987de257a4f1c1d90351268e11789a29373122c4cb49a3818e32aa38ac78b07ee257a1a4c3710e2a0d2c1a4816718d91f5e7d687d71165266e2018130927706442c947df927622cc12987de814b100c7e780c1076e10bc052812a8f0f1e541ca878692a33eac3bb82570fd91f5e12682510eed143e1fa83f30f05113e33e86930c7a33b42278903122a1f5c483444f889e0644621888110e21f5c43a444f92ca269c3eb897e889b0fd43c5444b8a620cf40f6844d0896113c28746ab87863d822a5c3ed0d55090621d82ed067e0a1c1f9824d0cc6316c6f3854b048124ee127824d0fd9246e4bb8e9f1339228e1438904912f032476c485d8afe38a2426c169099e35fa425c58304d11c5638a82089053033468e852319c91ec60668d1d0a460db23d6c581168d1dc61288e76879f09441e7475b8412148c6f2473b86260ab238ac52306e11a5e1dd8c970a463472226c44d0cc5123e5e5818315b9108609b814486cb03346bd8ce4847f031c6c541e387fe354a079c1e3192607dc2918421018e356411c80f306e2010400e8eff158d03ce0f1848f07760e4464980f30a2e08fc290856d07d6100c1b2845909aa211434b8d830d4f1a9c52d86fb8932268a353c48d0902267234bc24f04a21d84245875a83c7324c0638d5902d2123c1dd8517047e078c798810a83c708e40f181d504c9135629085171ffe11d2247c0c71ab2324c291836f008208e40fb8517047e1084247801d052a1354085465f80822b1a26dc24f04a21d5226ac041151205ba079c2391e5603ca24ac497119103ce21080f3018e356411c8c930a4607dc020801d052a23a424788c70a2e08fc24a88f081e708e464985230a2e08fc478848f118e03cc6d088a281e708e40638d591926148c24788c709aa03cc0fb856d003a2b2c78f88e889ab05b40b380410072234447487e319ca0a0c3b8805d1665123e7e98815052210ca210c1f519250ee614b83b90a9e15a42b586fa86e7100c1b9441d8a2614541dc8c86843f20a41ca8820843300c402841d18f6610243d6418d840e01420a7c15f0bd63c1a085c10b092e123c250899a8217042c7ba89a88217124c24740058066001402840a1843e036c1aa80a0813f3ecc0048dc080fb0f7408940058432053c0c681d1000a027c6f480ed016a02fc0858033003a09ac0ff8ed1018e071410681d303961a5c5c282b31536184c20e8c1501a22d6403e8bf308422ea203ecfcd04ca1354272807d072a3042210c04506421d1c232861b19be246c2df8cbf00f629ac588441d82d23dda10cc09f043206346f480ed000a03440e88f1d017e072c0e280330f610636019818d15221074266809f017e072c0e28a9b0379) (ReplayFast.packedGroup 6 0x396c2c08165100a390c0208f5710f308e440a4877808e132c2c08843900a11342394805838a3e0a3eec391072a21d440087dd12b91fbe1be8cc68fbb094c1f9811a808f02842a484a1008d1d662458a028ce700e401e81308bd307647d34571893a122c4a94233891608cc53184bb13b110d62678cd8846712dc26089d68387271c1f989f682ef39ac4fd40a1934602840bb8435038632bc6fb81691eaa15c425a8233093a122c501867314462d2c4ec457182ee070c657816d02ca02841b887d700323172278c49d094226944668191101508ce2b48233199910d60bb80a1086910ce14b80db02ca05b421940db88ba382c22080da886b1274218c48b14990dc625085491bbe122c4d040fb81f632ba0bbc0d7038505d624e891281af15140bb8d9e8143070c26580d71eb6028206bc0a10386132c06b83ff1e3e08ac0ba8f11018a378a1afc0c51e4505d6050857f0386132c0ba84f109a2035c1ff8431086a101c1c885708457004414e835f06ad05d605081c3125e0c9426580d71e3e0ffc0ba822b04fe116428f8443018a0dc2115c5270455178e245896286bf3c7c22c851f0a32144c1af417589963c7c2a28e431cb610fc0208cb708ea37840ba84ef188a178c2f48cf68383199c0e084bd0fdd035e06b81c302d2035c0e184cb0437118422d8ecf0a4200fc6ae40d78386086c2208db304fe132c050857f125e035c2938c7b064a08ae250848b100e258c6bc878e8437070c3ac821b1e4a11546a2421b838602843ac822b043626c2115c4cb0afe393c28985210456071c67940d78a8a390c72d804101ae006413a82731b3e345c002820780ee071c2f440d7887e1d6205dc0bb19c902860e180a1099608bc103816d02ca035c7b28db2840f08bc22d820701ad1f5e6c78d2508b11f2e14b8e5485e30bc41f9848b138d1ef6178839509162852178c48b13ed035e17880d71a491e8e494839512411e1659e87a28eef34a46c186871b9a203a3acc4cb1b6629dc22d40a181421d562508be28ea338840de42f18a420bc21c6c0f3078d0d5e230845b053a3492182c09704110bc62898f96845b12843c2421b81ae319a07dc16518b9036e22180c4814315240e1892f0996390c72d80db008210fc2a280a11e3e11d40fd81750bc6007462280c5199e2b0a050c041087e151472e82a11a9a0f1c1c98d9f000a1f2c6778c730142086c07d40db8a8a036c1168345074a0e32116c1c31c86396c02082a102ee3d5a0fcc25304aa1d620e1c1f90eee0bc437f83c1065e070c268822d0a5e125c245894911e609342b986ad0c160d5a0e1c2f10dfe08b40fc8777065e217427a84b5099a070c0eb8527038e125c3aa848b129223cc52b88431136093463481910c0a2fac2f383050349143e3a8850f04a2095c3ee478d803600540b7422d83f208b474c47839c8e28b23bbc2f10e87125c3a147558916273a3a9c4971c751d0e2458a468dff125c25089b88d9b16040f38f828d1714942b3836c8c03125c3de45f5820a316a065c51f01963f422f1cc451dc50bc60fc84dd05e1177e2ef849713e9177e24b8e2c8b4b16946ee45af807e08222d2c167041200dc784455d84a61f8a178c54508e611bc0ba82f08a97111c28f8445018a0db2287c2550ea113862bf856d084e13c224ac545142d0d5e2bf825f03ae0d5a209c56d0ad613ca1afcca306e107e624b85491eee15240fc810b01b63f6428f81771e2507e62a481f91eed089626481a883f307e4119822483f31524085849d129a287c6fb87c708260d7c0fc8a370812125447b435f8f8e27fc1ca83f51a521a1c31d835f09b702a46ca426583b2226a112c25902ee0894132449584aa1d4a0fcc55907820d1c6c5864f03f20a44062447d87ea0fb43da42258a8a071c0e48224889f0424757444d89a23162225c4c303ba3dea209c49d14910d3e12a8be086470d3c74b42418f1e095c40341938eaa0fdc3fe40a5808e26545608047132a011c4ce810b0afe090448a88cf049a14a4440853903260e440528795158e262c1fc819b07ea0c8a052c57f119e245412688810a7210040cd855d014a25da0cdcf1719d1064e023899d04822454467824d0a52220437f870103261e54563819b13160c8e5658976848313144b4419b87ea09342948539158e0f647bf867d19d204fc0a083230c7a3a3474f8daa8327042c2bf8047122a233c44089a7014a267425c824d03da14a44bb8979131615646eb880d12d20fcc0ad40d1880e040a023c04701e60342081c3ff020505c61cf86cc82070e7c21740d18482042c02380d10206064c24a819b131a0df40f685330a4e104c2f786a5042211f42b98171131e1344239441395fe3d220cdc193092a125c128852712de0fd41ca897b033633d44b085ff0ac213246d8880483270e4429387850f1a1db43c3878b03da1e0c28784c508fa1e3c5418db109b5040e1208533008e034408584e11a521a1c34285f70bda104c24a81ed0e86094462c8b4d042233d45c78103089626340c9837d889a25b20c9c14b064604f42998527177a2c1c25c81930c02177c21c85bd0b4a0df406a444b9a521a1c2fb8251171e33d4082810103da1a142f68533042205c43a18c5906462d3409e84070a4e113c22583f907c60cec28a851f0b4a11d421c843b133d112e12885330a4e152c4b58bbd160e))) (q (ReplayFast.packedGroup 6 0x13741c4832f01e20ebc222cd211d6503c620d84451d763774078846e888b1a8424b8782873313547404389800a11ca0d4c44d0722177c2a181a8817702e4023822b0172011c05d81c183ca09f205dc743038202e417885df0172133405d81d718b2134423981cb02e902ee30080bb04a209543cf42f184722a2205dc5df0a5e3244346860b0176097c6ff87b0838302e402381c104573f8c0b48413016a08220e0c047017213340e08f5b0e85070626a8c4f1fb2036426e85a51c3102ee12f877a8173011c0e083990172132c2018f37052e08ac28f80bb1a4902e61cc84cb008e3d6c1cc81c1099602e402380bf05e2104c73a8cfb041205943eb8445107e1ef41a880d90712122c4a1824d11d50e263de839119ce101c1c4444583820e6402384131cea132c05f820902ca1f5c00c8ec50172122c22286a101b2101c6f544458d42380451744138a4207d40fb83e59b1e36ca1ccc0b90382011c7d2874283830704023857f065e3ab42b68c7a83830e6402381c11e6e0a5c28f8f5287330e6405c850f0a4e388c41f86670c0a122c4a18eef10790e6602381c10472132c6bf816d02ca0e643eb41c181721d0a08dcc6b0616081205cc04702363e9408d80b903820e44066834d86e634f44cd421f849e22da0e0c0b90236011c066852f07ca3244346860b0d0a315434385f71e5a15cc36684d10382097c0eb841283f30a641488ed68173046c0238fa50172396c0238e430526046c10f88231d8a319a05cc11b008e3e940fc821f07d6046c2ef854309aa208c2ac834d0a4a111422380b91e1e19cc10441f9808e046c7d281f88bc7220c1f9888683f307e469486870d1a17dc30586cd1dde178a366c0a10f3e178c4358fd71289087e08d821f1f4a011a2f4c2030416032476b45b1912e08222a5c8971dae081210fc3e50142152c41f85b1100a1e8c10f82530bd116c63d881c10f3e093c3f9454b82360f94023854b1cb6390c1498165112e132c69e84dd155e1e1a2a5c8450eba14cc6488cc70d0e07042fb84970fb90f960fc84cb0d990cf6223847483f3028408d804719f62c2458283af1fb90706129824d0b61046e08d804703823cb40f187528383046c1f580471d5a388a08dc1f90a1e137408d81f9014220140238e4305260bd413f8f2d099621743c3841b0ad62b141f281c1043e1e8c41f85e883f3046c0238e5b1c860a6c149823903f107062938d830eee34a4407833f067a1a1c50781c10f5507e60b28814823713c42a587550ea21df40fc8d830722046c30041f9892e07e22a5c0470ece152c638856d1d59152e3b384f10fea011c3fc80c7108a1f94209c3bb08260db42a5851508dd1fe63fa88450f631ec46c18ce709a20e442ef84071c211fd612b8255092e1fd23f2c4d10f63149c2978d428f3f125c45c4767838a1d8e26e84728ebb028424b889e8eab39043ae47518142125c3b345e3892e20ea2d8c4970fc913c60f382390b0209a21b8c2390483135410141fd8a86367a0d4ce1709aa0b8c13b82a681d7135406c8e96808f03ac1b880eb03fa122c25080eb0b6213c440580471fce178c278880704820fdc29386670c0a06a47778f048353149c2788fe70bc6201c2bf84cb047209a46bf81d702ba06a22d8c0eb0ea913c637f844f82d23c442d689b10a4211046ae803f016a00721ccc01910290d7e2688d64845b036423b41fd925e1bfa0bac751037503ae0508549094203ac77080a481d7128411680a10a920d7c05285b10f3e05d420180cd0f261fe477f83911dbe07f4633839901d6113c29983b70f621f7c663417589420d7c3b184a106be1e7c29385b112a20e643498ced02ea13c47948c431199210e1ff83a2903f059462247f99daa397a3d8c9e913091e4e20180cd1dfe1ec41b6834b18cd1d8e24e896707ee1e4a1afc4a1045a02842938047099624bc7218e5b1e3e0a740ae880b02ca31143cf89510ec60d7c49785270e2a1fe434984d11d611d8e3ea88630ec6278c438480b90161ff425d8808901712f426489648f37202c3cd83ef0f71202e1fb83f113810b0e1618ae8857f0afc60e8ae28ff30ccc71747dd8fea252c7eb88b88f3f03cc116c0471dc208b43cf84a1093a25d23cfc22d008e12843cf87dd072a12744c087ef8a8631323eec1750b62028424e887f1016259c1f98d2e8f3f127411684a11582264a31dc63b049a094c3f4463b8ff2093c45e45b18b62269425e880a873302841cc45b1896e130c4044399893a21fa1cbc3f507e61e6a116c0471dc216c40238e5b02ba390c13f892f0142149c1cc863b100a08b448f880f072e1ffc4f1895a872f149c1cb881f05a61e7c6bc89aa8c77011c2d88399125e14bc648868d0c161fbc25089051a161ffa1ccc5b1008e02842a488050c76279c48f839307320e543ee463b808e16c4497863b0fdf12844a8463b808e132c31d857f108518ee05080470b6220142978e4304fe24bc64884a10d0e0df43f7863b1b56200425e897e900b396c0b28e43087e150c26a825b1ae214941a88d1a8fbb200425e87dc8f0f3f1427945b1808e396c26580a10a4e160425088050f0e21cc47d87ff12e6230c0a881ed0322056c2d88d14900b3b840234787894216040238549125e132c0508527100a21dc1ca887d0f0e279c2398875100223141fa84d1097a3dfa43ec0470996) (q (ReplayFast.packedGroup 6 0x79e08d81e70b02099e11c847d04cd079e08d858103ce3dca0cecbbb163a06745e1411b823610c426ec04714d2127c4d344d9838a05f2218c11b08610a9e12882a6890708e4223411b808e046a105c219041511f6102847583de03d2237c021003e2bda226ca21081228e2223ca3b088e3064571440f881e306a08dcac102350df60c8882685570fd41f687ba823708e408d899514aa0f1c1c983391882308a08dc23918ee15f465c82391b0e046c3c587bf090a1f0208dc2391b0e137c11c8e05155a308444782ab096e046c1be8f7f118d046e11c811b067203bc61282c115cd0aae5268a190556264a223cdaf056a2b7a08dc57d023609a2222cc2108d22f6208dc20b0236019c3544431847231dc1e18a51093e2642207cae50576307a1f3c3ef07ee1eca1eccfaf02e1092e060824a879b11f44f783f10f490ea61f883ef0f310e664fc83f313910e5e08f830e870f37d4568434b82d20d2a1b9c2831145087e10f824d0ab90dbe0b98a3481ef02fc65d812b0e8a03dc7c040bd818e02f21b5c3f310250d960b48da104060a4c14d8ed6817b103c0b480bd1aba3bfc14e8ed681ef02fc2008131078203da113c227016605843ad424b880204c40328fcf076e365c1b940f781ee092c6f7421f843e1fca125c1690706357429081f51b1e092a1b1c55907f237521afc35f01930d9414a80c886bf3b34066865f06c90d2e267845b0a42033e73a8eda817b02f4688824b0a42033a0d4c07903510cf637f86a685530ea41b1427580f23dc2078c08901e108ce040867484573b541f3421d8b063cba107c4010d55026e13a809a83e3149c2c741ef843a3f72071c53f01c506a60148aa682df04ec32b4141826e120a09fc3ef079903c6189881a818b031442040cb87e62742064cedf0bd1031640188208173133438440b385320a440628c451f45011e06580c9008e08e442640478192032c05980b9008e1274078813e8193032c05980b9008e05042678ee102d215c42308255053603241cc4141816602e424e863a819702e42a48f77092e127405c80b311ee0934128894d01961f1a09fc13f0ee6093c3af413f84a2095c3f440b3893a02ca064cf110706363c68840b3819202cc1a540cb89aa33ea064c0cb016602e402387cb019205dc0d487ef189503c605f823919f635640fa81f702da1f5c06dc5690551032e059834b0166036c26e80c9817210c4059c0c901720dac06480b901e21fbc05940c986be210c1af80b90a922b04065840101923ddc2a1822b09aa3a04339816f15220cf2064c0b901960d7c200804707821fbc06482330eb202fc65d84010a5e149c1b783f3033615a47798eda81972b041af8375017215240658f77019602e411987590ae20e641fa8527072e158430586930bda31541ec825f1a9e050409f818109ae13640f8820f049207bc2d5435f808e0f0405c80a10a9202cc22280bf080232ec095874501ee3ddc02784d51d020d7c72a8e3d188a058469e435f816602e41c3835f08dd111605980b90a923ddc06580c71e46152405c8c4f1eed02ce2978047078208cc05980bf08021e4c65d80c9088a3b8403544458172111c3ac8b4b06dd02ce05c85270466036c06580b307321d6464883f50a990f9e066882919ca05b440f43958e9234dc39f435f817229745a58394835308cc7708cc70172028429385050a6606a445687d910be0d7c73140c9853619cc0648e0a86df122c4ec40db8172011c14b80db02ca05b46228a93139602841b783a103520e441198cc686df0a5c1b78c87088203121cbc0b90916298a119c0b904663b843e24395892e274a1c3c497143d0a9e1a084091ced074e1d083868197127405080b909ba074c3f78ac11dc214bc06587c50a4e158466385ff054e0e54503888b124a209457788d6854f22545138931105a2bbc46f41d3893a074a115c44d054d074e05c84dd1582074c1cb83f508dd074e05c84dd0a92149c619822b14ba158430581d3054e125c7778846854f011c26a83c1054e080c102804f02c203841f341d3808e150c1e0844d088a039c23b8e1903a611d2222c0b9008e149c17482e7064a09fc24b8444889b011c26a83c1054e013c07380ed07ce058410442a78142011c26a854305ce096c6848277054e059c2d7422b817214bc226822b198d137624e84dd0fde13d227dc16d1a9113d605080b90352312c26e8ee10f8a388c66344dd893a0d2e05c834a88df125c4ff444d817229721ccc49d0731111e2458a22872f125c3e340cb872e032a222c9d30f8e35e4423439989161f32078c0a101e10e261288ac686d7028424b88a68457125c115434b892e2922059c48b0166280a115c9ff072a287a0d4c5310a662252078c48b1155032e4d983f70f4d02ee20180cd06920a64148822b1da502e605c84cd008e3d6c02380b901e202e40f280bb0172011c065834b02ce058462284cd09f615ac0d4434b89aa05d2115c161188a06a20bac0c70411032e05d80b9008e05d420180cb019a0d247e882990522145428d852306963b4c7e4847482eb02e40f284cd02ea072c3b141a987760db41dd836b018902ee05c8047017608ac0e0874281e308ac3a140bb8176011c7d280b903ca02e407880471dc2133427d84f50ac606a2078c0b90176011c197839902ce3b8426e838901e20e4422285de81e3) (ReplayFast.packedGroup 6 0x1740d2819114c919ce3d58955049a0994344884f14ce07060e08a4e89e71eac4aa824d14ce1a2430280bd140a1efc5f041e58f56255412681e5149e070453381e109e61ef405e8a051d72276a279c1e5083b293c0e08f7683cb1eac4aa884f04ca076430285e71e0e29920e0c1c1099a15fc0ea81e4838315fc0e087cf083a28141ff88fd06c6370c3398a3e883b0d6420e84cd09e6296c10dc169043513ce37d841d83821f3c2798a0507ea1072279c57f099a0ffc1b187c0883b107452d81c109e61f3a339cccf0eb513ce29487ab12aa09542668c7103ae31a426289da883b07043e7841d140a0fd4295867303ae1eac4aa825513b61eac4aa8c69097629920e0c4f3038224ba279c1c1067907960f284f28f8b2a947bd47c19e1a15ba3dfc4c113b51ef629580bd14091ec61f989da89eb14a427a47ab9582293a3d2c08119951d4612d820b84161e943a847a786ee0adc6cd861b0c8e0e723d2c2d5058a309a20bc5cf0b8617442de80951ede041c1ba83cb8792105a0b7c3cb02dd1e8e66e807709e3046c12d446f818e11bc278479f8af631423ccc793008e26a23c9c9930786155611e8c7e8aa314fc1d8855482cb05944be8523090225ea291c551023605944be852308be169443a817304b62f2a291c11b120e05944be880104a607642918875153a2312291c16512fa121c4c08e870a4515460b2897d047a148e245898282cb05944bd85511306148c3c3c53d1bb515467ed81658f0e046c4838ee1100207643cf809b83e6151421f8e87046207ac55a8aa30aa205940b68cef0ad20d5422c809b1cf11e1e77088750f0e14e44bf84d1100223146e28fd68f0f046c483879310ea1e1c40087990a7a25fc6ed89811ce23694777479f8142260a3c9c97f0f261e6602389828f27046c48382311d0e26040f084d317ea07ac2498ee112f51e1e02389830a7a3b844bd8ddb0a47124c4c0446f8a46326a160c2c108dd1e160ec883688df11bc02647838f0a1f0a3bec4cb0d19060e0c1818b03022b4a0c1cad903062f1a3bdc2f51cb221423bbc04900b20c64671477384a638aa3b3c49713891d8e2958e92861f13141438d0302ba344c79888171dea0c94268818f00b6389c699830e8ebf14ac6c8475d849a1a023adc10515191d6612d807683731a6c0dc84248eab0c4417e868286570ad419547538b7618541c0831f159a372a012c025009a1b540408ba68ea32ba415e8aea834307640d046a7979e0c7c5eb468792d21e5428f880c8bbb249c3d489b5104e1a1c0ec822514fe071c53e451f83b2089222fc1691569110625588f88453117c28f8a9281bb0a6c14980dd1b1d052e0a585dc837f133c0df41fb8882151c0fd86a70039037606e822888bf133c221816308bd147e28f8dfb18891d0e1fb89d4887b10f4691466b880e19aa1f3ce6703790be60f98f9684f309e417c436b86d620821d4c3e7075226f2384c3f312411bfe2c181f68d3b183434e427d83ae09f2377c0af04251b3654a81be8813102409f4361850e0d82355c05d1b1913d60ed84f48d5315fc354441d89961bba1dcc41d077111c61268bb885730ae4238413f868204fa13ec239109507a60f4827c843b0cbc10e46a9865e0fe47c440c18182284a353c0dd1f2d1a861fb830c8b63148422084430b6108761d3821c8d1b15fc7ce43e387f20f8a343c9b500ba209a342cf8b11a119fe5108a3914be2c4c4ea46759a4a0d52339c4cb18e1197e1d28d4a8bbf175c4ac85d70bbd195e4ea8a3905da297a0d0c253034218ee7488eee895b02d4061801c86fb124c52242699982199c29584ff14120df4256403980d634f401c41f799f602fc11c8d5903ee09a45428ffa807300e44144601849a32c22f6ce1b1e89177e0ed87fa8b5f05cc47245ad9202124c47c45ab8b561eec1f7879c8b570fdc1f889c28b4b05e46f48f788b1f05941f2cd2507c90b8e19b82e28ad715ac3c08251117d15ce71b836082430fc409045718f9e0fdc4ed42818502246a0aac52902a9152e2a58a5e8ad7095412687748ac70fcc46a455d898a1582293c489137d120e24187fb0906149a2a6c24d0cce158430285ff1c3914ce1fb805d1be114c629985308a9723e40c888488a67093c12988be8a631fac12687fa86fb28241be88d88a5f15646d142ab857e0aac530452784aa1d8228dc4d314150aae25f84c513c10a0628d828114010a1615589f307e21ea2140c281050a275228dc283050a26d2278c3bd06da15ac2a9448384ae094c3c042bf898212fc4ea420b98622bb41608c28823708e408d88fb0416046a0b3c5e902c2059c2a54267849e22ec773411b84723cac11c8a7304ce3d5408d42678236323c13384f104720afc76342678472146c08d8483087e0dc401e81ff02ca099a241c0f3014a0a7c27883310905146e26a8204857f0cc415f451585fe336a287cd5d02d214842d6438d8a5213d2191c25700ba36f2166caf118720b32133ce030646007208dc23904ce046c47d8eca84cf046c1c6857d04cd0e36287811b071a160c133450f823608e433f4267817e099a08dc0f30235141617980771c42334a27ac15f044911f623e8ad0881f2b8420744d989b2119c2348c2089b32f3c2328bd888fb2f3c1608bd2886308ec7c78d84823708e408d81e791f6082a08dc2390236079c2c084d904d1))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3400f84ef17b236d45e740038006019c07ec0e517a9019e00180e1037e0e44173805080072da45e8806700062f52033c051056603bc5688bcf01fa16c47a08b1d0c362b5c0be85bf042e019a07ec01f179e0dd41c08dd117ad000e5b4800301ab0dec5e7400396d22f440df8bcd00a20acc07e8bcf1e82185c30d859f0b7e3dbc5c98003022a04945d28b1d005201ec60b400380a20acc5e78f410c3616fc0df8bcd174a04d406a800304320c0454d8b1c843301441598f410c36191c30b860f037e2f34137828d092e0e7207ec39101f9085e09285e2837f3964028801f174a2f3c16e8ad105b62f541598bd1042e086408a8125037e2c745eb8dbb0b6108666688b1d0b620dd41bb841b17ad085e5e880c700a2007c5d28bcf05ba2b4416d8bd505662e4c10b8cd1163a16c408c83750f0638cc53c421780a2007c5d28b9302662f3c5e8831905ba2b4404082db17aa0acc08a81bf17ae36ec2d341bf86ee1a7479f409585fe2c7200fc01f17aa2f4c5d2809501c22f3c7e08b68828318542dd82ad001a035204acbd3174a02240a08bd7012a2f3402882b315a202fc54a8b1d161e050c2ce8637037e2f4418885708287022458785970b36167c2e98d1f1f260b4a0a0cbd300a20acc0a0811502862da40708ad1010a2e9479f85d10b322c3c0118b1d17762a1456b4143828204545e9805105662f3c10b8ba482832e945e9801f00a205045ea8b6906f20acc5e787530c860e74317849d0cf505065e98095179a014415980e115a2010c6688b1d00a62c3c0a08594812b007c5ea8bd300a20acc10c8bd7062a2e9404a8b6901c22b4436a8e6d0b3a045431b80c50d05025609b8089062a0de40a18411079208cc5c9809511421dfc2e081150c6e031419442338132043408a81250ac62c720a1c0890cb2197431a85d50652050c3b54219974a09fc00f805104322da407082e484332f4c0448051056608640628233172602646e9841d021908ce10c82331f2602d2119cbd3003e2f542e88cdf1e862f3a10cc13517a604547ae85cf0b3e29c458e8125082e2e4a00fc01f179d050e08a80c4803f2e940728b69026a03bc568804317a6022402883af0566031c0328a97062608cc1c0837f17ae08645c98055060616842e28cbf178a0b4458e801f023219dc030830702863db468f825318c518765ec839383aa2f2a168c0ef05a10c0e5688599161e2c7456b82d1950a05f210ccad100a20acc7e18bd10eee16645878b1d15ae05f40928066842f02243a985cd0ed5031618180b5952a2c72028cba5016a03bc5688051179a031410b82d112bd085e0288bcd152a2c7418186fa818b02d40778ad100a22f3408a833317a603145548b1c818b04540928b93026603bc0448ad10d2a1b52061c59914d902d65ea821700a22f3410c8ad1059e02d405280c7042e2f544a08392816b031c028821704322f345ea8ad1059e019454b80c3016a046c6d08ec9018a32cc3cc8d251b65085e30e841b0a922f540288bcd06ea357c2bc833917a60b2410c8ad1042e1b5230ecbd70a922f540288bcd0f4e2f3a028c03f179e014430e8bd50e122f5c1bb86728e13014420d461d81de031c02883c7053e0ccc5e9847d0c3a1e4c273c4e709c62f140e48bd88c3b132c2bc8c7a86630e04163816480a32f3c063837500a203bc5688f25053e09cc5e880e5174a2da41198bd3066224bc54a8b1d058e16c2028c37517aa01445688bcf058a031c792827317a218747a08b1d0c36334409285d3174a04545c981331eba1bee1998bd280a300fc028469d99ae3d02339c165058a19ca33acfa901f918660708ad08abf2c3c2cd859d0ba618dc30c837717ae2e947c980f117260bfc2af46198c32191c1cd467380a22b4230ec2c50b61178e7b78b928b633404587428b86060a2a2b8c2ff0651158e18187f714e107be09a8bcb03de2da22afcaf917a113ce64e8b68883b2f441e483110d3a0bba1ccc09506a90dae1bd835581c22da2196c11907920c2e6b48b9285a72e4c7b58bd084f70b4c5ea41f78b5204d40e1c0e916d106fe08a811902ef3df45c9416b86162e4a0b1c529097e1a4a084c23d17e1019603280471d6901960328163021207642af817702ba3e1c2f1825f0c0a17dc0b5417780ca058c08481d90732158c783831d0c12226a0b5c163021201941cc8aef0ac5058e0b58177093a058a0b5c163104615641f587ad0ecd058e75a8e230afa07da097c23b1b0d0196032836b07d6208c2ac812f0afa36b44e28f8d09e50196032836b025f3ad4711849706962712032c36b1046107403241098e122462032c17709e6271426780651b26121c0e1406580ca178c27989c51e2205dc0848d8f093e3c52084c5391c46157c75d84070ae1019627989c507d6388c0f985411e2204bc084816300ca19d20b1c16302d619d2097c541037e058c097827b06a906fe0328f11065a1872032c065037d158e2b188d08ae33b042ad855f12321d8c49044f3892605da20ec36b1c460fac7c683498a3a1c7218bc53d0a9d079620180cd069106960d288fc83830bb418b41a58f5625540f2815d034a1f3c0e0884f02be296c11585b1140a2bd42958a670f6232ca0e0c41d034a0d2c3e741a5822a15c43398605034a213c0e08a6709e63fbc52d41a58ce618142f389db0f56255412681d90992) (q (ReplayFast.packedGroup 6 0x1f600180fe80c300340338b0f0cee165430a8061178a07245ec8e5917a22f3c1388fb880c3065c0cc8151178500360018b4f001a02345b4808f1726016c0948c9c801b2f4c2738bd3179e0c4c0068bd500c201fc0018b4f004e3bb2030c2bd179d00360068ad117a601fc0018b4f004e016c5e788f5058100360068bd300fe000c5a7803505be2e940748b6900c22f4413980271b8e02ba030c07f004e0bfc2c58060801b2f4c0018b4f004e2f345548a7115a216842db800d059201f2006cbd3179a29c42d085b715522b440018b4f004e003403ecbd5015a000c5a7808d0385003653885a10b6e01fc1ad86a3001a0a2a025ccd104e6059c69e4037805a2e92018cb6900622da400180f9179e3cec79a403180062d3c046811f004e16cc77b402d979e2a640168ad105c23cec19a833317ae00c458e802f00d6375c54d402d805a2f3c0018b4f0096020401b85950b3618542e9807d022a047c58e8d9919a20f746c48bd701071d4c279407d80fa2f346da861c80fb09cc57c842117ad00de0408003169e00845e782c7009900b65e78003169e2e4c0478117026600b45688021010201f42e885cf0b32170c0268107006e362203ecbcf005a2b440408003169e2e4c099869e805b2e4c00182e11e760ccc5eb8427005a2c74017812b00d101460018b4f022e023c5ea80510d462b4403a8bcc80f301e45e281c7179501e61c98bd9179e04cc02a8049064232fa03ac273006a0b746e4405180062d3c04085b5179a0bcc5e783c9058a3c6a01bc3c905e500c65d28053063e01240018b4f026e01ec08f8cca805b000c5a78053063e012409d811d174a01ec665402996d202346e5402386ee0e040e18bd4803f1b5456487548037011c3d4400f8a2e1e7a001cbcf00362f540018bcd056e003c54a8b1d003e2f44180802316d2038456881a9161e16543068db7065a2e92011c01f17a20c640078a95163a000c5e6830100362f5415b837b1502336c30d83c90b7e3dbc185401f801e2a5458e801b17aa008c5b4837b003e1a9c5d281771aa23e4a011c01b17aa000c5e682b7001e03845688b0f0b2a18546cd8bd71e7a00c200fc00f00362f540018bcd056e0dec540861b0b7e19647b78b930132374c5eb813d08220f240884003801e334458e802300062b44587859b0ba62e947c9816a8007008c5e78e5917a20c64007801f17a6334458e801b17aa000c16e80e116d22e941bd807b00ea059408c8c470615008e5e7801f17a6006c5ea82c500cd007e5e7801f0046006c192802905d23c92014cbcf00362f540708b691f822e92011c01b17aa003c1398bd1004618cc5d28cd1012a03c2011c01b17aa0af40078cdf0b323d041b58ad1161e02d200fc00f003e00641398bd119a22c7417f802300522b4200fc359179e00a4568801b17aa0af400f855f163900a61ac8bcf00362f5415e831306d60e6c32186450c2a18cc04582b1178a072426c402380362f5416a8b0f0b3a18dc2cd85d300f2003c194831506222f5c5e88dd300522e4a00fc00f1529006e0778ad1179e007c0118bd308fa0c4c00d8bcd06ce006c5e68085001e33447928b1d04e62c3c5e8859d05fe3ef2011c01f179e000c0778ad108462f5c07283ab06622da200fc3c10005006e00780c50daa2b24341400f822a006c58e8125174a2e4c099801f179a003c5e98089028a17442cc86d515a2008c0778bd48047006c58e801f179a003c5e98ba5024a2e4c0998115011205142e885990daa2b4466f8bcf06d63eea007c01f179a006c58e8ba5024a2e4c0998115001e2b4404080510289003e5e7801f179a09b40778bd50092006c58e8ba5024a2e4c0998055006e04540018a9900d6008c0db81b5035610945dd8bc317ae00b40a48d9b0c2e0e64007402395322f1404381450ba2337c6cd8bd703722efa00fc01b163a2e940928b93026600dc08a8003003e008c033ccb715a1008e5e78a99010205142e885d30b32019c5dd8023030a0b145e28bd5036e10a2033cd3d15322bec0d781b9178a2f0c3538082803f006c58e8ba5024a2e4c0998055022a2f4c0448bcf00920c4c665401b822a006c5e6801f15a22e940338bd308fa01e458781430b362f5c2e9842080cf007c568801b179a000c54c806717aa0d9c16d8429053e115c0be4067822a2f3c1628b0f0b2e167c5e581cd038e2f0c13a8bc4803f2e940338bd3003e03bc5ea8115179e0af4189835500eb04d43b5837b02821732033c01b179a03bc16e80e10ce9006e00d801f80f62e9200dc01b17aa007c5b480ef022a2b445d2876b00a3030c2e8401f81fa006e00f8b6900361864018cb93059e2c3c2cd85d300533e4c5d2401b803e2da404b8115174a2f3c15b801b06022f440708ad11cda01f45eb401b8052006c30c401f81aa0454018861b003e2f3a018c1150ba61dac5d2401f84da0adc01482ad00ea0c845ec8ba50b4607245e28199039e2f0a00dcb0f00f21762001c0bf152a007c0df8bcd00ce2b4407780031776114419b89b10d1e011c5254003803e0cdc0338ad101c22da45d28135163a01ec028801f179e03bc5ea8053037e2f34159801b000613b415c8bd8803704d45e7837b0d4e027a001c06715a20144018800315320bdc17a83d7003600646e183e50f19019e02882b3163a2c3c2ca86150096007c56b8337037e) (ReplayFast.packedGroup 6 0x31546fc4027804e122c4fe40279f0e248444384cd0a520194013854d11a9009e26289ae804708ec0014021897a06440f68242802f1fbc00b83ad003d005e00b802309be0082011c0170392071456a40218042062c0c38ace80432b6c0c48bc0802f005c010802305360a4c0768e248047005c01080ed1c1500861d68047004607f40d280030042137c0144023802e090400b804f0046055c06e81788047117472f844303f605e2010c01713622bd414d82df0a4211dc1828d24802f008400b80330b1d00860108293002e319a010c3af002e00cc69284590ad215b46338f0b05c6358c17b4017875a00140fe8021004e00b401782df05ba03646f58f4d0a2e005c26f8b1709be011c002816903d634f4011401781b2006400b82f315f200aa017c047034900ae2568eae80473f34011802b17920bfc0c08b22805b00cc012c239004900ae5f38469187d00a62338444804f006400b803310f2008416f829705ba0d4400281fd075a0acc06c8ca51bd63d3428b852d080e036422b8351000a05741ba8e59004e080405381691a7a31ec557825b021e00a458f8bdd17b60f2428a8bde8053011c2418e57034a05cc2ee87631109008601080278066009600c8f628047121c4f04021875e00140fe83ad01da03647a684770a2e36cc6ae84df047207ac02381a50bbe3f345e4401f808e3f32006c08f023a05ba005c6110b7202c2001cba500062d3c005813700422f4c0068089163a007c5e68cd1022a05142e885bd179e00a40108bd3179e008c23e82bd006d008e0138bd104e2166466f802117a602240018b4f0e76008c76e8ad0803f0094010800d163a2f4c0138bd1003e0e1a012cbcf056600840068b1d00162f4c09b802717a209c40128bcd008a2f541bb873b0c36174c0168f5c804b009c5e88271001600845e9808906360bf400f832915a218cc0118cdf0e7500860058137004e2f440018b4f00422f34015803b004a0acc1708ad1179e020402685990eed00960108bcd004e2f44005831b026e01640128b1d005e00c456880430186338a017c081070d009601d8021179a009c5e8800b063604dc02c8003169e01ec180802f004900c601d8df5163a03a4018403b97aa00ec3218003169e002c0108bcd06b601241cd82b7179d01261bb8bce807700845e6800b0c2a01fa011c023001500de0748bd48043008465b8ad1058e2f3a010c037001604dc0018b4f00ce00847df8cf11a6100de0018b4f022a047c6688b1c8017009c5e8800b06322f3a005c00b179500b608a8cd0804b3e142d4400b801607545ec400b801607340e38bc51786009c5e884a9179a13945e78db508ca0852005c02d00ce00945ea82d90102000c5a78021039a3efc2cb859f00162c7408f805f00c20672005c597198a16542ed8003169e00840e68bc3004e2f4469e8cd103aa065c08a8bd91de2002c056402d804a2f545e981d517b209ec5e7802717a209c4271874719be18cc7da402597ae00dc012803b001a00b423e403b97ae00dc79c402d9bea2c72012cbd7006e3ce40018b4f17ae00b45688021010201342ca8bcf004a2da409a8050804b2f5c012800d163a00ec01b804b02ca2f3c0138bd1063209c40018b4f005a2b440108081009a165430a82af0a7601241c88059152e2a64028813303de2e4c5e5809d0e8a07541108bd904ee11ac00e81470b0a02440498641068501460138bd10632012402c8620805b009401b8fa8801b000c5a7811f00190096012803700a20cca012c02717a22f3c18c803700962f34028802d0b2e012402c8bd3004a02240fb8ad080a32f340138bd1179e0c640018b4f08462f4c04482fd003e0ca456886310c6a167c2e98a8f163a2a6c08a80e90ed62da2016c02717a200b437d404b979e009c5e8800300962d3a01bcbcf004e2f440018b4f056601141e0803700970dd41c28f4100e62da2022c2b3004e2f445e782710632000c5a782db05be2f4c5688089004201342ca8615055e0e4c26c40379ba22f340138bd117a60bf40448bcf09ce0cac318802d8c460f2c1774027804e2c745d28003169e047c016800c805f01140218b6901d22b42013c02f17a62e9401b8bcd004e000c5a7804b00a20dd41c28bcf16d20c4c15a8a8100e731f477b4051979e012c013800300e62b4454d8075083e0144095407580e62b4454d804b00063f0c09583fd082901ce0178bd3062601240258ba500062d3c0398afd172501ce02a8133022e1e92025cba5005e2f4c0448037179a000c5a78bd7026e012c0a28115022e2a6c5c98ad105961b542ca8083179d012e5e78037179a17442cc86d515a2337c5eb80231f7500b60168026806f000c5a7804b163a00bc006811f174900be01b802780062d3c03a8bcd00e62e4c0138b1d17aa01e400a802f05f62b441e482cf1e362e9203cc075179a009c58e8069022a2e940018b4f17aa01cc5c9808f0d4616dc03c4075804e012c58e4073804e2c740398115153601f2039c05117ae2f545d282f500062d3c1358273179a2f3c1ad82b706ee01ca028c3dd15f20064089402797aa000c5a7805b004e2e9403d811f00ea2f5c0288b9307ba0bcc5e6835b010a02bc5b440859e7a32ec6dc4051974a000c5a7811f001a01e42db805080eb01f40018b4f17aa01ec09b811f001a051403a85d1179a337c03fcd9b179d))) (q (ReplayFast.packedGroup 6 0x19c42ff80b6815b15b42b284b50e9a02c436380af00b2014c02b80ad0e8210d400986cf0e9e095c36d81db1d4d02b625a874d01621b1c69b86710bd6031436784cd01590316029805704ae3432061c0130e8102de37080b10d8e015402b8251048d02d6057858300aa01643298cd51f3a1cb2058c0b1015e100402c805301e61c64386874d016a0fcc25d8625061a0a1c3a08435070617cc23c40b180b2015c367874d097a02dc3a781db1bfa02c4661852d0e82313412440b7815e3e9408d40b580aa016402b864b0cd2335436d8d370e5a1d3c3be8740816312f4029805702be34dc69581a2815f018439c40ad89261d3a053c2f901ca32aa04fc24d0005023e06683bb069901de1cf8077085a003400e803680ef0ffc00689a3073e05c400e83d905e61d6400984cf1932101c21280470b562bcc053808f0ad6027c03b80ad157d01de3338ce90d4a14e42bb8077115d02b655d82bd1565029e0238a9b04b6082c04fc8cf12d2262c3cc8795134e0414253408f866a07340e38448801b031c1d280a7071e00744d18d73001a039c05283330ea100366a58d3f05e6027c053801d1a960a8c64c8d3f021a268c1ba808f173a304c6068b5116620c6c00640a79ae634fc20c409f818e3264668865e80ef134c65088b0803b0d147a983a3003a0a441a28fd306d1007603b8291068a3f4c04f8153003a036452c409f99320e8404f80d9016e3c847f98dea813f0a441a28fd318d9023e12d81c719a207341f3407787420d142b285110a3214742b3868b17ca3264366855905e601dc0e3808e813b28842208a3881372a8463440998f32076c73f4097849a1a4201dc4bd007502366fb808c812b0ecc1134093852e08a2036c3f306c100e601c806c8117094c045409187da3c62047c5590a09023620080f68117130c68c408982da163a042c3bf0235020e2bc8abd047a0d7a040c23d019101fe11e8f6680df2324037899d01420292037c06f0f0e01fc43d89971d8616443568d3909ae266203fcc53131901be03f806f131901fe4c680a50f3201f429e8487132d01f62bd8dd8805307840144079890e1e62037c0a118a62672033c25b0211014675f88a4809f13f46d3404b820a323431340498526364a021ceef04a637b430240038092010c45b812f11d608ec11a885b0b4a000a021c04f009623a402888f10902010c47540518a920122025c04900f21f8c02881d904ba087c033806f009501e6267807582d20d2c039c6cd0a1d01be1dc802300d314ac6344067809601943e58684809f013c05088f080a31324468404f809608c402789dd11d208c42a0862911de11ec475404f809608c42a0862911de078412e8365075a026c24388ea80970144027804b1faa23aa030c57d0611017e11e8eca80a323c425088c6809f23a424c88c6809712344634049808e23c2022c23d08dd010e29e80431bb623ba021c85b1f3e0f144638043092223a2021cf9f077a008c1d888db078a231c032823d1afa15a46c9827f190618e462a8e7111d900de0098334806b10ec0aa403183c23dea009c4cb0d1a004c1db83c30756012426580310a26116c22c8037006a011c7508a1104fe05741c8892f0436120c72b806f008900d6024811a806300d46648013076e0124265803108b2320401a845b1cba350403b8fc6806b132c0188013076e01246a0845b1a9a0eac01a804300ee14940ff80f50996116464081f301bd010e265803108b2004c1db8049006e0a846a0845b1a9a0eac01a82070a4a31cc23a403180261464265857f1f2a15bc0e484e08027132c0098030806f300c22d4013802a004c0b684ad1692116a018c555008e132c025845904fe15fc021842f07fe0124200842d064a086c01889770f2a25a4406852b1af100c602484cb0afe010c21783ff006a1004767804b08b2046c64080690ef6013c01b820104b60444018403784b600da027c4cb0afe010c21783ff0092012c22c85671902353468b804d891a0692018cb1900621f443dd8d610f39012e02480350afe010c21783ff09963b3c289854f087e11541668e0d0a4610dc3bd8e4f008e06944c589a712d20bb458b84d1039204fc0bf8377030500d60248043099615fc025845b136214642908513006a178455c404b91f601260218e30808b198c2ee4043899615fc63d84cb008614642124043865e0bdc265845b11f6081c212403b8322068201bcc1118160b1456e403185b20b0a015c11b07fe0ecc65a8cd8800705cc00140278a8239ba011c031004e3a1c4fd80231042009c018823108be124c4fa4027910e00ac77c8027006208ec019c5a5000500ae018812f004f00cc4fd80310f0e27dc01b89f5004620840158026806f008c4108169006627ec0188af50a26376a019c023104200dc4fa84cf02d236fc019403780ca24840f084bf0a523dec46a4033890e27da015c031110e37a477c823d0005008e01189fb005612744fe402b804627ec0158921090e04bc4fb4023804627d4019849713f900ce01189f500562484097848113ed008e01589210b02132c0188235110e04bc77c8e4f004500c602389fc80570764015888711aa164c0c889f8805b0194634402b91aa00ac01689fb03ba09740cb8065046207ac550844a805b3a1c015c0a113f900a626985371b4d009e490806511aa093401389fb02c6) (q (ReplayFast.packedGroup 6 0x764005806b00ae012c00a859300050056035800f02ba0052025c6d3002b15ec1e1807e801f00240ec825500a6015c31d819e8017002412a805300ae002c0ee808b063a182412f400b80d6002c6298734801300ac00a86b500021abc029805703b200242ad804280173a1c0354009802a00ac35a80010d5e002435b852b03b2094c63484bd0d81002600483bd00d50026035801500121b0c2bc802b0d6a000435781d904a61f9c65482490d622a743594009802a00ac35a80010d5e076402980570986010a003c23d001e326a000c001000e002c00480230e460fc401586eb00d6015402c8057077a000c313804b1d1617e419d85070a1a1c6c2f888930a7e268c203838b1ade1b4a004c02b06b202da000c06b0af6002c003805500b2015c004866f0ca6030c000809307e233541ea80ad04aa12c46f384bb0e0d02b6035857b00561b9405a86e68127001c015805900ae1ba439282551bce0fdc3814001800e002c035857b001219bc32980c30c5a19c42e5866d0056004c04986e90e56000438140938026001c005806b0af600243378653018619c42ff86690056015402c83f119aa0f541e9850101620ffc1da809301c60c5c0b280ad090a0922058c6e50e2e095425b8692801301ac2bd800700aa016402b800901861b6c25980b10492004c18b872b076a335438b40c380aa016439483f119aa0f541e8871301a21c7a058c05500b2015c69b84b30e4a092466a853d19121c3a004c06b00b2015c329800901621b6c25983950f0e0922058c00700561bc4394873d04aa0fc42948699098a1c2a004c6550bfe00ac02a80570162016402b84b30011002e00a86bd001601ac2bd8007002a1aec02a805919aa0f5435b86b9016b0ffc071400b8caa17fc00540af8a521572051c24d0d1101c62bd8f9a800f001c038874906c61cca038c007005601c405180ad80aa015c36f86270de5028e02a80570146189c1b186ea81470d8c0014071800e016402b85fb0cda34dc25982491dc21cfc1b1872e80133b84124400780b2015c00386db0ce219bc33685cb0bfe18b4004800b000201c2005c0150056015402b86b30c4e1ad2004c00900561b8a004c05900ae1b6c33885ff00aa02ba003c02b00d6005402a80570d821b7437887330c4e17ec2ff862b0d5a37e41248ea50dfa1c2c02c805307ee3af2000c4b70012001c000805500b2014c02b825507ee1a843af8d271bce048c193800b051d01c601580150d6a0fdc25d806b015a016402980570db6134c33786eb0c5a15ec1fc82a91a4e0c346d686e7064a0c9c37b86ed0a6e10ac21d866a80d701ac3a7802b0dea005436382550dc201c42fb80858c0a1a22035c73900561bd4035872d00261d0402b83630d9e057c26381a080d715fc03586550bfe01c4370406b802a1b1c1f8805500b233541e883d30e32101c1a081030e41005603585e519da00ac00a86f500aa015c31386e080d7005404286cf00d600ac37a805300ae022c3a780131b1a1d02042c0150dc21c3401580150dea01ac0388ced049a021439080770e3214ac1f986931fe21314061874e810b00ac00a86f500e217f432980850e5a17e431e8ced049a015402b85371126101c75d80a30e3214ac1f98e650d261c042628fe30e81028e00a806b00e217f432980851e021cb2042c06b002a00ac02a805919aa1c6403b83d50e4101c601586f500aa015c313406b8e720056015801500e208c4038806b00aa01640298b3501462e7a038c003010a01ac375825b0eb2015402c805317462ce455b8127024a2d545d986d300aa015c31385ff0bf60c742fc85f1022a14e436581ed049a01c4000805300ae022c05a806506b21bba05ac56102b612d467587488147049473c406b814602d4092806b1cf208f412d805717d102d6035805300ae2c9c064825a80d7028c042805319f2072c0e781cd1a0e0f7c0ac853d049201ac59d8b1f08da2cda035c085024a01aa051c085014637cc0ca40a38146015c02a8b9b0e66134c5ca87351d0e096a051c08509a2015402c80570dd6000c36587330c4e12f46b584ae810b0214051805300b2015c59581cd1671028e06a80850c26014c02b8a7b016a031412d80a30a8209e2062c0850189035605a81cd1a0e021402a8053162903260298057046e2c92062c05300ae2c9a05ac55907fa3e3405a86eb00ca015402b87050006008c39a84c1049a189c29588ba816b0d1c7424085816a13347a8808508f215e455e80b780aa016402b86eb0e46000c011850b0c4d02160428579016b015402c80570dd61ccc39a86db0ce217fc313800281631b7431386f0815f189c36c4085824a049c0428a6f13d9005602a805900ae15ec2008015010a356c0578a6f036602c45cc812513d902c617b80851ab606cc2008f8d00aa015c39383dd172e015c02a80b11d4a092426f8465173502c619a820e815f02c4309858d015e0bdc2c640b18162016402980851ab606c458d81ad165a05ec0e58b20816302146ad81b1035a015402980b116222c2c0e5817b161902c668380af87ba1c9a042c559153e0734786406b82a206540fa8208802b02fc200813100d61a6c00a823d0bd100ae057802b010a1c42056cccf08f100ae057805900ae1d3405680b10e82004c3a7802b0e3202d433786da805702bc0588741015a00aa058c74d1a6e) (ReplayFast.packedGroup 6 0x11c0348017093228e2039c499005901a60168499047a005c3988a2c80b3016403f4017802e133c0b48072802f011c0258079012601a441c87bb148a10cc26181db050a27cc295867d090e18f40d284fb138608940ae80171cbe09fc14985731dae39ea034c093077201e404c8e7300d238cc0474069812601a42438fa1127101a602c809307720264025809b1022130c034409b80b2024c02584c100d30ee4034848700463a944f840998f2e26b41fb87a0812701e404980810f35024e08d8005005a01e424f808f83d620dc49e878514821dcc041c25b1549020624f802c80f3011c0148071802628ca025c78900f2094445a807111ce08d4025812f0b5e2162038c07904a201c424b88e280f31e2403887790f6a01e424b87ba80f308d4025812f0eca05cc3db40718f1201c4023816900f209443bc84310f7501e645a843111cd01c6038875704a21f82038c24f04ae1dba037c5270912131c4084061813a1f22026c363099a34ec17b861e808b10cc0024015928e011402680150ff50136219894f123a1e0427a81e312b1011605d808e805b01340308079005a15ec1e1823d0aa6144429e804500e22622022c079009a00b42bd823d0786154c29e802512e201143c783f51d2a059425588ca80cf057c28f4045805a018402683491ab500b6002811b121601143c58255005a020c033879903c2355c4c840678f0e0132022c083009a019c022809300de00c4001406f814a0192022c04d0a5214ac0378081004500b604c87990126020c04d80a703c201347708025008a00b2053c24d10ad026e04c87990faa0774129809304ba01340f58025047a019404d4099809a1e1c04140939016020c770804d0a7a01bc25f8ddb0f31023629484c70ee5020e4c78079809a1204037802900f1019e3c3879880c30184267806f009a15942b68f8d09261e62030c06700c2024c037811b0fbe013404187ed120624444598e8702be02340c8886308a636045c7408380c2024c037852902361f7c05387fd1012020c3ff83f30196061c04c4083809a3a1c3ea85390ada15942b484b501060ed40c9819a814f1594026809300de14a40af81d9014e259428f80990f220fcc0418972814f024c037815f0aca0134294811b0fbe0284460851f01961db404188c28143057c01d406180ce1594049811b00de14a43ef84b501421a0404c8665014a018405381d90ffa20240c38d02814f1fb4481891102be340a052c0250099028602687150106019204cc09300de14a408d87df096a31a42b087ed1222053c45940678236019a049c11b0ada15940268e5300cf07ac04c80050236019c026408d8236244421d856d0ad2013413f837301c60ed40b287e70c9e243c204890880c31ffc0ec8036809b011c08d8915009a0934467404d809a1e6408d8915000a22040f08d57134d013600280a500262652020c18f087900a60208f59099615e40e380291c9e08f424740418af2132c009823d0aae3b9201ec041143a00f402381a5047a2132020c041098a26da020c493144601342498a23008e069404686a5142a010467f8060811b011c0d288911942101c50a808d0e4e1eba046c493144600f42668891142a1a34506852907122372030c03d008224b46eb80b90f5e0d3c4f2404d81423a1c0d2403d807a2874026849314450136026882b007a28742638529008224b41298e87112207646d48c69080e12640b289b707e6285437c89e4809b289401ec041125a20ac1298a150026288c0ee84c3007a07ac1e18041125a08f4012808d154227943d783f518d1010603081a50082125c50e4041942a004c511803d893a069201bc03d120a00dc24f8924807f15ec11e8d7c807b00fc01e8926807f00dc24e8924807b0f1401e8f9f124500f601b8487124900de01e8927006e122c491403d806e248c743805510c900de3c38047124d00a647d8fa908c100060008cca804f00046e7400b849a00a2002c1f3045e080c002802702ba37dc005811b1346028448a89770a561a1c0058df701421e544d189770236245412a815d02d201bc4d380cb12d10016002822f014d0016002822f03e608142a285410a8e08bc08d80ef018e2b5c1e3803703d605a41ed40378a8a150401e40058016151c2a28541045e00141118037078e3b1c01ec013067900de06380f4801708bc01b803f0016103c2238d95018e0ce47438f55078d00de6ca803f0016103c2238c5314e62ad401e8429006e004c26684eb152211cc19e403798a600fc0058447006e042a01fccaf009a08bc01f81f30082128c5398d95018e0a942a085450679013601f822f03e6034c11781f314e6024c07d804d04ed024e0f9854504ee03ea01bc037066500fe01f8545009b1504050804c807f08bc0f9800b01ea29cc063803f1571022e42681ea808b14a42958888804b011406386be80230044012407f8f0a24f2035cea5145901660ed81e10fe1015e29e8ca680ab05cc029c23d0065012e11d812f006500ae2f6801315e500560638094801f14ac53a400b91f60632004c4bd1d35001e25b86668003011c005802b001e1b4400086c900aa001c2e38ced1dce1b5a003c0090056000400586c904ae015402986eb000e02a4063812307ea1b92003c00700d5003e015800b00d6314c375400b8002002c035823d0e621b2a005c00f02ba)))) (q (q (ReplayFast.packedGroup 6 0x2182035c04711b101a602387da80c3011c458405f808e1e0202dc0470ee90166023882e80ab011c3b44053808e282a026c0471582294a025c04714a5010e1a3801680330064044878c807f04041f48016804f0f8400b400b8016253c11c8a4b00163cac4a7400b9496009c3e4803f002e097447c824d00162984344860b008632540258a0107da0aac2b0404391f2097452580270f92002c53081e1007e28842268d34804f292c08a825d007e010c01388f88087212401f801707e223e404e8265108618140f88e8f1e9500fe47c803f1442292c02987c900aa010c424860503b234d4203804d068e2804747834e809b010c30285f70c16014c3e4825507c6040472585030e863a3c2b0403f91f201644248a4b1e0604040218605007e17dc3548ee70099016647c8a4b00ab0d8c02a40539496014c47c894f0016015601f804280a71bfc525404d800a22a2025cc9503e1010e44d81e104ca29841b18848807f298452f860318aa181466082631ca214dc1758c471441002e4a7824d0afe297c0058017007e212474789d503b23bbc01d893b0c160574454800f03e63474500400b8802253c1e4800b0202010c6eb865705ee013409580ed1555010e424854b1d1e0764021805b0259002e1e48a5f129e0934025800b13aa00ac32b83ef0961012e200824d0a1214e429b8245115228842fb8605000a3aac0254027802e1f241f8809d004e14e429a84951151009e00b87c907e2027403b8a01067e041401384070c91009e00b87c907e202744a780771402009c08281f100a6298415f865a80a738c40028281053e096c5d08d6916a5009e08283f10956093405480ab1b2a22a429c81ed1dd20f3c30085f90bee102c2f886050426009c12f404b8d122982005c00b07de2752005ca4b0792152c4a7800b00a601541e4854b031e253c12684cd0096288422680611c2634d46eb81d7037a37d42c340559c36297a025c57f0a9613347ce801700ee28041f681f1031e297c4a7824d000a22a412d804b03ae06f46fa8d091bae1f2401583888097369c2528c688017297c1268a610556002c26981e10d1228846d3860509fa012c003405380a614e429b85351152125451040538afe005c029844d0aea1a94326867e80a7297c4a7824d00ee0e9c50081f1067e0fb44ea802b0bea066c20087c880973d2c1f687c9192a280201fc4cd0a5d00ce019803f1262012c01f89310066014c3c3803c80a705cc231820d00a600ca025ce8710cd00fe01f8493125500fe01980291262121c01e803f125100ce023893280433b5c292401780aa00840258017005224f4019808080ab012c00b805500d224f202ac04b002e24dc0258017004211ec49c853d00fa24d2025c11b006700840198ea5002e0efc38889390af632a402a88688067005c49a8e730041005e01080331f4200b403580170066008424f8787146d00ce025806b004208f4019801706de226200bc021047a005c12e804b04b6017c014808b02d201645f8406b80d2124c24c8099005a008429e8ea3146101a600b802100d2145c38e40699bb60086023802080af0a0c0f1802c8043005c02b80211c9a3a8406683b70699008602b883911ce093c0108a3902be270c26285290d02199418e8a430322379c2298301034d015e010801700d201ac4f981e50d2e21b402b406b91ce01a44e1802114721314294801707e601ac52280311df624fa035c04b113a01a447380171386008451c84c50a52133477d854d127d01a600b8df7004228e44e1806913e60a1c750815d11ce13142948017113a14e40f68a3300d619843328c550eba24fc08d8a430876098c2c48a45043a38da035c0211472114c521406982c2005c0f28057802e28cc05980c08043005c1a580211072239c521819100e22914269824f08fe270c0ed80571d4209a46aa8df10cf213a202bc83911ce290c0c8847f002e10cc115811b02ba068449f402180e2291452184d31072239c127852b09fe27cc01080451139012e6fb801780d201e47398079004a01fc047807900d2012c752801700d614a403787f11d06015c02c8225122d01be032808d1061012e03f80170096026c0498833126e0f344f781d90a5601bc63440938126026c04780a507ea12044f840a580fe023424088348137009403c408f80f2005c3da8779011e1d9474384930f71023e03f875703b2005c3da84c70a5201e4034804b1cd2120463484070f6e3a940e881d300c901fe03c8069002e01fc047889900d6015451a408f80d63a1c51b8487146901fe03f808f0133124c2408a3c8127120449c408f80f201a4049808f047a2a1a049c23b1511023e03c808f004a1012047c4cd1d0e023a03fc07900d204bc29e8ea500fe3a1c68784cd080a023e67582f70eb101fe03c80691d4a0ea44de806900f214a475284c500fe1ecc32d8a3080ff04bc249893c80f3005c023804b147214a403c893f011e39244e184c50d02199403f80f313e60df41878a4280ff011c4e18017147214a43dd883902be01fc1ae408f808e01e449f827d008e01e449f8017147201a404781e906f9023e0238017147220e40af85290f7608944e1407f91ce06445214079808e005c51c85290f7601e441c815f0a3e270a03cc047002e28e4034837d148612e42668529009628cc63881e303ae0a146344069805a) (q (ReplayFast.packedGroup 6 0x43c02d803b050e01e201dc0470d3218fc340862b0cce1a94302806b00a201bc26d80910076000a028c4cd18d209846a7800303ae13442bf803b09ee0244192839700f1008e0108001000637dc0284001800237dc00080050042113c0f884cd008e012c08786670c0a008c02f889b03ae31c406040238042113c0f880230002043c023804b054e01547aa80ec80ab0a9c08286990c7e1724002844f0016065c19f84db0242024403681231a5a01ec14480630b42191405440018042113c0118001021e07c4023800b032e019c02a809d0712006a02ac33f00d201543b884071c6201ca034c04b03da0e2429c805f01ea318421d808680cf01fc1c480c080030084011844f03e201440708065008e045412686670c0a000404b40519bae3e943d14023804200ec0118051004200ec0614051801a008401d80e10042113c0058047049a003c3058feb019500ee028857f00ea370a010c0470076012c0868069001607c403380770192023c143815f004101de03481f10076043402580470cce181403b80b704ca016a03bc04700760434025806903e2199c302800b00ce01f406a80891fd601da044c047050e008203ec5610bd6199c302826500fa3632033c0dd013600dc033801a80d3004c011803b008e01a400980e080d3004c086852b0126012c333860504ca000a01dc047002e041c01d80690996004c49780650826033c0448fcb0202008c2958d67000501a600580a103e2011c01d8539020e034433385610bde18142ff80691dde31a403b81811e6501a6071808f1fae003201dc0690a5607c404d806b006e027426581f3019e00340ae803a80d3041c077800b0142034403440a1813601ac050803681df041c009806500d1034603283f300260354064807900160286050800c80d301a46fb806e80d3011c333860500d209940684047808e03e2075c013012500d60b48e1d195e0182010c0350019007600e802500420256039800a804303ac063865f08aa0a5414e849b0ace00740128345012a00bc2a1802081d7031c24d856d074a116c1168356803b10cc06380eb004a0e8464f801d01de03cc08640ef81de057432881f902e903be1d08c9f004a002c0178439003a03f41a280ef04fe3d4a077c04b02a903ae1d08d470ace352c14c834501d635d2068cdf7014902be06e80c50a5600c204bc0c3004614ac19f80d0802f025c200840307d603840618003004614ac057877301260d2c00b800a815f1314264800b0696024a04bc401012d027e1a5800a812f027c0704017802e0cfc2628401022a14a41f580af0c160344000c40d081603c407080971136077c00040d198ca003205ac481005d02ce0818c6880d337dc03440b1818a078406440ad80c23b0c038407d80ee017403c402780fa009a055c04300fa0db2054c2b301dd00b615d802c814f0b5c0164095891a00b2046c4910059005e1fe801680fb0fec00b407587f2005a028c559002d01361f781c08097044407f823f01ed00ae08d808101160014265807f01c2030403a853904aa024c77781d90c0a181c2f385f101ee030c33383230a0605741088e5b00a10036015800d017a0232006c0d1009a00ac046800d014e002c2628529012a02b405480b5009602341b18017054e01f204ac02b011a002c05580b50096033404a824a8157013405981e1098a14a412a83f718d1023608e80b501a2023405880ab09b9047605580ad0102047400584330055047605580ad009a02cc04681dd04a6097c30580d1005602bc02583ef002e124401683b31e9d02ae05480b5011a0344055804a816300ac02680b30866002c0ec838c81570fdc02680b304a6004c00580af0bd61aaa054c02b09f2012a015c02b01f200ac023c4b500ea0462015c02b011a02c4295804700fa013405982530cce18141324047808e02c2015c0b10056011e1f980d0805702c402680b300fa00ac00b852b006202b41b1804a8057012c015804701fa004c07d4047809a02cc015808d04a602c41f6852b0cce1814132807c805701f405883ed0a560134059824d008e02d420080a9015600ac70980a7000a3aac01880ac8153065c02680b3015200ac043c1ed0a720934333869319d23dec04b85ef19da103420580870422052c6214047832e02c40158105009a02cc12683ed0a5602a4238834f0d261034205860519da189c122814d18d23fa4775400b808e002a00ac047002900ae023802a80a3011c0284119808e17b208bc0470bad044e02385ac8223011c2d5410f808e15aa086c0470905042e02382aa8213011c28d4107808e14c2081c0470bbd03fe0238e1e81fb011c74740fb808e206207cc0471cad03de0238e3e81eb011c36240f1808e1cda077c047073903b602389ea81d3011c51540e7808e2382072c0471435038e02388be81c3011c4a340df808e256206ec04713690366023888481ab011c40e40d3808e26ea068c04713bd0326023891c818b011c4f040c3808e2732060c0470f8502e602387d2816f011c3b040b5808e1f42059c04712ad02c60238a08815b011c53440ab808e22ba054c0470e95029e0238a28814b011c437409d808e223204dc047104d026602388548127011c420408f808e1fea046c04710a5022e0238a5480ff011c452407d808e23fa03cc04711a501de02387ea80e3011c480406f808e) (ReplayFast.packedGroup 5 0x14a40018001003a0054025810f0012384c06981e30019005600080bb0129004604a80010776031c055400f80020334201803902610036000801d01ca0eec0638e89015500260048003021e042c025800d001614a4000801d1c2603a401880e6801b044c00080430216002c294804b1e4e00c404540098006002c00080df002a0232003c009001a03f4001810d0096002c2948001003a1a04315800f0066017c06485371c26017467480e1080e015c00382eb0d41003e02580fd001614a43b9400d81fa000c086804b001614a4000801d00b214dc67481390125002607e8003021a012c0058529001202cc04740098a52012c340831d0006002406280df0d5602e2004c04b0a52000c659805f09ea0322003c043004d000e07980018002003c0014001800e00bc000811b09aa08e4008820318ce036c0244007890e000e00380090006000408d82030826002c26a80b48007001c00480170002046c178801b0032019403f80930022319c0f8800303da056c006401b80020964558401795820002003c007002e02e41288070802f000437f808a801308e40004007818a003402980070016032c0ae800106e23ddc003c0530a56011c06283f30002002400b8099000e14cc62f80b902ba3bea00bc04700a614ac06283f30ac216440008ee102d200bc7a380ac8013075c006804700a614ac06283f30d0219b42b085ff002e026400480711fae035c0304007800e0032004c0990012003200bc00d008e133c7708169005e007c02081ba801300bc0048007832201c2000c0470002005c025800700a6037c05c852b04aa006c038834f0ac218142ff8c69018a0034010800b099e00d2010c1870195006e0238001002e012c00380530172037c12a852b022e31a2007c4930015001e00780070191003e0038079002e012c0238001015d001e00680070002042401b801700360954025804700d607840278030800f0034007852b002e043c02580070109003e071800d008e005c295804b021e001c007875f0d4a17fc336802109a6098c728804d0aee142429b82eb080e091401f80328043005c02580470061005e6fb8001008e005c010806b00e214ac0f08023020e31a41f980788047000400b803b00e100860718017802e0004023802101be00dc052852b004600ec0478267020202fc095403b8926027a011c03707e60322010c001008e0084030809d0a5600c41f980d880430084032824d000202fc1a981011dd217dc302825f01620fcc05180528043096c0008017008e008405f804700460d2c0f84023849a39846b34021820607ac3e240018042113c00581f1000201ac07180230096))) (q (ReplayFast.packedGroup 2 0x260538c0e800b38cc00240078e620002001c1e7047a00060008007017a002400080070006004c0078433018613240154009800e03ac001c00b01f6000c007810d0096199c004860501be3bbc04c400b800e000400181eb0206011404140098002001c2198080800f002400780070013046400880950016) (q (ReplayFast.packedGroup 1 0x3419c8008801b00040018add0052302c016829f1811002e0008557078a2774608800b000e106c609800d06ee302a006c03d090e2862005c5510001) (ReplayFast.packedGroup 0 0x411e8001000a000400184f11ce6096a001c001004a001c005800315ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22085 : (runProg 6 (evenMask 217) (s22085,get4 s22085 0) p22085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h48 h52 h63 h64 h76 h80 h84 h87 h90 h93 h94 h99 h102 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s22085 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5249,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z1328 90),Z5777,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u126 Z2390 126),(R Z7717 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3613⟩,⟨⟨(R u7 Z339 7),Z5452,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1723,(R Z6136 u31 31),Z1723,Z1723⟩,(R u52 (R u20 Z2670 20) 52),Z3840⟩,⟨⟨Z599,(R Z5584 u93 93),Z599,Z599⟩,⟨Z1931,Z6905,Z1931,Z1931⟩,(R u57 Z2936 57),Z4507⟩,⟨⟨(R u52 (R u20 Z977 20) 52),Z5677,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z2207,(R (R Z7258 u31 31) u99 99),Z2207,Z2207⟩,(R u126 Z3305 126),Z4989⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5270 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1386,Z5805,Z1386,Z1386⟩,⟨Z2482,(R (R Z7753 u28 28) u99 99),Z2482,Z2482⟩,Z3661⟩,⟨⟨(R u65 Z428 65),(R Z5489 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1760 u102 102),(R Z6493 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u52 (R u20 Z2686 20) 52),Z3880⟩,⟨⟨Z675,(R Z5610 u48 48),Z675,Z675⟩,⟨(R u7 Z1996 7),Z6965,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2962 121),Z4615⟩,⟨⟨Z1098,Z5699,Z1098,Z1098⟩,⟨Z2270,(R Z7362 u31 31),Z2270,Z2270⟩,Z3375,Z5013⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5296 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1464,(R Z5832 u117 117),Z1464,Z1464⟩,(R u121 Z2541 121),Z3722⟩,⟨⟨(R u76 Z479 76),(R (R Z5521 u93 93) u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1825,(R Z6588 u31 31),Z1825,Z1825⟩,(R u62 Z2786 62),(R Z4107 u117 117)⟩,⟨⟨Z772,(R Z5632 u48 48),Z772,Z772⟩,⟨(R u57 Z2095 57),(R Z7044 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3048 121),Z4687⟩,⟨⟨(R Z1128 u94 94),(R Z5729 u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u76 Z2286 76),Z7521,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3430,(R Z5039 u48 48)⟩⟩,⟨⟨⟨Z269,(R Z5429 u93 93),Z269,Z269⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5860,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,(R (R Z2612 u116 116) u122 122),Z3775⟩,⟨⟨(R u76 Z574 76),(R Z5557 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1862,(R (R Z6841 u28 28) u99 99),Z1862,Z1862⟩,Z2878,(R Z4415 u93 93)⟩,⟨⟨(R u90 Z895 90),(R Z5657 u102 102),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2161,(R (R Z7193 u31 31) u80 80),Z2161,Z2161⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z4935⟩,⟨⟨(R u20 Z1200 20),(R Z5750 u102 102),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2342,(R Z7612 u99 99),Z2342,Z2342⟩,Z3524,(R Z5227 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5254 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5784 u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u63 Z2413 63),(R (R Z7733 u28 28) u31 31),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3617⟩,⟨⟨(R u7 Z343 7),Z5467,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1732,Z6248,Z1732,Z1732⟩,(R u52 Z2674 52),Z3860⟩,⟨⟨Z632,Z5590,Z632,Z632⟩,⟨Z1947,Z6916,Z1947,Z1947⟩,(R u57 Z2941 57),(R Z4535 u102 102)⟩,⟨⟨(R u52 (R u20 Z986 20) 52),Z5682,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R Z2237 u99 99),(R Z7262 u31 31),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3319,Z4994⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5278 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1391,(R Z5812 u117 117),Z1391,Z1391⟩,⟨Z2497,(R (R Z7778 u31 31) u99 99),Z2497,Z2497⟩,Z3674⟩,⟨⟨Z440,Z5497,Z440,Z440⟩,⟨(R Z1764 u102 102),(R (R Z6536 u28 28) u31 31),(R Z1764 u102 102),(R Z1764 u102 102)⟩,Z2735,Z3884⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5618 u48 48),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z2052 u48 48),(R Z6975 u99 99),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4635 u117 117)⟩,⟨⟨Z1102,Z5705,Z1102,Z1102⟩,⟨Z2274,(R (R Z7434 u28 28) u80 80),Z2274,Z2274⟩,Z3384,Z5019⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5301,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1472 u61 61),(R Z5840 u48 48),(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2560,Z3732⟩,⟨⟨(R u90 Z483 90),(R Z5526 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1829,(R Z6652 u99 99),Z1829,Z1829⟩,(R u62 Z2792 62),Z4203⟩,⟨⟨(R u1 Z817 1),Z5638,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2117 121),(R Z7059 u31 31),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3071,(R Z4711 u117 117)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R (R Z5734 u48 48) u102 102) u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2295,Z7587,Z2295,Z2295⟩,Z3456,Z5045⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5435,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5869 u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u52 Z2623 52),Z3801⟩,⟨⟨(R u76 Z581 76),(R (R Z5566 u48 48) u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R Z6849 u31 31) u99 99),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,(R Z2902 u64 64),Z4439⟩,⟨⟨(R u90 Z908 90),(R Z5661 u102 102),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2180,(R Z7217 u28 28),Z2180,Z2180⟩,(R u126 Z3201 126),Z4964⟩,⟨⟨Z1223,Z5758,Z1223,Z1223⟩,⟨Z2347,(R (R Z7643 u28 28) u31 31),Z2347,Z2347⟩,Z3531,(R Z5232 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5260 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5794,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2423 u48 48),(R (R Z7737 u28 28) u31 31),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3637⟩,⟨⟨(R u1 Z395 1),Z5476,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1740,Z6272,Z1740,Z1740⟩,(R u52 Z2678 52),Z3868⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5594 u117 117),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u7 Z1981 7),Z6921,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2954 121),Z4571⟩,⟨⟨Z1032,(R (R Z5689 u48 48) u117 117),Z1032,Z1032⟩,⟨Z2242,(R (R Z7298 u31 31) u80 80),Z2242,Z2242⟩,Z3339,(R Z4998 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5285 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1424 90),(R Z5820 u48 48),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2504 u80 80),(R Z7787 u31 31),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3690⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z5506,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1790,(R Z6572 u31 31),Z1790,Z1790⟩,(R Z2744 u61 61),Z4063⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5622,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z2077 u102 102) u103 103),(R (R Z6992 u28 28) u31 31),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,(R u57 Z3021 57),(R Z4655 u48 48)⟩,⟨⟨Z1109,(R (R Z5713 u102 102) u117 117),Z1109,Z1109⟩,⟨(R u76 Z2278 76),(R (R (R Z7454 u31 31) u80 80) u99 99),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3390,Z5026⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5307 u117 117),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u62 Z1510 62),(R (R Z5847 u48 48) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u52 Z2576 52),Z3738⟩,⟨⟨Z493,(R (R (R Z5535 u48 48) u93 93) u102 102),Z493,Z493⟩,⟨(R u52 Z1834 52),(R Z6808 u28 28),(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2825,Z4319⟩,⟨⟨(R u65 Z843 65),(R Z5643 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2125 121),(R (R Z7128 u28 28) u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3119 u116 116) u122 122),(R Z4923 u93 93)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5739 u102 102) u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2319 u61 61),(R Z7591 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3471,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5443 u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u1 Z1672 1),Z5988,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2661 u116 116),Z3809⟩,⟨⟨(R u76 Z588 76),(R (R Z5570 u48 48) u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1897,Z6859,Z1897,Z1897⟩,(R Z2925 u116 116),(R Z4455 u117 117)⟩,⟨⟨Z917,Z5667,Z917,Z917⟩,⟨(R Z2187 u122 122),Z7240,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4972 u48 48) u93 93)⟩,⟨⟨(R u57 Z1254 57),Z5763,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 Z2358 62),(R (R Z7688 u28 28) u31 31),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3575,Z5239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5264 u102 102) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1367 u31 31),(R Z5799 u48 48),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z7743 u28 28),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3645⟩,⟨⟨(R u65 Z418 65),Z5482,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1753,(R Z6412 u28 28),Z1753,Z1753⟩,(R u52 (R u20 Z2682 20) 52),Z3876⟩,⟨⟨Z654,(R (R Z5601 u48 48) u102 102),Z654,Z654⟩,⟨(R u7 Z1990 7),(R (R Z6937 u31 31) u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2958 121),Z4583⟩,⟨⟨Z1079,(R Z5694 u117 117),Z1079,Z1079⟩,⟨Z2256,Z7337,Z2256,Z2256⟩,Z3353,(R (R Z5005 u48 48) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5290,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5826,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u57 Z2509 57),(R Z7799 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3707⟩,⟨⟨(R u90 Z472 90),(R Z5515 u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u52 Z1821 52),(R Z6580 u31 31),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u62 Z2777 62),Z4087⟩,⟨⟨(R u7 Z716 7),Z5627,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z7003 u31 31),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4667 u48 48)⟩,⟨⟨Z1121,(R Z5722 u102 102),Z1121,Z1121⟩,⟨Z2282,(R Z7482 u80 80),Z2282,Z2282⟩,Z3417,Z5033⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5423 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 Z1584 87),Z5854,(R u87 Z1584 87),(R u87 Z1584 87)⟩,(R (R Z2607 u116 116) u122 122),Z3754⟩,⟨⟨(R u76 Z523 76),(R Z5549 u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u52 Z1838 52),(R Z6832 u99 99),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u63 Z2839 63),(R (R Z4379 u93 93) u102 102)⟩,⟨⟨(R u65 Z854 65),Z5650,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2136,(R Z7179 u31 31),Z2136,Z2136⟩,(R u126 (R u121 Z3156 121) 126),Z4931⟩,⟨⟨(R u20 Z1193 20),(R Z5744 u102 102),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2325,(R Z7596 u28 28),Z2325,Z2325⟩,Z3510,Z5219⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5447 u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1703 65),Z6016,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2665 u99 99),Z3827⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5575 u93 93),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z6890,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,(R Z2929 u116 116),Z4491⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5673 u48 48),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2196,Z7247,Z2196,Z2196⟩,(R u126 Z3301 126),Z4983⟩,⟨⟨(R u121 Z1276 121),(R (R Z5770 u48 48) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2377 126),(R Z7700 u31 31),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3593,Z5244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5251 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5780,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u126 Z2393 126),Z7719,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3614⟩,⟨⟨(R u7 Z340 7),(R (R Z5457 u48 48) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1724,Z6184,Z1724,Z1724⟩,(R u52 Z2671 52),Z3854⟩,⟨⟨Z605,(R Z5587 u102 102),Z605,Z605⟩,⟨Z1937,Z6906,Z1937,Z1937⟩,(R u57 Z2937 57),(R Z4523 u102 102)⟩,⟨⟨(R u52 (R u20 Z980 20) 52),Z5678,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z2212,(R Z7259 u31 31),Z2212,Z2212⟩,(R u126 Z3306 126),(R Z4991 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5273 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1387,Z5808,Z1387,Z1387⟩,⟨Z2485,(R Z7759 u28 28),Z2485,Z2485⟩,Z3663⟩,⟨⟨(R u65 Z430 65),(R Z5491 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1761 u102 102),(R Z6496 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u52 Z2687 52),Z3881⟩,⟨⟨Z677,Z5612,Z677,Z677⟩,⟨(R u7 Z1997 7),Z6970,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2963 121),(R Z4623 u48 48)⟩,⟨⟨Z1099,Z5700,Z1099,Z1099⟩,⟨Z2271,(R Z7364 u31 31),Z2271,Z2271⟩,Z3376,(R Z5014 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5298,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5833 u117 117),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u121 Z2542 121),Z3725⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5522 u93 93),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u52 Z1826 52),(R Z6592 u31 31),(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u62 Z2787 62),Z4111⟩,⟨⟨(R Z779 u12 12),(R Z5633 u48 48),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u57 Z2099 57),Z7045,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3058 121),(R Z4695 u117 117)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5730 u102 102),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u76 Z2287 76),(R Z7568 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3443,(R Z5040 u48 48)⟩⟩,⟨⟨⟨Z270,Z5431,Z270,Z270⟩,⟨Z1637,(R Z5863 u117 117),Z1637,Z1637⟩,Z2613,Z3778⟩,⟨⟨(R u76 Z575 76),(R Z5560 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z6843 u28 28),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,(R u52 Z2884 52),(R Z4427 u102 102)⟩,⟨⟨Z897,(R Z5658 u102 102),Z897,Z897⟩,⟨Z2171,(R Z7194 u80 80),Z2171,Z2171⟩,(R u126 Z3195 126),Z4954⟩,⟨⟨(R u87 Z1210 87),(R Z5754 u48 48),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2344,Z7619,Z2344,Z2344⟩,Z3525,(R (R Z5228 u48 48) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5255,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5786,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u63 Z2415 63),(R (R (R Z7734 u28 28) u31 31) u99 99),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3619⟩,⟨⟨(R u7 Z344 7),Z5470,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1734,(R Z6256 u28 28),Z1734,Z1734⟩,(R u52 (R u20 Z2675 20) 52),Z3861⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5591 u48 48),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1948,Z6918,Z1948,Z1948⟩,(R u57 Z2945 57),(R (R Z4539 u102 102) u117 117)⟩,⟨⟨(R u52 (R u20 Z989 20) 52),Z5685,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z2238,(R Z7264 u31 31),Z2238,Z2238⟩,Z3322,(R Z4995 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5280,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1393,Z5814,Z1393,Z1393⟩,⟨Z2501,(R (R Z7779 u31 31) u99 99),Z2501,Z2501⟩,Z3675⟩,⟨⟨Z447,Z5500,Z447,Z447⟩,⟨Z1773,(R Z6548 u28 28),Z1773,Z1773⟩,(R Z2740 u61 61),Z3885⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5619,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z2053,Z6976,Z2053,Z2053⟩,(R u62 (R u57 Z2971 57) 62),Z4639⟩,⟨⟨Z1105,(R Z5708 u102 102),Z1105,Z1105⟩,⟨(R u76 Z2275 76),(R (R Z7435 u31 31) u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3385,Z5021⟩⟩,⟨⟨⟨Z141,(R Z5303 u117 117),Z141,Z141⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5841 u48 48),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R u52 Z2561 52),Z3733⟩,⟨⟨Z484,(R Z5527 u93 93),Z484,Z484⟩,⟨Z1831,Z6672,Z1831,Z1831⟩,(R u126 Z2809 126),(R Z4227 u48 48)⟩,⟨⟨(R u1 Z823 1),(R Z5639 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2119 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u52 Z3079 52),(R Z4713 u117 117)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5735 u48 48) u102 102),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2310,(R (R Z7588 u28 28) u31 31),Z2310,Z2310⟩,Z3458,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5436 u48 48),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1659,Z5874,Z1659,Z1659⟩,Z2625,Z3803⟩,⟨⟨(R u76 Z582 76),(R (R Z5567 u48 48) u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1871,(R Z6851 u31 31),Z1871,Z1871⟩,Z2907,(R Z4443 u48 48)⟩,⟨⟨Z909,Z5664,Z909,Z909⟩,⟨(R Z2183 u122 122),(R Z7229 u31 31),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u126 Z3202 126),(R Z4966 u93 93)⟩,⟨⟨(R (R Z1234 u72 72) u84 84),Z5759,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2348,(R Z7655 u31 31),Z2348,Z2348⟩,Z3534,(R Z5233 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5261 u48 48) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5796 u48 48),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2428,(R (R Z7738 u28 28) u31 31),Z2428,Z2428⟩,Z3641⟩,⟨⟨(R u1 Z396 1),(R Z5477 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1741,Z6292,Z1741,Z1741⟩,(R u52 (R u20 Z2679 20) 52),Z3873⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z5595,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u7 Z1984 7),(R Z6922 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2955 121),(R Z4575 u117 117)⟩,⟨⟨(R Z1046 u23 23),(R Z5690 u48 48),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2244,(R Z7322 u28 28),Z2244,Z2244⟩,Z3341,Z4999⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5286,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u76 Z1426 76),(R Z5821 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2505 u80 80),(R Z7790 u31 31),(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3691⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z5509 u93 93),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1818,(R (R Z6573 u31 31) u99 99),Z1818,Z1818⟩,(R Z2745 u61 61),(R Z4067 u93 93)⟩,⟨⟨(R u7 Z707 7),Z5623,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z6993 u28 28),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,(R u57 Z3022 57),(R (R Z4659 u48 48) u117 117)⟩,⟨⟨Z1112,(R Z5714 u102 102),Z1112,Z1112⟩,⟨Z2279,(R (R Z7455 u31 31) u80 80),Z2279,Z2279⟩,Z3412,(R Z5029 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5308 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u62 Z1515 62),(R (R Z5848 u48 48) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2585,Z3739⟩,⟨⟨(R Z514 u12 12),(R (R Z5540 u93 93) u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u52 Z1835 52),(R Z6811 u99 99),(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u63 Z2827 63),(R Z4343 u48 48)⟩,⟨⟨(R u65 Z845 65),Z5644,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2126 121),(R Z7137 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3120 u122 122),Z4924⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z5740 u102 102),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R Z2320 u61 61),(R Z7592 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3472,Z5054⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5444,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u65 Z1692 65),(R Z5992 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2662 u99 99) u116 116),Z3823⟩,⟨⟨(R u76 Z592 76),(R Z5572 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z6865 u99 99),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,(R Z2926 u116 116),Z4459⟩,⟨⟨(R u20 Z926 20),(R Z5668 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2188 u122 122),(R Z7241 u99 99),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z4976 u93 93)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z5766,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u62 Z2365 62),(R (R Z7690 u28 28) u99 99),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3579,(R Z5240 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5265 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1369,(R Z5800 u48 48),Z1369,Z1369⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z7744 u28 28),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3647⟩,⟨⟨(R u65 Z422 65),(R Z5484 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1754,(R Z6416 u31 31),Z1754,Z1754⟩,(R u52 Z2683 52),Z3877⟩,⟨⟨Z656,(R Z5605 u102 102),Z656,Z656⟩,⟨(R u7 Z1992 7),Z6953,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2959 121),(R Z4595 u48 48)⟩,⟨⟨Z1080,Z5695,Z1080,Z1080⟩,⟨(R (R Z2264 u12 12) u48 48),Z7342,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3355,(R Z5009 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5292 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1433 90),(R Z5828 u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u57 Z2512 57),(R Z7819 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3708⟩,⟨⟨Z473,(R (R Z5517 u93 93) u117 117),Z473,Z473⟩,⟨Z1822,(R Z6581 u31 31),Z1822,Z1822⟩,(R u62 Z2780 62),Z4091⟩,⟨⟨(R u7 Z720 7),(R Z5628 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2083,(R Z7008 u31 31),Z2083,Z2083⟩,(R u57 Z3032 57),Z4675⟩,⟨⟨(R Z1124 u94 94),(R Z5723 u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u76 Z2283 76),(R Z7491 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3422,Z5034⟩⟩,⟨⟨⟨Z247,(R (R Z5424 u48 48) u93 93),Z247,Z247⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5855,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R (R Z2608 u116 116) u122 122),Z3756⟩,⟨⟨(R u76 Z529 76),(R (R Z5552 u48 48) u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1855,Z6838,Z1855,Z1855⟩,(R Z2848 u23 23),(R Z4403 u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z5653 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2151,Z7187,Z2151,Z2151⟩,(R u62 Z3191 62),Z4932⟩,⟨⟨(R u20 Z1195 20),(R Z5745 u102 102),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2334,(R (R Z7598 u31 31) u99 99),Z2334,Z2334⟩,Z3517,Z5220⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5448,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1704 65),Z6056,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 Z2667 52),Z3830⟩,⟨⟨(R u76 Z596 76),(R (R Z5577 u93 93) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6891 u28 28),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R Z2930 u116 116),Z4495⟩,⟨⟨(R u20 Z971 20),Z5674,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2198,(R (R Z7248 u28 28) u31 31),Z2198,Z2198⟩,(R u126 Z3302 126),(R Z4984 u48 48)⟩,⟨⟨(R u121 Z1277 121),(R Z5771 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2380 126),(R Z7701 u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3594,Z5245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5252,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5781,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2396 u102 102),Z7722,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3615⟩,⟨⟨(R u7 Z341 7),(R Z5462 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1726,(R Z6200 u31 31),Z1726,Z1726⟩,(R u52 Z2672 52),Z3858⟩,⟨⟨Z609,Z5588,Z609,Z609⟩,⟨Z1939,(R Z6908 u31 31),Z1939,Z1939⟩,(R u57 Z2939 57),(R (R Z4527 u48 48) u102 102)⟩,⟨⟨(R u20 Z982 20),(R Z5680 u48 48),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2222,(R Z7260 u31 31),Z2222,Z2222⟩,Z3317,Z4992⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5274,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1389,Z5809,Z1389,Z1389⟩,⟨Z2488,(R Z7762 u28 28),Z2488,Z2488⟩,Z3671⟩,⟨⟨(R u65 Z431 65),(R Z5492 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1762,(R Z6497 u31 31),Z1762,Z1762⟩,Z2723,Z3882⟩,⟨⟨Z683,Z5614,Z683,Z683⟩,⟨Z2030,(R Z6972 u28 28),Z2030,Z2030⟩,(R (R u121 Z2964 121) u122 122),Z4627⟩,⟨⟨Z1100,(R Z5702 u117 117),Z1100,Z1100⟩,⟨(R u76 Z2272 76),(R (R Z7413 u28 28) u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3380,Z5015⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5299 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5835,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u121 Z2547 121),Z3727⟩,⟨⟨(R u76 Z481 76),(R Z5523 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1827,(R Z6600 u31 31),Z1827,Z1827⟩,(R u62 Z2789 62),Z4113⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z5634 u48 48) u117 117),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u121 Z2112 121),Z7052,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3059 121),Z4699⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5732 u48 48) u102 102),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u76 Z2288 76),(R Z7578 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3445,(R Z5043 u117 117)⟩⟩,⟨⟨⟨Z290,Z5433,Z290,Z290⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5864 u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u52 Z2619 52),Z3780⟩,⟨⟨(R u76 Z576 76),(R Z5561 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1866 u99 99),(R Z6844 u28 28),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u52 Z2885 52),Z4431⟩,⟨⟨(R u90 Z899 90),(R (R Z5659 u102 102) u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2173,(R (R Z7195 u80 80) u99 99),Z2173,Z2173⟩,(R u126 Z3197 126),Z4958⟩,⟨⟨(R u87 Z1212 87),Z5756,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2345,Z7622,Z2345,Z2345⟩,Z3527,(R Z5229 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5256,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1341,Z5791,Z1341,Z1341⟩,⟨(R u63 Z2417 63),(R (R Z7735 u28 28) u31 31),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3620⟩,⟨⟨(R u1 Z389 1),Z5471,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1735,(R Z6260 u31 31),Z1735,Z1735⟩,(R u52 (R u20 Z2676 20) 52),Z3864⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5592,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1949,Z6919,Z1949,Z1949⟩,(R u57 Z2947 57),(R Z4547 u102 102)⟩,⟨⟨(R (R u20 Z991 20) u28 28),(R Z5687 u48 48),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R Z2239 u99 99),Z7269,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3328,Z4996⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5282,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1421 90),(R Z5817 u48 48),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2502 u80 80),(R (R Z7781 u31 31) u99 99),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3677⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5503 u117 117),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1787,(R Z6565 u28 28),Z1787,Z1787⟩,(R Z2741 u61 61),Z3886⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5620,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z2055 u48 48),Z6986,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3018,Z4643⟩,⟨⟨Z1106,(R Z5709 u102 102),Z1106,Z1106⟩,⟨Z2276,(R Z7439 u80 80),Z2276,Z2276⟩,Z3386,(R Z5022 u48 48)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5304,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u62 Z1504 62),(R Z5844 u48 48),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u52 Z2563 52),Z3735⟩,⟨⟨(R u90 Z485 90),(R Z5529 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u52 Z1832 52),(R Z6796 u28 28),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u126 Z2813 126),Z4235⟩,⟨⟨(R u1 Z828 1),Z5640,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u121 Z2121 121),(R (R Z7073 u31 31) u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3094 u28 28) u64 64),(R Z4715 u117 117)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5736 u48 48) u102 102),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z2316 u61 61),(R Z7589 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3469,Z5048⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5439 u117 117),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u1 Z1663 1),(R Z5918 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2632,Z3806⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5568 u48 48) u93 93) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1879,(R Z6852 u31 31),Z1879,Z1879⟩,Z2912,Z4447⟩,⟨⟨(R u90 Z910 90),(R Z5665 u48 48),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z2185 u122 122),Z7237,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u126 Z3207 126),(R Z4967 u93 93)⟩,⟨⟨(R u57 Z1248 57),(R Z5761 u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2354 62),(R Z7656 u31 31),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3572,Z5235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5262 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1365 u28 28),(R Z5797 u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z7740 u28 28) u31 31),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3642⟩,⟨⟨(R u1 Z398 1),Z5478,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1746,(R (R Z6316 u31 31) u80 80),Z1746,Z1746⟩,(R u52 Z2680 52),Z3874⟩,⟨⟨Z652,Z5596,Z652,Z652⟩,⟨(R u7 Z1986 7),(R Z6923 u31 31),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2956 121),Z4577⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5691 u48 48),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2245,(R Z7334 u31 31),Z2245,Z2245⟩,Z3351,Z5000⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5287,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1427,Z5823,Z1427,Z1427⟩,⟨(R Z2506 u80 80),(R Z7791 u31 31),(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3692⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5513 u93 93),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1819,(R (R Z6576 u31 31) u99 99),Z1819,Z1819⟩,Z2772,Z4071⟩,⟨⟨(R u7 Z710 7),(R Z5625 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z6995 u28 28),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4663 u48 48)⟩,⟨⟨Z1114,(R Z5715 u102 102),Z1114,Z1114⟩,⟨Z2280,(R (R Z7456 u31 31) u80 80),Z2280,Z2280⟩,Z3413,Z5030⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5310,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u62 Z1516 62),(R Z5850 u48 48),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2596,Z3741⟩,⟨⟨(R Z515 u12 12),(R (R Z5544 u48 48) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1836,Z6817,Z1836,Z1836⟩,(R u63 Z2830 63),(R Z4355 u117 117)⟩,⟨⟨(R u65 Z847 65),Z5645,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2128 121),(R Z7139 u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3121 u116 116) u122 122),Z4925⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z5741 u102 102),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2321 u61 61),(R Z7593 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3475,Z5210⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5445,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u65 Z1694 65),(R Z5996 u31 31),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2663 u99 99) u116 116),Z3824⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5573 u93 93) u117 117),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z6870,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,(R Z2927 u116 116),Z4463⟩,⟨⟨Z958,Z5669,Z958,Z958⟩,⟨Z2189,Z7244,Z2189,Z2189⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z4977 u93 93)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R Z5768 u48 48),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2367 62),(R Z7696 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3589,Z5241⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5266 u102 102),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1379,Z5802,Z1379,Z1379⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R Z7749 u28 28) u99 99),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3649⟩,⟨⟨(R u65 Z424 65),Z5486,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1758,(R Z6460 u31 31),Z1758,Z1758⟩,(R u52 (R u20 Z2684 20) 52),Z3878⟩,⟨⟨Z657,(R Z5606 u102 102),Z657,Z657⟩,⟨(R u7 Z1993 7),(R Z6961 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2960 121),Z4603⟩,⟨⟨Z1082,Z5696,Z1082,Z1082⟩,⟨(R (R Z2267 u12 12) u48 48),(R (R Z7353 u28 28) u31 31),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3359,(R Z5010 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5293 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5829,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u57 Z2518 57),(R Z7822 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3710⟩,⟨⟨(R u90 Z476 90),(R Z5518 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1823,(R Z6584 u31 31),Z1823,Z1823⟩,(R u62 Z2781 62),(R Z4095 u48 48)⟩,⟨⟨(R u7 Z723 7),Z5629,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z2086 57),Z7030,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3046 121),(R Z4679 u117 117)⟩,⟨⟨(R Z1126 u94 94),(R (R Z5725 u48 48) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u76 Z2284 76),Z7500,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3425,(R Z5036 u48 48)⟩⟩,⟨⟨⟨Z267,(R (R Z5427 u93 93) u117 117),Z267,Z267⟩,⟨Z1606,(R Z5857 u117 117),Z1606,Z1606⟩,(R (R Z2610 u116 116) u122 122),Z3757⟩,⟨⟨Z535,(R Z5554 u93 93),Z535,Z535⟩,⟨Z1857,(R (R Z6839 u28 28) u31 31),Z1857,Z1857⟩,(R u87 Z2858 87),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z864,(R Z5654 u102 102),Z864,Z864⟩,⟨Z2157,(R Z7190 u80 80),Z2157,Z2157⟩,(R u62 Z3192 62),(R Z4933 u117 117)⟩,⟨⟨Z1197,(R (R Z5747 u102 102) u117 117),Z1197,Z1197⟩,⟨Z2336,(R Z7599 u31 31),Z2336,Z2336⟩,Z3519,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5450 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1706 u99 99),Z6057,(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u52 Z2668 52),Z3833⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5579 u93 93),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1925,(R Z6892 u31 31),Z1925,Z1925⟩,(R u57 Z2933 57),(R Z4499 u117 117)⟩,⟨⟨(R u52 (R u20 Z974 20) 52),Z5675,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z2202,(R Z7256 u28 28),Z2202,Z2202⟩,(R u126 Z3303 126),Z4985⟩,⟨⟨(R u90 Z1316 90),(R Z5772 u48 48),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u126 Z2384 126),(R Z7702 u31 31),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3595,(R Z5247 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5253,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5783 u117 117),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2401,Z7729,Z2401,Z2401⟩,Z3616⟩,⟨⟨(R u7 Z342 7),(R Z5466 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1729,Z6244,Z1729,Z1729⟩,(R u52 (R u20 Z2673 20) 52),Z3859⟩,⟨⟨Z621,Z5589,Z621,Z621⟩,⟨Z1940,Z6909,Z1940,Z1940⟩,(R u57 Z2940 57),(R Z4531 u102 102)⟩,⟨⟨(R u52 (R u20 Z983 20) 52),Z5681,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R Z2236 u99 99),(R Z7261 u31 31),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3318,Z4993⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5275,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1390,(R Z5811 u117 117),Z1390,Z1390⟩,⟨Z2491,(R (R Z7777 u31 31) u99 99),Z2491,Z2491⟩,Z3672⟩,⟨⟨Z436,Z5496,Z436,Z436⟩,⟨(R Z1763 u102 102),(R Z6500 u31 31),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2732,Z3883⟩,⟨⟨Z687,Z5615,Z687,Z687⟩,⟨Z2042,(R Z6973 u31 31),Z2042,Z2042⟩,(R u62 (R u57 Z2966 57) 62),Z4631⟩,⟨⟨Z1101,(R Z5703 u117 117),Z1101,Z1101⟩,⟨Z2273,(R Z7418 u80 80),Z2273,Z2273⟩,Z3382,Z5018⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5300,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5838 u48 48),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R u121 Z2548 121),Z3729⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5525 u48 48) u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u52 Z1828 52),(R Z6632 u99 99),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u62 Z2790 62),Z4115⟩,⟨⟨Z811,(R Z5636 u48 48),Z811,Z811⟩,⟨(R u121 Z2115 121),(R Z7058 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3060 121),Z4703⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5733 u48 48) u102 102),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2289,(R Z7581 u99 99),Z2289,Z2289⟩,Z3451,Z5044⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5434,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5866,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u52 Z2620 52),Z3795⟩,⟨⟨(R u76 Z580 76),(R Z5564 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z6847 u28 28),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R u52 Z2897 52),Z4435⟩,⟨⟨(R u90 Z907 90),(R Z5660 u102 102),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2177,(R Z7201 u80 80),Z2177,Z2177⟩,(R u126 Z3198 126),Z4960⟩,⟨⟨(R u87 Z1217 87),(R Z5757 u117 117),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2346,Z7626,Z2346,Z2346⟩,Z3528,(R (R Z5231 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5258 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5792 u117 117),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u63 Z2418 63),(R (R Z7736 u28 28) u31 31),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3633⟩,⟨⟨(R u1 Z392 1),(R Z5474 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1736,(R Z6268 u99 99),Z1736,Z1736⟩,(R u52 Z2677 52),Z3866⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5593,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1950,Z6920,Z1950,Z1950⟩,(R (R u57 Z2948 57) u61 61),Z4567⟩,⟨⟨Z1023,(R Z5688 u48 48),Z1023,Z1023⟩,⟨(R Z2240 u99 99),(R (R Z7297 u28 28) u80 80),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3333,Z4997⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5283,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5818 u48 48),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2503 u80 80),(R Z7783 u31 31),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3689⟩,⟨⟨(R Z462 u12 12),(R Z5504 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1788,(R Z6568 u28 28),Z1788,Z1788⟩,(R Z2743 u61 61),Z4055⟩,⟨⟨(R Z703 u94 94),(R Z5621 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z2073,Z6991,Z2073,Z2073⟩,(R u63 (R u57 Z3019 57) 63),(R Z4651 u48 48)⟩,⟨⟨Z1108,(R (R Z5710 u48 48) u102 102),Z1108,Z1108⟩,⟨(R u76 Z2277 76),(R Z7443 u80 80),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3388,Z5024⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5305,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u62 Z1509 62),(R Z5845 u48 48),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u52 Z2572 52),Z3737⟩,⟨⟨(R u90 Z486 90),(R Z5530 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1833,Z6805,Z1833,Z1833⟩,(R u126 Z2816 126),Z4247⟩,⟨⟨(R u65 Z840 65),Z5641,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2123 121),(R Z7097 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3118 u116 116) u122 122),Z4723⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z5738 u102 102),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2318 u61 61),(R (R Z7590 u28 28) u99 99),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3470,Z5049⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5441,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u1 Z1666 1),Z5984,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2660 u99 99) u116 116),Z3808⟩,⟨⟨(R u76 Z587 76),(R (R Z5569 u48 48) u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1893,(R Z6856 u99 99),Z1893,Z1893⟩,Z2914,Z4451⟩,⟨⟨(R Z913 u84 84),Z5666,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2186 u122 122),(R Z7239 u31 31),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z4971 u93 93)⟩,⟨⟨(R u57 Z1251 57),Z5762,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u62 Z2356 62),(R Z7669 u99 99),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3574,(R Z5236 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5263 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5798 u48 48) u117 117),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z7741 u28 28) u99 99),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3644⟩,⟨⟨(R u65 Z415 65),Z5479,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1752,(R Z6409 u28 28),Z1752,Z1752⟩,(R u52 (R u20 Z2681 20) 52),Z3875⟩,⟨⟨Z653,(R Z5600 u102 102),Z653,Z653⟩,⟨(R u7 Z1987 7),(R (R Z6936 u28 28) u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2957 121),Z4579⟩,⟨⟨Z1076,Z5693,Z1076,Z1076⟩,⟨Z2250,(R Z7336 u99 99),Z2250,Z2250⟩,Z3352,(R Z5004 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5289,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z1430 76),Z5825,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2507,(R Z7793 u31 31),Z2507,Z2507⟩,Z3696⟩,⟨⟨(R u76 Z470 76),(R (R Z5514 u48 48) u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1820,(R Z6577 u31 31),Z1820,Z1820⟩,(R u62 Z2774 62),Z4083⟩,⟨⟨(R u7 Z714 7),Z5626,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R Z7002 u31 31) u99 99),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4665 u48 48)⟩,⟨⟨Z1118,(R Z5720 u102 102),Z1118,Z1118⟩,⟨(R u76 Z2281 76),(R (R Z7457 u31 31) u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3415,Z5031⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5419 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u62 Z1520 62),(R Z5853 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2605,Z3752⟩,⟨⟨(R u76 Z522 76),(R Z5548 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u52 Z1837 52),(R Z6829 u28 28),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u63 Z2836 63),(R Z4371 u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z5648 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2131,(R Z7140 u31 31),Z2131,Z2131⟩,(R (R Z3123 u116 116) u122 122),Z4929⟩,⟨⟨Z1182,(R (R Z5743 u102 102) u117 117),Z1182,Z1182⟩,⟨Z2323,(R Z7594 u28 28),Z2323,Z2323⟩,Z3508,(R Z5215 u48 48)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z5446,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u65 Z1695 65),Z6008,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2664 u99 99) u116 116),Z3825⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5574 u93 93),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z6888,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,Z2928,Z4475⟩,⟨⟨(R u87 Z961 87),Z5670,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2194,Z7245,Z2194,Z2194⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z4979⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R Z5769 u48 48),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2368 62),(R (R Z7698 u31 31) u99 99),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3591,(R Z5243 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5268,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1381,Z5804,Z1381,Z1381⟩,⟨Z2481,(R (R Z7750 u28 28) u99 99),Z2481,Z2481⟩,Z3651⟩,⟨⟨(R u65 Z427 65),(R Z5488 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1759 u102 102),Z6472,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u52 (R u20 Z2685 20) 52),Z3879⟩,⟨⟨Z663,Z5608,Z663,Z663⟩,⟨(R u7 Z1995 7),(R Z6962 u31 31),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2961 121),(R Z4607 u117 117)⟩,⟨⟨Z1097,(R Z5698 u117 117),Z1097,Z1097⟩,⟨Z2269,(R Z7356 u28 28),Z2269,Z2269⟩,Z3373,Z5012⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5294 u48 48) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u76 Z1439 76),Z5830,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2535 121),(R Z7826 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3713⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5519 u93 93),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u52 Z1824 52),(R Z6585 u31 31),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u62 Z2783 62),Z4103⟩,⟨⟨Z761,Z5630,Z761,Z761⟩,⟨(R u57 Z2089 57),Z7042,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3047 121),Z4683⟩,⟨⟨(R Z1127 u94 94),(R Z5726 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2285,(R Z7512 u28 28),Z2285,Z2285⟩,Z3427,(R Z5037 u48 48)⟩⟩,⟨⟨⟨Z268,(R Z5428 u93 93),Z268,Z268⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5858 u117 117),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,(R Z2611 u122 122),Z3763⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5556 u93 93),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1859,(R Z6840 u28 28),Z1859,Z1859⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z4411 u93 93)⟩,⟨⟨(R u20 Z877 20),(R (R Z5656 u48 48) u102 102),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2159,(R Z7191 u80 80),Z2159,Z2159⟩,(R u62 Z3193 62),Z4934⟩,⟨⟨(R u20 Z1199 20),(R (R Z5748 u102 102) u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2339,(R Z7600 u31 31),Z2339,Z2339⟩,Z3521,(R Z5223 u93 93)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5451,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1712,(R Z6065 u31 31),Z1712,Z1712⟩,(R u52 Z2669 52),Z3835⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5582 u93 93) u117 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1928,(R Z6902 u80 80),Z1928,Z1928⟩,(R u57 Z2935 57),Z4505⟩,⟨⟨(R u20 Z976 20),(R Z5676 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2204,(R Z7257 u31 31),Z2204,Z2204⟩,(R u126 Z3304 126),Z4988⟩,⟨⟨(R u90 Z1322 90),Z5776,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u126 Z2386 126),(R Z7704 u31 31),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3596,Z5248⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22085 ok22085)
