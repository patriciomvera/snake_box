import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s37679 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244337) (lf 936836690403262496) (lf 90117)) (node (lf 4228112407) (lf 1035951068658057312) (lf 4228112407) (lf 4228112407)) (node (lf 4362584096) (lf 1117018059967332406) (lf 4362584096) (lf 4362584096)) (node (lf 6376054815) (lf 134702925594672) (lf 6376054815) (lf 6376054815))) (node (node (lf 1400971) (lf 1116978477548142603) (lf 118754235842608) (lf 1400971)) (node (lf 55528357404677) (lf 8486457122796149047324) (lf 55528357404677) (lf 55528357404677)) (node (lf 15503843527) (lf 9150593972437638709312) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616163) (lf 104457765781512) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 10805715085) (lf 116557561364534) (lf 10805715085) (lf 10805715085)) (node (lf 103365704237220) (lf 1035922479141011500) (lf 103365704237220) (lf 103365704237220)) (node (lf 13893198023) (lf 8486511200076538052698) (lf 13893198023) (lf 13893198023)) (node (lf 16175186128) (lf 7453250294686092181516) (lf 16175186128) (lf 16175186128))) (node (node (lf 14564139157) (lf 1116998269764829248) (lf 14564139157) (lf 14564139157)) (node (lf 279253416822489110) (lf 8486484157588052852788) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 47834326425623) (lf 1103472078725873686) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018081) (lf 7453367393773962166294) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1138823) (lf 3342667) (lf 855785095410728998) (lf 1138823)) (node (lf 53328528793629) (lf 1117019159478976523) (lf 53328528793629) (lf 53328528793629)) (node (lf 4765294659) (lf 954865381355978810) (lf 4765294659) (lf 4765294659)) (node (lf 53332622901280) (lf 16443179112) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 112711552868493) (lf 1008900883859898412) (lf 999917876880851032) (lf 112711552868493)) (node (lf 99517413499013) (lf 8855446047466539712540) (lf 99517413499013) (lf 99517413499013)) (node (lf 99739700883462732043010058) (lf 1117004865827684428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720846534) (lf 1071967769371164680) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12013723795) (lf 131950455947318) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 918833285130797108) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 9150666050922397696102) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 891789699013197836) (lf 2023603) (lf 2023603))) (node (node (lf 102815008792731) (lf 116557292945492) (lf 102815008792731) (lf 102815008792731)) (node (lf 34088820293674) (lf 102260353220662) (lf 34088820293674) (lf 34088820293674)) (node (lf 16711885013) (lf 1103486372645683226) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 7453205266386399789082) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 8781623047872106397734) (lf 1409392645)) (node (lf 12953329821) (lf 8412526031313100505116) (lf 12953329821) (lf 12953329821)) (node (lf 55530505150531) (lf 8855446063959214129210) (lf 55530505150531) (lf 55530505150531)) (node (lf 9445746397716005191840) (lf 134703462809670) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 385035) (lf 918833289358835764) (lf 999907975907491910) (lf 385035)) (node (lf 12349391012) (lf 864785690750533676) (lf 12349391012) (lf 12349391012)) (node (lf 44535388872717) (lf 1035944469373567060) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973761226) (lf 8191020978444014092300) (lf 15973761226) (lf 15973761226))) (node (node (lf 10537312403) (lf 1008908580441292858) (lf 10537312403) (lf 10537312403)) (node (lf 3557187619) (lf 7527136372163099492404) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 134704670638088) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 7453232284685629177876) (lf 974903) (lf 974903))) (node (node (lf 15944730714125) (lf 1117009263874179083) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 954875276826345526) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 1103500666699710496) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195157) (lf 999883785980215322) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 918820090991050763) (lf 8781559999676346351658) (lf 581639)) (node (lf 6644129827) (lf 8043618171436002656284) (lf 6644129827) (lf 6644129827)) (node (lf 14295801989) (lf 8855392024062220468288) (lf 14295801989) (lf 14295801989)) (node (lf 1859779) (lf 720652908340805640) (lf 1859779) (lf 1859779))) (node (node (lf 1695879) (lf 1035926879670681652) (lf 1695879) (lf 1695879)) (node (lf 12550774955) (lf 9150449846254446313516) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 9150666041026793046100) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 693631315408535564) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230220957683957892) (lf 105558888153099) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996995749) (lf 9150503893848021368884) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972254741) (lf 134699570495500) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854497302812229816) (lf 7453205264187376533526) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 103914386137229) (lf 136347495612427) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592287) (lf 123151745466422) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 1103486373450989606) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 8781650062872800903194) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3244351) (lf 7453232293481722200100) (lf 155659)) (node (lf 10805829783) (lf 1080987065200279648) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421857) (lf 7527136375461634375738) (lf 106115691421857) (lf 106115691421857)) (node (lf 123160269373646) (lf 134704133701680) (lf 123160269373646) (lf 123160269373646))) (node (node (lf 42334217707533) (lf 94561624227851) (lf 909831590682116158) (lf 42334217707533)) (node (lf 11611185315) (lf 1008892084881113116) (lf 11611185315) (lf 11611185315)) (node (lf 14564335815) (lf 8855473088855513284672) (lf 14564335815) (lf 14564335815)) (node (lf 57731273252903) (lf 111063023042568) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1204243) (lf 119852807667719) (lf 1204243) (lf 1204243)) (node (lf 103365704188044) (lf 8412697176895033917484) (lf 103365704188044) (lf 103365704188044)) (node (lf 16040714439) (lf 9150612001129799385178) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 855785093665898508) (lf 974931) (lf 974931))) (node (node (lf 972878685320429716) (lf 954875280517398604) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953526453) (lf 8486511179185817124916) (lf 12953526453) (lf 12953526453)) (node (lf 4353854987594686316566) (lf 134702523662358) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 17248821441) (lf 8781541974282720559126) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204363) (lf 3342673) (lf 7305766428382346068006) (lf 1204363)) (node (lf 53330676293661) (lf 774704901438930972) (lf 53330676293661) (lf 53330676293661)) (node (lf 6644359235) (lf 8855392020763685584954) (lf 6644359235) (lf 6644359235)) (node (lf 123710025179345) (lf 1103500668712976446) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552966797) (lf 1035922481624170540) (lf 7453376422963449479230) (lf 112711552966797)) (node (lf 8412526040113556504708) (lf 9150611967044938924060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893214411) (lf 8486511192379956658252) (lf 13893214411) (lf 13893214411)) (node (lf 1108016365720617126) (lf 5903624713299868942348) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7748434236364146507923) (lf 136348770959414) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 1008905279020384308) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353743) (lf 134700509380616) (lf 132506252353743) (lf 132506252353743)) (node (lf 1108019663920054450) (lf 909804097522712588) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120409073885339) (lf 981901273039798283) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559979) (lf 1035930175722176566) (lf 105016045559979) (lf 105016045559979)) (node (lf 2040025) (lf 1103500666297057306) (lf 2040025) (lf 2040025)) (node (lf 3293449) (lf 765696602269892634) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 9328574471) (lf 909820588183650346) (lf 4630683653)) (node (lf 123708011454621) (lf 837755296490635292) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953868503918561476612) (lf 9150620990736868098106) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859683) (lf 134703731245130) (lf 1859683) (lf 1859683))) (node (node (lf 647215) (lf 98961818288139) (lf 972888577166475338) (lf 647215)) (node (lf 1507492) (lf 1008900880973873196) (lf 1507492) (lf 1507492)) (node (lf 43985633050636) (lf 8412697198885266473044) (lf 43985633050636) (lf 43985633050636)) (node (lf 130857051963562) (lf 7010438364923710062604) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 117108525670547) (lf 1035930178205564986) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 8265006135112823734324) (lf 12550840499) (lf 12550840499)) (node (lf 5839151171) (lf 1103463281961631756) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 7453340371076686266388) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944663597068) (lf 119856096297046) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953559197) (lf 1026932871938015286) (lf 12953559197) (lf 12953559197)) (node (lf 999920078253867162) (lf 134701180649508) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277079) (lf 7453340374375221149722) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1188959098322862084) (lf 85767678558219) (lf 882809985133166640) (lf 1188959098322862084)) (node (lf 15235063971) (lf 9150422815860589019164) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 1026926274868330560) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139264549) (lf 101165136265224) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 7600842271574581133446) (lf 1080962875944468532) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 6862972516324592599178) (lf 8412634126500250615852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 1080983764853276758) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 7453205258689818394636) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044239291965446) (lf 1008911878707740736) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 103915996881045) (lf 8412670159695316156468) (lf 103915996881045) (lf 103915996881045)) (node (lf 48384216432660) (lf 1103475377126588436) (lf 48384216432660) (lf 48384216432660)) (node (lf 2105565) (lf 7453232285785140805654) (lf 2105565) (lf 2105565))) (node (node (lf 8117414157133615939732) (lf 1026940568519524363) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96111964126363120197550110) (lf 136347495612470) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034775) (lf 1103496269055787046) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 909815090625511456) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 855774093315014692) (lf 548883)) (node (lf 12819095707) (lf 1117015862219309152) (lf 12819095707) (lf 12819095707)) (node (lf 141300197695649) (lf 8265006138411358617658) (lf 141300197695649) (lf 141300197695649)) (node (lf 123160269275294) (lf 134706147213360) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 80999653353768227677749252) (lf 918828891043889196) (lf 909834889216999492) (lf 80999653353768227677749252)) (node (lf 125905692565667) (lf 1116978477548617756) (lf 125905692565667) (lf 125905692565667)) (node (lf 13960265924) (lf 8265096220299510841420) (lf 13960265924) (lf 13960265924)) (node (lf 4353927054535982596134) (lf 972881979022753800) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 5570207763) (lf 123151745204235) (lf 5570207763) (lf 5570207763)) (node (lf 4228259887) (lf 8486529189186280128556) (lf 4228259887) (lf 4228259887)) (node (lf 62127843434573) (lf 8486529217773582450784) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 101164465848332) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 1008918473160097803) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 8855464075059188760628) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769431) (lf 1103496267982045206) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 909809595080851478) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3178857) (lf 8781505954281794551846) (lf 1597587)) (node (lf 10625756967207516225552) (lf 9150359765465805717532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 1080966172667199546) (lf 15235326147) (lf 15235326147)) (node (lf 123710025113761) (lf 1103500669115629636) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7527046286980976582794) (lf 1116987273641295883) (lf 8781541996272953114686) (lf 7527046286980976582794)) (node (lf 10847144907794593103878) (lf 7527082324569524437036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893198019) (lf 8855464088253328293964) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642341) (lf 666609713886167052) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46732801122323) (lf 954865381221548043) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446957) (lf 1116991671687888948) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353741) (lf 134701583253512) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007221) (lf 7010438369321756573716) (lf 2007221) (lf 2007221))) (node (node (lf 6862900449933387776138) (lf 1008922871206674443) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 954868679756480566) (lf 102816351084699) (lf 102816351084699)) (node (lf 50033349713947) (lf 1103475377931894816) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 7453250302382673575962) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 774704907143184412) (lf 7453340383171314171946) (lf 13221601413)) (node (lf 8265006124671624773776) (lf 981870486713974812) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14295802051) (lf 8412634137495366893632) (lf 14295802051) (lf 14295802051)) (node (lf 6913024067) (lf 1103512764549021776) (lf 6913024067) (lf 6913024067))) (node (node (lf 1302673) (lf 1008905281637974068) (lf 1071975465952804952) (lf 1302673)) (node (lf 90067113590792198824411146) (lf 7084387488397454164012) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849485) (lf 8486511196778003169364) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211023) (lf 6125012663782550487052) (lf 7584211023) (lf 7584211023))) (node (node (lf 14295474325) (lf 1116994970222805003) (lf 14295474325) (lf 14295474325)) (node (lf 12550824083) (lf 9150449850652492824628) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 1103475376589717516) (lf 14295916691) (lf 14295916691)) (node (lf 66528373178456) (lf 8191264177221939052564) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 86322065875085) (lf 125353654517846) (lf 86322065875085) (lf 86322065875085)) (node (lf 7084401006900703232156) (lf 116554004594742) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101305051) (lf 1103492970386636836) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 7674737332057157451802) (lf 3195163) (lf 3195163)))) (node (node (node (lf 145136608681990) (lf 1008892084880637963) (lf 909835981346619440) (lf 145136608681990)) (node (lf 12013887651) (lf 9150449837458353291292) (lf 12013887651) (lf 12013887651)) (node (lf 56630687883331) (lf 8265123235300205346880) (lf 56630687883331) (lf 56630687883331)) (node (lf 57181383442468) (lf 720660604922314760) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 3288473613) (lf 1116991672963498036) (lf 3288473613) (lf 3288473613)) (node (lf 24741897609229) (lf 954857684774584364) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1080987063388209238) (lf 6375989319) (lf 6375989319)) (node (lf 62129454063665) (lf 7010510422517748121612) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805764245) (lf 1026926274868150283) (lf 10805764245) (lf 10805764245)) (node (lf 9002857884217955877012) (lf 981883680853770292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 1103489670777962516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1810621) (lf 891813891356016662) (lf 1810621) (lf 1810621))) (node (node (lf 1302559) (lf 1080983764853276683) (lf 1302559) (lf 1302559)) (node (lf 105565935583406) (lf 1080983764853276726) (lf 105565935583406) (lf 105565935583406)) (node (lf 6510338135) (lf 1103512761730449446) (lf 6510338135) (lf 6510338135)) (node (lf 3162411) (lf 909828290536620064) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 7453367401470543560740) (lf 1138821)) (node (lf 14966841503) (lf 1117018059967332363) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231151776) (lf 9150449853951027707962) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 53332690018337) (lf 134703731900490) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 95117487743109) (lf 94567328825388) (lf 936859785516154954) (lf 95117487743109)) (node (lf 15369347237) (lf 8855419025868775440412) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 1008918473160179788) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 999907975236206600) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10403094675) (lf 125351036895243) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 9150620983040286703660) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540220432) (lf 9150621011627589025888) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007251) (lf 8191210129628363997196) (lf 2007251) (lf 2007251))) (node (node (lf 85231410240267290920763402) (lf 1080976068271767563) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 9150666023434607001652) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 1103469879971020826) (lf 15101272277) (lf 15101272277)) (node (lf 3293443) (lf 8781623039076013375510) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3162479) (lf 7969903258232626429990) (lf 872488965)) (node (lf 123705863954589) (lf 7822230220953321111580) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161633475) (lf 8855419042361449857082) (lf 14161633475) (lf 14161633475)) (node (lf 141302345441441) (lf 1103492972668338246) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 385041) (lf 837768490630152203) (lf 999903577860980798) (lf 385041)) (node (lf 15503515811) (lf 8264952087519248678956) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 9150666036628746534988) (lf 1679437) (lf 1679437)) (node (lf 16040878283) (lf 7305577262904345001996) (lf 16040878283) (lf 16040878283))) (node (node (lf 46732801122309) (lf 102263910219834) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124835161333678096) (lf 8264979113515059462196) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101206673) (lf 134703328296968) (lf 15101206673) (lf 15101206673)) (node (lf 8121147479) (lf 7453178241490100633620) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618172539877081226) (lf 1035944469373550603) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 846779546229620890) (lf 1026926274868150326) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 50033282596890) (lf 1103489671583268896) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244303) (lf 765696606027989018) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 85765531074571) (lf 7674755355251759988778) (lf 1105927)) (node (lf 2886000675) (lf 1080949679992520732) (lf 2886000675) (lf 2886000675)) (node (lf 14295867589) (lf 8043735284817523802176) (lf 14295867589) (lf 14295867589)) (node (lf 15369789603) (lf 134705073422430) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433739) (lf 1026919677798285323) (lf 1433739) (lf 1433739)) (node (lf 102816082665643) (lf 864785692227010604) (lf 102816082665643) (lf 102816082665643)) (node (lf 936861435992506508) (lf 8855464092651374805076) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503521126143398363182) (lf 7010456379322219577356) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 99516339626117) (lf 954868679756480523) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179428) (lf 8265060178308352278580) (lf 3557179428) (lf 3557179428)) (node (lf 1744981) (lf 1103490769752735756) (lf 1744981) (lf 1744981)) (node (lf 141303956299961) (lf 7010456384819777716246) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 103914654638229) (lf 131948912230411) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356211759) (lf 1035944469373550646) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 134701181108260) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 8191291202118238208026) (lf 3178785) (lf 3178785)))) (node (node (node (lf 352267) (lf 1035913683047514123) (lf 1071967769371164720) (lf 352267)) (node (lf 55528357404707) (lf 954848888681562140) (lf 55528357404707) (lf 55528357404707)) (node (lf 12027736550504854511622) (lf 9150566950839874437184) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 134155788370084) (lf 909817289648668680) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 5435957257) (lf 105562444922934) (lf 5435957257) (lf 5435957257)) (node (lf 24741830492172) (lf 8855392013067104190508) (lf 24741830492172) (lf 24741830492172)) (node (lf 14027448523) (lf 1117018059967332438) (lf 14027448523) (lf 14027448523)) (node (lf 62129386946608) (lf 747674510937079820) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 14563942551) (lf 1035933476740448320) (lf 14563942551) (lf 14563942551)) (node (lf 34638307581975) (lf 1080962874132316212) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 1103503964429336596) (lf 52232775721031) (lf 52232775721031)) (node (lf 7919747134) (lf 7305766419586253045782) (lf 7919747134) (lf 7919747134))) (node (node (lf 6375612447) (lf 1026943869403299936) (lf 6375612447) (lf 6375612447)) (node (lf 105015844126878) (lf 1080987063388209206) (lf 105015844126878) (lf 105015844126878)) (node (lf 52232909938767) (lf 1103500667370799146) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309867) (lf 8191246169420499304480) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3260721) (lf 8781587015776552484896) (lf 155653)) (node (lf 6375596055) (lf 1035951066443415563) (lf 6375596055) (lf 6375596055)) (node (lf 35738289045536) (lf 1080990361923141686) (lf 35738289045536) (lf 35738289045536)) (node (lf 105784551419033653416149022) (lf 134703328297008) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1663115) (lf 1116978478823964700) (lf 1071975465952673840) (lf 1663115)) (node (lf 55528894275589) (lf 8855392004271011168284) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035941177349128326) (lf 8486529200181396406336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273482279) (lf 111055640854536) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 14026940557) (lf 9060401206) (lf 14026940557) (lf 14026940557)) (node (lf 95119165653132) (lf 1080958476085805100) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972619) (lf 8855446081551400173658) (lf 14966972619) (lf 14966972619)) (node (lf 140753663541456) (lf 765688909446594572) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14564139169) (lf 1116998268757737483) (lf 14564139169) (lf 14564139169)) (node (lf 531458844581576742) (lf 8855419039062914973748) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 52232641372183) (lf 1103473178237517846) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018049) (lf 7453376400973216923670) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1204359) (lf 3178833) (lf 891813892429758502) (lf 1204359)) (node (lf 53330676293663) (lf 1117019160754192486) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033730115) (lf 8265096210403906191418) (lf 5033730115) (lf 5033730115)) (node (lf 53332622835744) (lf 134706147819630) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 95118293049477) (lf 1026915279751708683) (lf 118759604682840) (lf 95118293049477)) (node (lf 125906229502117) (lf 9150593952646429409308) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175202411205714526218) (lf 8412697194487219961932) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108016365720846502) (lf 999917870841004040) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14161207443) (lf 131948911968267) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 954862082686631988) (lf 12819226795) (lf 12819226795)) (node (lf 132505178595533) (lf 134699569741832) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 8781541968785162420236) (lf 1859795) (lf 1859795))) (node (node (lf 120407194837147) (lf 116554004594699) (lf 120407194837147) (lf 120407194837147)) (node (lf 34088820293658) (lf 981886979388424246) (lf 34088820293658) (lf 34088820293658)) (node (lf 16711950553) (lf 1103489671180615706) (lf 16711950553) (lf 16711950553)) (node (lf 3211529) (lf 828752501724708890) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 999890383721447462) (lf 2483134469)) (node (lf 15100813469) (lf 8486313007608072929308) (lf 15100813469) (lf 15100813469)) (node (lf 55531042021443) (lf 9150593969139103825978) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746397716005126304) (lf 1103496271471706186) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 647179) (lf 954862086109429812) (lf 8781650087062056714310) (lf 647179)) (node (lf 12349391012) (lf 954857684640120876) (lf 12349391012) (lf 12349391012)) (node (lf 43985633099844) (lf 1080980466318360660) (lf 43985633099844) (lf 43985633099844)) (node (lf 15973761194) (lf 666609717644263436) (lf 15973761194) (lf 15973761194))) (node (node (lf 12147925139) (lf 1026922976333217803) (lf 12147925139) (lf 12147925139)) (node (lf 3557187603) (lf 7822284277342989189172) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 134705073340424) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7453250299084138692628) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 1117009265149542484) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107357) (lf 112155958018102) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 1103503965234642976) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 855785094605422618) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 954848888546885643) (lf 999892582744703018) (lf 1237127)) (node (lf 11208532131) (lf 8264979100320919928860) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 9150539929242110165056) (lf 15369543813) (lf 15369543813)) (node (lf 1859747) (lf 855760899175186440) (lf 1859747) (lf 1859747))) (node (node (lf 1433759) (lf 1080962874132037639) (lf 1433759) (lf 1433759)) (node (lf 11745452195) (lf 7822338316140471222316) (lf 11745452195) (lf 11745452195)) (node (lf 5436465227) (lf 1008926169741606998) (lf 5436465227) (lf 5436465227)) (node (lf 16040911055) (lf 8781343810401557757964) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 105562445103168) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 954862082821095476) (lf 103915996995733) (lf 103915996995733)) (node (lf 48384216547396) (lf 1103464382010146836) (lf 48384216547396) (lf 48384216547396)) (node (lf 1121531563521802424) (lf 8191075027137100775446) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 121506572181645) (lf 136348770959446) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341815) (lf 125351037157430) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 1103489671985922086) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 7453223284083444187168) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286731) (lf 3277119) (lf 828755800930730020) (lf 286731)) (node (lf 12819112095) (lf 1117015860944044039) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 7822284280641524072506) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008928926708908190) (lf 134704670638128) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 42333143932933) (lf 94567328563244) (lf 972881985465417790) (lf 42333143932933)) (node (lf 12148056227) (lf 1026906483659030556) (lf 12148056227) (lf 12148056227)) (node (lf 14564335813) (lf 9150620994035402981440) (lf 14564335813) (lf 14564335813)) (node (lf 61029808365607) (lf 118759604551688) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1543675923) (lf 119852807667723) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 8486484153190006341676) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 8855473103149164445786) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 882806691430170636) (lf 974899) (lf 974899))) (node (node (lf 118759605059732) (lf 112159514869836) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953526453) (lf 8855446060660679245876) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 1103486372377247766) (lf 1777753) (lf 1777753)) (node (lf 1157561459784024256) (lf 7674755344256643710998) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1335435) (lf 3277145) (lf 7453340380972290916390) (lf 1335435)) (node (lf 10625612834976808796176) (lf 8043555121041219354652) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356277955) (lf 9150539925943575281722) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490649) (lf 1103503967247908926) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 6346382602072256233604) (lf 1080958476085460999) (lf 7969885257028256448574) (lf 6346382602072256233604)) (node (lf 1368103) (lf 8855473069064303984668) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 8855446073854818779212) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243941) (lf 6051198665889813790732) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1220629) (lf 864793387331960843) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 1026919677798301748) (lf 16040583343) (lf 16040583343)) (node (lf 15101206733) (lf 134700912082952) (lf 15101206733) (lf 15101206733)) (node (lf 2040053) (lf 8781559983183671934988) (lf 2040053) (lf 2040053))) (node (node (lf 120407194820755) (lf 981901276328181844) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916399648923) (lf 1080966172666970166) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 134700510019610) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 828755800259641370) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 136348770959367) (lf 909828291207708714) (lf 4630814725)) (node (lf 12953329809) (lf 864776894657511452) (lf 12953329809) (lf 12953329809)) (node (lf 11953940561512599404548) (lf 9150666026733141884986) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913040483) (lf 1103512764146368586) (lf 6913040483) (lf 6913040483))) (node (node (lf 81605370723245044590002182) (lf 98965375336500) (lf 972891875701358672) (lf 81605370723245044590002182)) (node (lf 1400875) (lf 1026915279751790636) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 8855419056655101018196) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 7453160222693544607756) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 1080966172666970119) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 8412580087702768582708) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 1103466580496564236) (lf 6107586627) (lf 6107586627)) (node (lf 16645021926) (lf 8191210134026410508308) (lf 16645021926) (lf 16645021926))) (node (node (lf 17594132365324) (lf 123154362794070) (lf 17594132365324) (lf 17594132365324)) (node (lf 12685058221) (lf 1035940071326974006) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253801626) (lf 1103486373316771876) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293463) (lf 7674701303260138422298) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1188959098322862084) (lf 85771235803164) (lf 909831583300042800) (lf 1188959098322862084)) (node (lf 11476983971) (lf 8043645193033766928412) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1035933474257289280) (lf 1630279) (lf 1630279)) (node (lf 55531981545509) (lf 891795194289242120) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1187857) (lf 1116991671687872519) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 8486421102795223040044) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1117012562409111638) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913489) (lf 828752500785184780) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546408279781031942) (lf 1008911876090232843) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424759972) (lf 8486457135990288580660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307415701) (lf 134700106907668) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105533) (lf 7453250300183650320406) (lf 2105533) (lf 2105533))) (node (node (lf 8117414157133615939724) (lf 1026940571136852058) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691405487) (lf 1008926169741606966) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034767) (lf 1103500667102363686) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260711) (lf 936836688792387616) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 909828290805055524) (lf 548899)) (node (lf 14966579355) (lf 1035953267949748324) (lf 14966579355) (lf 14966579355)) (node (lf 869299194305118368) (lf 8412580091001303466042) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 122610177917086) (lf 134702926594110) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 81000833945388945089052676) (lf 918828887084204043) (lf 936857586492899398) (lf 81000833945388945089052676)) (node (lf 125906229436579) (lf 8265123215508996046876) (lf 125906229436579) (lf 125906229436579)) (node (lf 14497136836) (lf 8412670172889455689804) (lf 14497136836) (lf 14497136836)) (node (lf 131407143526599) (lf 999903577189629960) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812127763) (lf 123154631229494) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 8855464070661142249516) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192783) (lf 8855464099248444571744) (lf 62128917192783) (lf 62128917192783)) (node (lf 64877763379250) (lf 7231979437793722482700) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 50031738724379) (lf 1008918476045942860) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581241) (lf 9150611980239078457396) (lf 1581241) (lf 1581241)) (node (lf 66526963769429) (lf 1103500666028621846) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 8781559988681230073878) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3228009) (lf 7969885243834116915238) (lf 1597603)) (node (lf 10625756967207516209168) (lf 810733698457960476) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13624729795) (lf 1116994970223034426) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490593) (lf 1103503967650562116) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 7527046286980775231620) (lf 1116987274916986924) (lf 7674755366246876266558) (lf 7527046286980775231620)) (node (lf 10847144912193109417990) (lf 7822230229749414133804) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698537163) (lf 9150611993433217990732) (lf 14698537163) (lf 14698537163)) (node (lf 1621357445551800420) (lf 828743704692031500) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 29139004465157) (lf 954865384912748602) (lf 29139004465157) (lf 29139004465157)) (node (lf 62126769446929) (lf 7084387492795500675124) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085556881) (lf 16442064904) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 7453160227091591118868) (lf 2023543) (lf 2023543))) (node (node (lf 8043492070650799079562) (lf 1008922874092453972) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221098) (lf 105558888153142) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 51683154083914) (lf 134700912214048) (lf 51683154083914) (lf 51683154083914)) (node (lf 3293453) (lf 7674611231267590848538) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 810733698323546123) (lf 8191210146121038413866) (lf 11074183301)) (node (lf 1335331) (lf 1008892084880850972) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 8855355995265201438784) (lf 15369543875) (lf 15369543875)) (node (lf 15504023779) (lf 1103503968992739416) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433745) (lf 1008905279020367883) (lf 1071978764487688286) (lf 1433745)) (node (lf 10994466657705893576714) (lf 837764094462738476) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724033677) (lf 8855446078252865290324) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 6272586616372495335436) (lf 7584210991) (lf 7584210991))) (node (node (lf 12147925125) (lf 1116994971498381370) (lf 12147925125) (lf 12147925125)) (node (lf 837768498751226002) (lf 7822338320538517733428) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14698569923) (lf 134699570036748) (lf 14698569923) (lf 14698569923)) (node (lf 8121139304) (lf 909808495569223700) (lf 8121139304) (lf 8121139304))) (node (node (lf 103914386186381) (lf 126452897726550) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564735) (lf 981901273039798326) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 1103496268921569316) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 7674755346455666966554) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1138699) (lf 1008892087766876188) (lf 936859778536783920) (lf 1138699)) (node (lf 15235113123) (lf 8412634117704157593628) (lf 15235113123) (lf 15235113123)) (node (lf 56630687948871) (lf 8412697187890150195264) (lf 56630687948871) (lf 56630687948871)) (node (lf 55531914428452) (lf 909811792090447880) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 5435957261) (lf 102258474139659) (lf 5435957261) (lf 5435957261)) (node (lf 26941055082509) (lf 8043735273822407524396) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1117015860944044118) (lf 7449731143) (lf 7449731143)) (node (lf 62129789796432) (lf 7305658327697637818380) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 12416376981) (lf 1026926277485690944) (lf 12416376981) (lf 12416376981)) (node (lf 9002857885867424645268) (lf 1008905279020646452) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 1103490770289606676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753864720572) (lf 909828289865531414) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 2214846491) (lf 1080983766665396314) (lf 2214846491) (lf 2214846491)) (node (lf 105565935583390) (lf 1117012562409111606) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332690001951) (lf 134701583302698) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195179) (lf 7453340377673756033056) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 7453376408669798318116) (lf 1204357)) (node (lf 8191210140627843104918) (lf 1117018061242564708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027620231119008) (lf 8412634134196832010298) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332689952801) (lf 134704134553680) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112709673787525) (lf 981879282806915083) (lf 972888582535184458) (lf 112709673787525)) (node (lf 12148056197) (lf 9150566931048665137180) (lf 12148056197) (lf 12148056197)) (node (lf 43435877294147) (lf 1026932871938097228) (lf 43435877294147) (lf 43435877294147)) (node (lf 135805726941351) (lf 936859778536783880) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12013707411) (lf 125353654517814) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 9150666019036560490540) (lf 4228243495) (lf 4228243495)) (node (lf 12396716473473078771728) (lf 9150666047623862812768) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007219) (lf 855760901994168332) (lf 2007219) (lf 2007219))) (node (node (lf 85232590831888008332066826) (lf 1080976070084001868) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115739) (lf 864793387331960886) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272277) (lf 1103475377529241626) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 999881587628425238) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3244399) (lf 8191264187117543702566) (lf 1409359877)) (node (lf 12953329823) (lf 810733700605444124) (lf 12953329823) (lf 12953329823)) (node (lf 15235375299) (lf 9150566947541339553850) (lf 15235375299) (lf 15235375299)) (node (lf 141302345375905) (lf 1103496271203270726) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 647185) (lf 837768496066019380) (lf 1071961172301643838) (lf 647185)) (node (lf 15503581351) (lf 8412526040109193527340) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 981901273039814740) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040878251) (lf 7453151215494289850380) (lf 16040878251) (lf 16040878251))) (node (node (lf 10182836931262867980292) (lf 981886979388424203) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466419) (lf 8412553066105004310580) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 134703462531080) (lf 16174948497) (lf 16174948497)) (node (lf 8121147447) (lf 6272613642368306118676) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 1080980466318344203) (lf 1286173) (lf 1286173)) (node (lf 855786745484361882) (lf 1035933474257109046) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 423388398255423514) (lf 1103490771094913056) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3260687) (lf 101165404913690) (lf 3260687) (lf 3260687)))) (node (node (node (lf 73735) (lf 85771235541020) (lf 7969903260431649685546) (lf 73735)) (node (lf 3422871587) (lf 1116978477548355612) (lf 3422871587) (lf 3422871587)) (node (lf 15369609413) (lf 8265096213702441074752) (lf 15369609413) (lf 15369609413)) (node (lf 1892579) (lf 134706147213416) (lf 1892579) (lf 1892579))) (node (node (lf 1695883) (lf 1026919680415924276) (lf 1695883) (lf 1695883)) (node (lf 11745468587) (lf 8265006130714777223212) (lf 11745468587) (lf 11745468587)) (node (lf 990906280989769868) (lf 9150611997831264501844) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16175194343) (lf 7231817308207136849932) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525670533) (lf 954868683447631936) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557179412) (lf 8412634130898297126964) (lf 3557179412) (lf 3557179412)) (node (lf 48933972369477) (lf 1103492968776024076) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956054201) (lf 7453178242589612261398) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 121506840682645) (lf 131950724382806) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738356211743) (lf 1080980466318344246) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305037) (lf 1103512761596231716) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 936833391868379162) (lf 3211553) (lf 3211553)))) (node (node (node (lf 614411) (lf 1080949679992307723) (lf 972891874627551280) (lf 614411)) (node (lf 55528894275619) (lf 8043735265026314502172) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 8412724209487914467392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099004218327990436) (lf 909818389160312840) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 3288604689) (lf 112159514787894) (lf 3288604689) (lf 3288604689)) (node (lf 26391299260428) (lf 9150539918246993887276) (lf 26391299260428) (lf 26391299260428)) (node (lf 14027448519) (lf 1117019159478976598) (lf 14027448519) (lf 14027448519)) (node (lf 141303419363537) (lf 8781397853597086302220) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14564139159) (lf 1080969472745799744) (lf 14564139159) (lf 14564139159)) (node (lf 65425170161703) (lf 1116991671688151092) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232775720983) (lf 134700107366420) (lf 52232775720983) (lf 52232775720983)) (node (lf 7919616062) (lf 7453340372176197894166) (lf 7919616062) (lf 7919616062))) (node (node (lf 2080595991) (lf 1026943867054456843) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 1117015860944044086) (lf 1581121) (lf 1581121)) (node (lf 6376087639) (lf 1103503965905731626) (lf 6376087639) (lf 6376087639)) (node (lf 3326251) (lf 7674755349754201849888) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 8191327234213792120864) (lf 286725)) (node (lf 6375858207) (lf 1080987063388209159) (lf 6375858207) (lf 6375858207)) (node (lf 4362469408) (lf 1117019159478976566) (lf 4362469408) (lf 4362469408)) (node (lf 123710025195727) (lf 134703462531120) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1155085) (lf 810742494416699403) (lf 122052770775088) (lf 1155085)) (node (lf 10773132750418740527108) (lf 9150539909450900865052) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027382981) (lf 8855464081656258527296) (lf 14027382981) (lf 14027382981)) (node (lf 61029942616135) (lf 104465953177608) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14027071633) (lf 5771804683) (lf 14027071633) (lf 14027071633)) (node (lf 103365704237196) (lf 1116987273641639980) (lf 103365704237196) (lf 103365704237196)) (node (lf 16040714443) (lf 9150593986731289870426) (lf 16040714443) (lf 16040714443)) (node (lf 17181843664) (lf 855760899175481356) (lf 17181843664) (lf 17181843664))) (node (node (lf 101165808402580) (lf 1116998270033264704) (lf 101165808402580) (lf 101165808402580)) (node (lf 531458844581576726) (lf 9150566944242804670516) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 4353854988144777773126) (lf 1103475377260806166) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 17248952545) (lf 7674737329858134196246) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335431) (lf 3244369) (lf 909828290939273254) (lf 1335431)) (node (lf 35736342732817) (lf 1117024657037197319) (lf 35736342732817) (lf 35736342732817)) (node (lf 5033746499) (lf 8412670162993851039802) (lf 5033746499) (lf 5033746499)) (node (lf 53332220182560) (lf 1103489673596534846) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 112710479093893) (lf 1026915282369413164) (lf 122058139566174) (lf 112710479093893)) (node (lf 125905692565637) (lf 8486529180390187106332) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175256455500754599946) (lf 9150566957436944203852) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1071983720075411622) (lf 5534689831825006821388) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12013756563) (lf 136348502523958) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 98961818304564) (lf 16040452267) (lf 16040452267)) (node (lf 15101206735) (lf 134700106678280) (lf 15101206735) (lf 15101206735)) (node (lf 1859763) (lf 7969903243938975268876) (lf 1859763) (lf 1859763))) (node (node (lf 102814874558611) (lf 116557561380948) (lf 102814874558611) (lf 102814874558611)) (node (lf 34088820228122) (lf 1008908577555300406) (lf 34088820228122) (lf 34088820228122)) (node (lf 1843417) (lf 1103490770692259866) (lf 1843417) (lf 1843417)) (node (lf 3227913) (lf 7453223280784909303834) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 8781650069469870669862) (lf 4630618117)) (node (lf 106113677893777) (lf 8855247889082935050268) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042086981) (lf 9150611983537613340730) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397715736690848) (lf 1103500669518282826) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 385055) (lf 954862086377865268) (lf 7969930299621600002122) (lf 385055)) (node (lf 1360036) (lf 94563771793452) (lf 1360036) (lf 1360036)) (node (lf 43985633099788) (lf 1117009263874195540) (lf 43985633099788) (lf 43985633099788)) (node (lf 15973564586) (lf 8781316788803793485836) (lf 15973564586) (lf 15973564586))) (node (node (lf 14295408787) (lf 1026922978950807610) (lf 14295408787) (lf 14295408787)) (node (lf 3959873587) (lf 864790090273521716) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 16442523656) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 909808493555744788) (lf 7986798647) (lf 7986798647))) (node (node (lf 17594132414484) (lf 119855827861590) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953559221) (lf 981896874993221686) (lf 12953559221) (lf 12953559221)) (node (lf 120410684874907) (lf 134700912672800) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 909828290133966874) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 954848892238331932) (lf 111063023042608) (lf 1368199)) (node (lf 11476967587) (lf 8486340029205837201436) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 981890277923536960) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 909804095508938760) (lf 1876069) (lf 1876069))) (node (node (lf 1695903) (lf 1080962875676033076) (lf 1695903) (lf 1695903)) (node (lf 12550791339) (lf 918828887755554860) (lf 12550791339) (lf 12550791339)) (node (lf 5436465223) (lf 1026940568519524438) (lf 5436465223) (lf 5436465223)) (node (lf 16040911023) (lf 6272613637970259607564) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256632915856606773254) (lf 981890277923356683) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 8043735278220454035508) (lf 99517816152213) (lf 99517816152213)) (node (lf 48384216547348) (lf 1103472078591655956) (lf 48384216547348) (lf 48384216547348)) (node (lf 1153058410180837560) (lf 7453223278585886048278) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 6936696433977169445004) (lf 1008926169741606923) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228341791) (lf 126450683002934) (lf 4228341791) (lf 4228341791)) (node (lf 8265136760400524181660) (lf 1103490771497566246) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162407) (lf 7453232291282698944544) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 7010528450110397169700) (lf 548875)) (node (lf 14966595743) (lf 1117015861950873696) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744825) (lf 864793388808405050) (lf 141300197744825) (lf 141300197744825)) (node (lf 123160269373598) (lf 134705073340464) (lf 123160269373598) (lf 123160269373598))) (node (node (lf 42334217674757) (lf 837764092583575563) (lf 999903583229689918) (lf 42334217674757)) (node (lf 15369281699) (lf 1035913683047989276) (lf 15369281699) (lf 15369281699)) (node (lf 118761216065732) (lf 9150666030031676768320) (lf 118761216065732) (lf 118761216065732)) (node (lf 61029808136231) (lf 891817184522125320) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1812111379) (lf 119856096297014) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 9150566939844758159404) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 9150621008329054142554) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 909828289194442764) (lf 811091) (lf 811091))) (node (node (lf 118759605141654) (lf 981896874993221643) (lf 118759605141654) (lf 118759605141654)) (node (lf 1515701) (lf 9150593965840568942644) (lf 1515701) (lf 1515701)) (node (lf 53332287348821) (lf 1103489670912180246) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 7969903249436533407766) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3318163) (lf 7969849215037097885734) (lf 1597579)) (node (lf 10625756950164884652048) (lf 8264916049926136627228) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624713411) (lf 1008908577555529786) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 134702925938750) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7526974222789667537028) (lf 1080958476085461003) (lf 8191246185913173721150) (lf 7526974222789667537028)) (node (lf 56628540203047) (lf 9150620974244193681436) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 9150593979034708475980) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755045) (lf 6124985642184786214924) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 29139004465171) (lf 918836583665713163) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446959) (lf 1035926877187260468) (lf 62126769446959) (lf 62126769446959)) (node (lf 16174948557) (lf 134701180551176) (lf 16174948557) (lf 16174948557)) (node (lf 2007269) (lf 8781650055176219508748) (lf 2007269) (lf 2007269))) (node (node (lf 120409073901723) (lf 1008922871206674439) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276715) (lf 1116994970222805046) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909905947) (lf 1103472079396962336) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178765) (lf 7010528444612839030810) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 136348502523915) (lf 101166479114282) (lf 10000375941)) (node (lf 15100813457) (lf 954848888547098652) (lf 15100813457) (lf 15100813457)) (node (lf 11953940565910645915652) (lf 918839882871832640) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778806339) (lf 1103500669920936016) (lf 6778806339) (lf 6778806339))) (node (node (lf 1187979) (lf 981883684142137396) (lf 8781623070961850581072) (lf 1187979)) (node (lf 32438747504683) (lf 1080958476085542956) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082829) (lf 9150566961834990714964) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 7674521151578461880332) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537312389) (lf 1080966172666970123) (lf 10537312389) (lf 10537312389)) (node (lf 12148170899) (lf 8486367063997741006900) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 1103469879031496716) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 7453367392674450538516) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397525) (lf 123151745466379) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685058205) (lf 1080976068271767606) (lf 12685058205) (lf 12685058205)) (node (lf 990912328639266970) (lf 1103489671851704356) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326231) (lf 8191210137324945391642) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1188959098322862084) (lf 981870486713761803) (lf 972881979022753840) (lf 1188959098322862084)) (node (lf 12013854883) (lf 8265006121918684200988) (lf 12013854883) (lf 12013854883)) (node (lf 47834057990211) (lf 1080969471202082880) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731139018789) (lf 909809593067159560) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1140957193) (lf 1116991672695062580) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 8855355984270085161004) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1026943867054456918) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913457) (lf 7010501415318493364236) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546515) (lf 1008911878976176192) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759956) (lf 8855392017465150701620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 134702523645972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007261) (lf 909809593067372566) (lf 2007261) (lf 2007261))) (node (node (lf 8117414155484147122316) (lf 1035947767908483083) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691405471) (lf 1026940568519524406) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510338139) (lf 1103503965637296166) (lf 6510338139) (lf 6510338139)) (node (lf 3309863) (lf 87967909937184) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 101166076461092) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 1080989264223535204) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231151800) (lf 8486367067296275890234) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 134703329247300) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 918828891312324652) (lf 972886383511928902) (lf 81000834017446539126980612)) (node (lf 12148121765) (lf 8412697168098940895260) (lf 12148121765) (lf 12148121765)) (node (lf 14497218758) (lf 8855392030659290234956) (lf 14497218758) (lf 14497218758)) (node (lf 131407143526567) (lf 909835981346619400) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3422740499) (lf 125351036895239) (lf 3422740499) (lf 3422740499)) (node (lf 3154468903) (lf 9150611975841031946284) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 9150612004428334268512) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 7305766414088694906892) (lf 2023669) (lf 2023669))) (node (node (lf 50031738740763) (lf 1026932874555457612) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711688377) (lf 8855473082258443518004) (lf 16711688377) (lf 16711688377)) (node (lf 1549291054346977364) (lf 1103503964563554326) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3252619) (lf 8191327228716233981974) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 8191246172719034187814) (lf 7158066364012550996100)) (node (lf 10805829789) (lf 6862999529118679597084) (lf 10805829789) (lf 10805829789)) (node (lf 14161600707) (lf 8412697184591615311930) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 134703328591940) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 139275) (lf 98965106638900) (lf 8191327250706466537534) (lf 139275)) (node (lf 88859811120685952352403462) (lf 810742496698466348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698504387) (lf 8855473095452583051340) (lf 14698504387) (lf 14698504387)) (node (lf 1621361843598311524) (lf 7010429357724455305228) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 46731190509573) (lf 102263641784378) (lf 46731190509573) (lf 46731190509573)) (node (lf 11215908654132681342992) (lf 7527109350565335220276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132505178579089) (lf 16443179016) (lf 132505178579089) (lf 132505178579089)) (node (lf 991351) (lf 7674521155976508391444) (lf 991351) (lf 991351))) (node (node (lf 8043618172539944263818) (lf 1026937269984591883) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855787295844221082) (lf 981890277923356726) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 51683154083866) (lf 134702523744288) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162383) (lf 7969759136447480545306) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 810733704162213916) (lf 7453367404769078444074) (lf 13221666949)) (node (lf 2617548835) (lf 1026906483658768412) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 9150503900445091135552) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876195) (lf 134704670769240) (lf 1876195) (lf 1876195))) (node (node (lf 1695889) (lf 1008905281906409524) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833034) (lf 8264979109117012951084) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 121510062301325) (lf 9150593983432754987092) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927759) (lf 693631311650439180) (lf 7449927759) (lf 7449927759))) (node (node (lf 14295408773) (lf 918839882200645643) (lf 14295408773) (lf 14295408773)) (node (lf 1482805) (lf 918833285802065972) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 134702523580428) (lf 14698569875) (lf 14698569875)) (node (lf 8121139288) (lf 8781559987581718446100) (lf 8121139288) (lf 8121139288))) (node (node (lf 121506572230797) (lf 126450683002891) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356244535) (lf 1008922871206674486) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 1103500666968145956) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 7969903251635556663322) (lf 3277083) (lf 3277083)))) (node (node (node (lf 106507) (lf 1026906483658555403) (lf 999910174259494960) (lf 106507)) (node (lf 8338730055520019054755) (lf 8855355975473992138780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027664488512300269574) (lf 8486484164185122619456) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57181383196708) (lf 999883785980035080) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 2214731785) (lf 102263909990454) (lf 2214731785) (lf 2214731785)) (node (lf 26391299309604) (lf 8265096202707324796972) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449862223) (lf 1035953265466703958) (lf 7449862223) (lf 7449862223)) (node (lf 62129789796400) (lf 7453232280287582666764) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 14563860629) (lf 1035933476472012864) (lf 14563860629) (lf 14563860629)) (node (lf 34638307680279) (lf 1026919677798563892) (lf 34638307680279) (lf 34638307680279)) (node (lf 9003002018649834291348) (lf 1103492969312894996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7449862207) (lf 972878684648833046) (lf 7449862207) (lf 7449862207))) (node (node (lf 2214846487) (lf 1117012562409111563) (lf 2214846487) (lf 2214846487)) (node (lf 864796144299262110) (lf 1026943867054456886) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510338127) (lf 134702523826218) (lf 6510338127) (lf 6510338127)) (node (lf 3244331) (lf 8191210140623480274976) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 7453250308979743342630) (lf 1335429)) (node (lf 1318945) (lf 1080990361923141643) (lf 1318945) (lf 1318945)) (node (lf 1153027620096901280) (lf 8855355991966666555450) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 53332287299617) (lf 134704671424600) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 95118293082253) (lf 981879286095626284) (lf 111063023288394) (lf 95118293082253)) (node (lf 15369412773) (lf 8412724189696705167388) (lf 15369412773) (lf 15369412773)) (node (lf 50033081294923) (lf 1035940071327055948) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407143297191) (lf 972888576092618760) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 126450682740747) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 837768490630168628) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078755344) (lf 9150621013826612281444) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2023651) (lf 7453376395475658784780) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897410068490) (lf 1117004865827602443) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 918836583665713206) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 134700509560858) (lf 16711885013) (lf 16711885013)) (node (lf 3326211) (lf 6272613645666841002010) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 909818391173873702) (lf 2483101701)) (node (lf 15100813471) (lf 8043591149838238384156) (lf 15100813471) (lf 15100813471)) (node (lf 8338874188302428700867) (lf 8412724206189379584058) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005191888) (lf 1103500669249847366) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 90119) (lf 864790088797028363) (lf 972886378143219782) (lf 90119)) (node (lf 1035923583015338118) (lf 9150395803058917769260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 1008922871206690900) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040681643) (lf 7674512144379207122956) (lf 16040681643) (lf 16040681643))) (node (node (lf 10182981046450943836164) (lf 981886982677020730) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 8855274923874838855732) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353681) (lf 134703730999304) (lf 132506252353681) (lf 132506252353681)) (node (lf 974951) (lf 7453205263087864905748) (lf 974951) (lf 974951))) (node (node (lf 18143888236565) (lf 1080980468130512980) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559227) (lf 1080969471201902646) (lf 12953559227) (lf 12953559227)) (node (lf 121510733373595) (lf 1103492970118201376) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 909811792090628122) (lf 3293455) (lf 3293455)))) (node (node (node (lf 188423) (lf 837755296490422283) (lf 8191264189316566958122) (lf 188423)) (node (lf 6644097059) (lf 7084387479601361141788) (lf 6644097059) (lf 6644097059)) (node (lf 13758931077) (lf 8412670166292385923136) (lf 13758931077) (lf 13758931077)) (node (lf 15504007363) (lf 666609712007053320) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302663) (lf 1035926877187244039) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 8486367059599694495788) (lf 102815948431523) (lf 102815948431523)) (node (lf 990904631520952460) (lf 8855473099850629562452) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194319) (lf 7453178237092054122508) (lf 16175194319) (lf 16175194319))) (node (node (lf 117110136348821) (lf 105558888153095) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140413874196) (lf 8486421107193269551156) (lf 29140413874196) (lf 29140413874196)) (node (lf 48933972369429) (lf 1103496267310956556) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410315284696) (lf 7674539171474529533974) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 103914654638221) (lf 136347495612423) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592311) (lf 1117009263874179126) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 1103475378334548006) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 8781587012478017601562) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1155211) (lf 1116978477548142599) (lf 999913472794427440) (lf 1155211)) (node (lf 29140078338053) (lf 8265096193911231774748) (lf 29140078338053) (lf 29140078338053)) (node (lf 13893165251) (lf 8486511185782886891584) (lf 13893165251) (lf 13893165251)) (node (lf 134155788124324) (lf 855777391849848840) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 5436088337) (lf 116557292929078) (lf 5436088337) (lf 5436088337)) (node (lf 95119232770189) (lf 1008900880974135340) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 1117024657037197398) (lf 14966989007) (lf 14966989007)) (node (lf 140753663541456) (lf 7010528436916257636364) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12416458901) (lf 1080969471201902603) (lf 12416458901) (lf 12416458901)) (node (lf 65425170161687) (lf 8265123228703135580212) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106488855) (lf 1103512760522489876) (lf 48934106488855) (lf 48934106488855)) (node (lf 7382745150) (lf 7969849206241004863510) (lf 7382745150) (lf 7382745150))) (node (node (lf 4228112411) (lf 1026943869671735392) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 1035953265466703926) (lf 35738356162593) (lf 35738356162593)) (node (lf 6376087631) (lf 134701583761450) (lf 6376087631) (lf 6376087631)) (node (lf 3178801) (lf 7969903254934091546656) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 548869) (lf 3326257) (lf 1071944679627227168) (lf 548869)) (node (lf 10805829787) (lf 1080987063388209163) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421881) (lf 1117024657037197366) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025195679) (lf 134703730999344) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 42333143965709) (lf 810742500255236140) (lf 891817192172601406) (lf 42333143965709)) (node (lf 10773348923200854310916) (lf 981870486714236956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564253893) (lf 9150611986836148224064) (lf 14564253893) (lf 14564253893)) (node (lf 61029942616103) (lf 108863999754248) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 114359947894924) (lf 9328836662) (lf 114359947894924) (lf 114359947894924)) (node (lf 846771849111306380) (lf 8265123224305089069100) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972615) (lf 8855464095949909688410) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 909804095509233676) (lf 974947) (lf 974947))) (node (node (lf 118757994446996) (lf 954875276826345483) (lf 118757994446996) (lf 118757994446996)) (node (lf 531458844581478422) (lf 8412724202890844700724) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 4353854988144777773078) (lf 134700241125398) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 17248952513) (lf 891795196571336726) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597575) (lf 3293521) (lf 999900283486847014) (lf 1597575)) (node (lf 53328528777233) (lf 1117024657037197323) (lf 53328528777233) (lf 53328528777233)) (node (lf 5570617411) (lf 8486457139288823463994) (lf 5570617411) (lf 5570617411)) (node (lf 123710025212113) (lf 1103490773108179006) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112711552835717) (lf 1035922479140667403) (lf 1071978769453793374) (lf 112711552835717)) (node (lf 125906229436549) (lf 8855464061865049227292) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416455883) (lf 8412724216084984234060) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108012517094375590) (lf 5682263784414951669772) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161240211) (lf 136347495350283) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 981883680853508148) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 134700240912392) (lf 16174948559) (lf 16174948559)) (node (lf 1728691) (lf 8191264172823892541452) (lf 1728691) (lf 1728691))) (node (node (lf 120407060603027) (lf 981901273039798279) (lf 120407060603027) (lf 120407060603027)) (node (lf 32438948806682) (lf 1026922976333217846) (lf 32438948806682) (lf 32438948806682)) (node (lf 16711950553) (lf 1103492969715548186) (lf 16711950553) (lf 16711950553)) (node (lf 3260681) (lf 7453232287984164061210) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 855777391849898026) (lf 2483200005)) (node (lf 123705863938193) (lf 9150395794262824747036) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505150469) (lf 8855473085556978401338) (lf 55530505150469) (lf 55530505150469)) (node (lf 9445746396616225063072) (lf 1103503968053215306) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 647199) (lf 98965106901044) (lf 936859780147445834) (lf 647199)) (node (lf 1507494) (lf 981879282806997036) (lf 1507494) (lf 1507494)) (node (lf 42336164282380) (lf 8265123246295321624660) (lf 42336164282380) (lf 42336164282380)) (node (lf 15168258218) (lf 5682272791614206427148) (lf 15168258218) (lf 15168258218))) (node (node (lf 99516339626131) (lf 1035930175722176523) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405347) (lf 8043645206227906461748) (lf 3691405347) (lf 3691405347)) (node (lf 6107619411) (lf 134706147213320) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 909828289731313684) (lf 7986667575) (lf 7986667575))) (node (node (lf 17594132414476) (lf 119852807929867) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953559213) (lf 1008918473160097846) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867210) (lf 1103475378200330276) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227927) (lf 999900282681540634) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 85770967367708) (lf 12348882992) (lf 1630343)) (node (lf 12013838499) (lf 8855274910680699322396) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 1008911876090413120) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139264581) (lf 909808493555515400) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1695919) (lf 1080962874132037643) (lf 1695919) (lf 1695919)) (node (lf 12550758563) (lf 8265060173910305767468) (lf 12550758563) (lf 12550758563)) (node (lf 6376005711) (lf 1035947767908483158) (lf 6376005711) (lf 6376005711)) (node (lf 1080995317645164718) (lf 7231844329804901122060) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10256777031044682629126) (lf 981890281211904064) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101716973625493) (lf 8265096207105371308084) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734747664404) (lf 1103473178103300116) (lf 46734747664404) (lf 46734747664404)) (node (lf 2105589) (lf 7305658333195195957270) (lf 2105589) (lf 2105589))) (node (node (lf 8117288054694580748428) (lf 1008926172627337306) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228309023) (lf 131948912230454) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 1103492970520854566) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 7453250305681208459296) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 7453250307880231714852) (lf 286739)) (node (lf 10671579287) (lf 1117015860944044043) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744801) (lf 8043645209526441345082) (lf 141300197744801) (lf 141300197744801)) (node (lf 1008928926708908190) (lf 16442523696) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 42334217805837) (lf 864785695783780396) (lf 104465953521726) (lf 42334217805837)) (node (lf 99517413499043) (lf 1080949679992782876) (lf 99517413499043) (lf 99517413499043)) (node (lf 118761216065732) (lf 954875276960628812) (lf 118761216065732) (lf 118761216065732)) (node (lf 4353927054535982596166) (lf 909831583300042760) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 3422724115) (lf 123154362794038) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 9150593961442522431532) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412365) (lf 9150666044325327929434) (lf 53331750412365) (lf 53331750412365)) (node (lf 811059) (lf 972878683977744396) (lf 811059) (lf 811059))) (node (node (lf 118759605141652) (lf 981896878281670732) (lf 118759605141652) (lf 118759605141652)) (node (lf 16711622837) (lf 8486529193584326639668) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882133) (lf 1103490770423824406) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 8191264178321450680342) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3342687) (lf 855775195645329446) (lf 1335443)) (node (lf 87046201075363972919820304) (lf 8855211860285916020764) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 1026922976333447226) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490641) (lf 1103490773510832196) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7527046280383705464964) (lf 1116987273641295879) (lf 891817186803892286) (lf 7527046280383705464964)) (node (lf 10846928735012479320070) (lf 9150666010240467468316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698520779) (lf 8486529206778466173004) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642343) (lf 6272559594774731063308) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46731190509587) (lf 954865384644313146) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416605713) (lf 1080962874132054068) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027432081) (lf 134701314785288) (lf 14027432081) (lf 14027432081)) (node (lf 2007253) (lf 1071933684510949388) (lf 2007253) (lf 2007253))) (node (node (lf 120409073868947) (lf 1008922873824018516) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 918839882200645686) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 1103473178908606496) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 7231889373497756303386) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 774704900767711243) (lf 7231979454286396899370) (lf 11074117765)) (node (lf 15101075617) (lf 85767678771228) (lf 15101075617) (lf 15101075617)) (node (lf 13758931139) (lf 8265060184905422045248) (lf 13758931139) (lf 13758931139)) (node (lf 6778806307) (lf 134704133898320) (lf 6778806307) (lf 6778806307))) (node (node (lf 1187975) (lf 1008905279020367879) (lf 999913473465630800) (lf 1187975)) (node (lf 32438613270563) (lf 1116987273641377836) (lf 32438613270563) (lf 32438613270563)) (node (lf 112713566560397) (lf 8412724220483030745172) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856897103) (lf 8781325796003048243212) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12147990677) (lf 1080966174479351866) (lf 12147990677) (lf 12147990677)) (node (lf 12550824099) (lf 8855301945472603127860) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 1103472078054785036) (lf 14295916739) (lf 14295916739)) (node (lf 66528440295513) (lf 7674755343157132083220) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 88521223397517) (lf 123154631229526) (lf 88521223397517) (lf 88521223397517)) (node (lf 12684992669) (lf 1117004865827602486) (lf 12684992669) (lf 12684992669)) (node (lf 999919527894007962) (lf 1103490771363348516) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162395) (lf 7453367395972985421850) (lf 3162395) (lf 3162395)))) (node (node (node (lf 145136138895364) (lf 981870490002604060) (lf 909834881834975280) (lf 145136138895364)) (node (lf 15235080355) (lf 8855301932278463594524) (lf 15235080355) (lf 15235080355)) (node (lf 56630151012419) (lf 1116998268757917760) (lf 56630151012419) (lf 56630151012419)) (node (lf 57181383442500) (lf 999881586956746760) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 2214731789) (lf 1116991671687872523) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131661) (lf 9150503889449974857772) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1035951066443415638) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 6272640659568023879692) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86871553228934) (lf 1026926277217255488) (lf 86871553228934) (lf 86871553228934)) (node (lf 9002839869819446395028) (lf 9150539922645040398388) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 1103486372243030036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007229) (lf 855785094336987158) (lf 2007229) (lf 2007229))) (node (node (lf 8117414157133615890572) (lf 1035947770391609434) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 864796144299262110) (lf 1035947767908483126) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690001999) (lf 134701315325990) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326247) (lf 1071944679626768416) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 7453340379872779288612) (lf 1106053)) (node (lf 14966579351) (lf 1117018059967332359) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595545760) (lf 8855301948771138011194) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332690018385) (lf 134703463465030) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000834017453136398098442) (lf 954857688331354156) (lf 999907981276201030) (lf 81000834017453136398098442)) (node (lf 11611185285) (lf 8486484144393913319452) (lf 11611185285) (lf 11611185285)) (node (lf 14497218756) (lf 9150539935839179931724) (lf 14497218756) (lf 14497218756)) (node (lf 127008828350631) (lf 936857579513495560) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10134659219) (lf 125353386082358) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 8855473077860397006892) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395921) (lf 8855473106447699329120) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007267) (lf 7453340366678639755276) (lf 2007267) (lf 2007267))) (node (node (lf 50031738707987) (lf 1035940071326973963) (lf 50031738707987) (lf 50031738707987)) (node (lf 2039993) (lf 9150620987438333214772) (lf 2039993) (lf 2039993)) (node (lf 1549304248956297300) (lf 134700241584150) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3260675) (lf 972859989864153110) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3342697) (lf 7674755353052736733222) (lf 1089541)) (node (lf 106113677910173) (lf 7084360458003596869660) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235342531) (lf 8486484160886587736122) (lf 15235342531) (lf 15235342531)) (node (lf 123709622460577) (lf 1103512763743715396) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 253969) (lf 98959670804491) (lf 972881980096708670) (lf 253969)) (node (lf 11745419427) (lf 8043591158634331406380) (lf 11745419427) (lf 11745419427)) (node (lf 8043708269824413548682) (lf 9150621000632472748108) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621361844068098150) (lf 7231790286609372577804) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 46732801187861) (lf 102260353220619) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126800) (lf 8043618184630142189620) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16175079633) (lf 134702925594632) (lf 16175079633) (lf 16175079633)) (node (lf 8121147495) (lf 6272586620770541846548) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618171440365453450) (lf 1026937272601968724) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855787295844155546) (lf 1008911876090232886) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 51683154018330) (lf 1103486373048336416) (lf 51683154018330) (lf 51683154018330)) (node (lf 3211535) (lf 8191120065332397817882) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221798021) (lf 85770967105564) (lf 7453376411968333201450) (lf 13221798021)) (node (lf 2885984291) (lf 1035913683047727132) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 954868679890862144) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 1103512765085892696) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302667) (lf 1026919680147488820) (lf 1302667) (lf 1302667)) (node (lf 10994520702000933650442) (lf 9150422824656682041388) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990906280989769924) (lf 8486529211176512684116) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7449927727) (lf 828747003226963980) (lf 7449927727) (lf 7449927727))) (node (node (lf 14295670933) (lf 954868683179196480) (lf 14295670933) (lf 14295670933)) (node (lf 29140413874196) (lf 8043699249423435006004) (lf 29140413874196) (lf 29140413874196)) (node (lf 981901281160872082) (lf 1103489670241091596) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121024600) (lf 6272586621870053474326) (lf 8121024600) (lf 8121024600))) (node (node (lf 88521223348365) (lf 131950455947350) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592315) (lf 1026937269984591926) (lf 4362592315) (lf 4362592315)) (node (lf 14832853149) (lf 1103503965503078436) (lf 14832853149) (lf 14832853149)) (node (lf 3293467) (lf 909811794104107034) (lf 3293467) (lf 3293467)))) (node (node (node (lf 221195) (lf 1026906486276390940) (lf 111057654333488) (lf 221195)) (node (lf 1351717) (lf 9150503880653881835548) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 8855419045659984740416) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 134155788370116) (lf 909815090625380360) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 3288473609) (lf 105557411676171) (lf 3288473609) (lf 3288473609)) (node (lf 26391299309580) (lf 8412670155297269645356) (lf 26391299309580) (lf 26391299309580)) (node (lf 4058707078566841499718) (lf 1080989262411497558) (lf 4058707078566841499718) (lf 4058707078566841499718)) (node (lf 62129789599792) (lf 8191102043237306908684) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 12416458903) (lf 1035933474257109003) (lf 12416458903) (lf 12416458903)) (node (lf 30239992635415) (lf 1035926877187522612) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587159) (lf 1103496267847827476) (lf 48934106587159) (lf 48934106587159)) (node (lf 7919747166) (lf 999900282413105174) (lf 7919747166) (lf 7919747166))) (node (node (lf 4228128799) (lf 1117012563684425818) (lf 4228128799) (lf 4228128799)) (node (lf 105565935485086) (lf 1035951066443415606) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510338079) (lf 1103486373719425066) (lf 6510338079) (lf 6510338079)) (node (lf 3260715) (lf 7453367399271520305184) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 909818389160394790) (lf 1597573)) (node (lf 35736342749213) (lf 1080990363735162982) (lf 35736342749213) (lf 35736342749213)) (node (lf 1597507) (lf 9150503897146556252218) (lf 1597507) (lf 1597507)) (node (lf 53332622901328) (lf 134705074077790) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 112710479126669) (lf 1008900880973791243) (lf 1071967774337515594) (lf 112710479126669)) (node (lf 15369281669) (lf 8486511165991677591580) (lf 15369281669) (lf 15369281669)) (node (lf 50032947060803) (lf 1080976068271849548) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805189808295) (lf 999910174259494920) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403111059) (lf 126453166161974) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 864790088797044788) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 9150666049822886068324) (lf 14027448525) (lf 14027448525)) (node (lf 2023635) (lf 8191246158425383026700) (lf 2023635) (lf 2023635))) (node (node (lf 87421711769747) (lf 1117004867103031372) (lf 87421711769747) (lf 87421711769747)) (node (lf 32439015923739) (lf 954865381221548086) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777877) (lf 134702523695130) (lf 1777877) (lf 1777877)) (node (lf 3350935) (lf 7231844337501482516506) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 8191327237512327004198) (lf 4630585349)) (node (lf 10805813393) (lf 8264952078723155656732) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 8486511182484352008250) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 1103503967784779846) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 253963) (lf 864790093830291508) (lf 8781623065464292442182) (lf 253963)) (node (lf 12416508069) (lf 837764092583657516) (lf 12416508069) (lf 12416508069)) (node (lf 42336231399437) (lf 1026937269984608340) (lf 42336231399437) (lf 42336231399437)) (node (lf 15235375275) (lf 7969660049559096819724) (lf 15235375275) (lf 15235375275))) (node (node (lf 10182981059645083369476) (lf 1008908580172857402) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959857203) (lf 9150422829054728552500) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906966672) (lf 134704133701640) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974935) (lf 7453223277486374420500) (lf 974935) (lf 974935))) (node (node (lf 18143888236557) (lf 1117009264881107028) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107381) (lf 1116998268757737526) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 1103496268653133856) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 936833390257504282) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 864776894657298443) (lf 909820590197129258) (lf 319495)) (node (lf 3422904355) (lf 837755298369716252) (lf 3422904355) (lf 3422904355)) (node (lf 15369674949) (lf 8486457142587358347328) (lf 15369674949) (lf 15369674949)) (node (lf 15504007331) (lf 693631310173929480) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433735) (lf 1035926877187244043) (lf 1433735) (lf 1433735)) (node (lf 11611234467) (lf 8855301941074556616748) (lf 11611234467) (lf 11611234467)) (node (lf 990906280989720716) (lf 9150621005030519259220) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16175194287) (lf 8191048000041778364428) (lf 16175194287) (lf 16175194287))) (node (node (lf 117110136283269) (lf 105562176667712) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557064724) (lf 8855355988668131672116) (lf 3557064724) (lf 3557064724)) (node (lf 46734814781461) (lf 1103500665357533196) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284664) (lf 8191048005539336503318) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506840682637) (lf 136348502523990) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592303) (lf 119852807929910) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 134701314867238) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 999883786651680794) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1269899) (lf 1116978478555529244) (lf 999917870841004080) (lf 1269899)) (node (lf 55528894341157) (lf 8412670146501176623132) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503777987) (lf 8855446067257749012544) (lf 15503777987) (lf 15503777987)) (node (lf 1892455) (lf 909820588183601160) (lf 1892455) (lf 1892455))) (node (node (lf 5436219409) (lf 116553870131211) (lf 5436219409) (lf 5436219409)) (node (lf 103915460010125) (lf 1026915279752052780) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 8412724223781565628506) (lf 16040730831) (lf 16040730831)) (node (lf 17181843694) (lf 7305676342096147333132) (lf 17181843694) (lf 17181843694))) (node (node (lf 14563942549) (lf 1116998268757737479) (lf 14563942549) (lf 14563942549)) (node (lf 65424633159703) (lf 8412697181293080428596) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470487) (lf 1103469879702585366) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249018097) (lf 8191210135125922136086) (lf 17249018097) (lf 17249018097))) (node (node (lf 6375596059) (lf 1035951066443415559) (lf 6375596059) (lf 6375596059)) (node (lf 4362584112) (lf 1080989262411497526) (lf 4362584112) (lf 4362584112)) (node (lf 6376054863) (lf 16443179056) (lf 6376054863) (lf 6376054863)) (node (lf 3211569) (lf 8191264183819008819232) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p37679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x834308520da41a39fa8eed1dd0fa9482603b805f06360de47b68e6d1ed63b2c07b839d04b200e416b91d1a3a21fd220dc31b00be07f4904841b22ad49863b487710829106e3f488431011104e20d876b0825497e81283791ee520864068820a4bb14b426b525b908a1f3a92cc07501e20bcc0218090a4af210c42387e30fd21ffc14382b10d560cda92ac10b02c9494e0188468a4a3046401a524f841203a2926c03308d146de8db82d6a4971d0438952498e7e1de28a8c0cb0dde4542923c05f0561491607f84e701951eee3dd80caa4871694323524189fa03a252eca4907ba297291fc6ef0a3148f61fe822aa47720443d0523980b601a291bc7a1240548d621284a4903f0c548ab48139026211c40f523380b601b606587b5108a1e84036800522b101ae02d806aa2ff032c8bf8166902b032c3da87b9108a210c3d0881500d701ac23a523180e246bc118522783fa01dc913522f8c2a146a916c00500d148ae27e8612a4530de43f6522782260de40b5522585ae003c0cc52238e8e1c4a910c0390129487e8d687f4a43b03dc2758794a437138c02d842508ed486602d8476a42f03dc27886890f294856411851880d7001c03547bf8f7e032a909c05b02cd18ee30d863aa42346b4412479580b61e52907c7b5019545468a88338a2b34564158516586f24592906c0f70fd9482e1ee8ba0a3ff016c8ff5209873a0fa2903d1ad1001481607a920380b601c2900c6150c1147fe01e8068a3fb03d418787eca3f7016c8b951f980b647228c5c3fd0671459618d87ed80b61f2c41687ed055e003c00291648f97016c3d487cb231547de0dd822c901720f440551f5a3021f4a8b4c015019645a43c851f3905a1fe28f8c2650609206e406881aa3df1edc065463b8196146c31d87b4a3db00ec02d80f5037a01ac3e0813aa3d746bc11551e980b603b4048806b23cf46b43d851e5822605928f1c5470bd216d2168c07905a147861eb83fea3bf080c100913ea3bb20f43fb51db812247663fc882d0f65475e12081e88f7b1ef406551d5867e0d6a88ec7f1223a0cd28cdc2592336455a8e9c3dd07fd474642187a500d1473e39f91cd8be21dea8e5c3930829472601f806ca38f1ab43a951c5a2f210728e1c34507c60e8a8bcc10122f11f063e088470f45470619f83a2a37f13fc07451bd8a16183a8a6c0d101ae45328ddc33f06b146e616991b7819645a43f951b5908a1fc28d9c3fb067146c642187e8a35f1f748d6c8430f4946ae02f91a4a3531854117416b80ba032c8bf816aa34f03941fc51878fe6461c19b51a5807601a23d7c8470f5d454e8a98336a3471ed43f880cb032a0b5a8d0c103233f013c055519d80f2017c12c918f23370b4c3f39199908e1fca8bdc24908391e7e02f918e8f37206c065879f0f7d1e3e3f287ed0f1e1e6c3d0881922f5465e3dc80ca8f2b032c3da87b90f1e1e543d0881522f745ec0365195819611dc3dc9193908620528c8c7e5231f0964158518d822645f28c5c069000605928c4c091066a1ebc8c3c8470ffd4616041918389f203a28bed17d0195460642187c6a2ff1f1c42187b8a2fb1eec88a8164900b1e6c402517b800e11da8bcc07d03ae45328bbc8450f8945d602e803d01ea45ce034914f8196453c3d05171907a1f528b0d1610fc945be0fd8164a2db21143f2516b908e1f42408c845102145a642387b6a2cf1f6411641b580fe06d23f5c00300d11f263e4883d0fd545960b2806922c71f148b0c8450f41457e3ed915d908e1f028adc79b0fd945663f680cb0f361ef20dcc07f0371455e12c82ae8373047c0dc5155866a454e06591518ffa453e42287b4a29b0134055514b81a2034c1fc51498e7a1de28a3c07f037145162838612a2871cd43a943f38e6a1de21f8c3f301c60fc27c4c7410ef109be39784590bbe15b2136c26d04de1ca27c3cf891ece1a1c7c34357825609dc1ab5141813e137a89fc7350ef544f62c88754a277150c2b251398e561dfc3af513784d200d289ac5470b6944ce1148400a2631d043bd512f8e5e0d240ab836ca25b1e0c39583950ec144ae082841c8ebb1cac3ae51298492191a893c3c90ee5449619182e8a247177c23284d6a243175425784d68cef1cb433b4cb58e820f741c14cb18a86158a31ac4330c6932be3988389078a0daa60ecc1d195e1aac3588cb6995f32e43568cb4983b32cc65886af195d306e60d8c1f0d6230723b2c7810ec9447e19b87e5223b21143fe511b87820ee288cc0d101aa182a88bc3c70ee5445641e87c8a2270efc1a4836aa223036c070803484d3099c1348728a21f142c074510d8bb6136a885c20d0c1544263c18764a20f1d243b151058bb6137a881c0cf01ba0942880c72b0ec943fe07182508c77211441146358106140425b462f8c7618d43b946278c5e189c3b9460d8e620a7433e42a7810610b415346098c1a039430450fd841a18c427e860e854f132c27c84b685270a9c1498034a1f7178c87cc3cf0ee543de38c83c921eb178c3b950f384d60ba2878c5db0ee543be2fe85bb09de1dda876c69d21b543ae08e812703d11496292853901d143a609381b2a1cf439c669858f19e1439e2c885931985439639d8754a1c7153c2a88034a1c31d5486fc70b06b143761a283d50741436e1358321057943662f490d78a8e16ca86ac33105e9) (ReplayFast.packedGroup 6 0x2ce03e80b2815f01f405746798e5a19e21b7c73106dd0dc639883708fa3019487642bd80ca0af2174c08105d11f3e04090f28adf1cbc2b7416f80c605ba056c07d015902ae03e80aa816301f4058467d8e5a19f233dc72d0cf515d639785748ae31cbc2b8456d8e5e15b22b9c72f0ae50db6398836c86e71cc41b9436b8e620daa3afc72b0ebd1d8e39587628ec31cac3b047b780fe43a20d9c07f036506c603f81b0836f01fc0db47b38e62444a1bdc06521b5032e19591be80e301c4065902b20d60dec7f98fc920a23a3c1ba8f4902e642222a5d11d05a50dd607d81f304b201dc187805f021a06f401d91ab0f4221143c687cf0fca00541ba837c86f705dc84443758336463c8ab86510a960e7c0f3c7450e25032e03881e70f6e0c441bd80cb1f4e3b747d88fa100ea0bbc12c87b2819707f41ba805f019639fc7808fe701ee00e41fe81bf00d347ac034437580ee0c4480e8e7b1fca3bd41ce80f7037e00e4177837486f70dec0b8831100f21f4479c8fa71ce63b7412c82ef05a61e963fa88430f4a1f1a3e8c07902e20c440fe839d0faa096416b87f5108605dc3e847d580f23bd47a082ef021a070416a91dd0331079e03881e70f6f3ef480f904900ee07f41ce831b04b20b5c3fc882d0fae41940bb8fe906fa05cc7a2437d80ee04340de819883cf01c40f38fb1203a39fc0fe837b1fce0ff41be8f4302e6412a3dac61d2461106e330803486fb03dc0de91eb23550dee0bb904a83cf01c40f3837d019639cc7d087b51e7205cc7e240cb84b2017c03c831103fa0e743ea82d70fea1fcc42188470fd21edc3ed87ff0fba05d40b9909b1fe23a2407a83fd0462462c20d918f019618641bd86cf0eed1f760fe805f00f20c447338f3d01ee0ff4118918b0196106c8c7837b0d9e17d43bb437d862239ec7d38fe501ee07f41ce83fd06fa3d040b990248f6b0ff40fb80f704b2017c03c831100fa46ac3d087a5108a210c3da87f10fba200406582d3046208ac8c582eb05da144c0dd8fa523423f4a3eac31100f209641ce82d70fea210c3d2805f021a120c0de8e7701ee46921bec1bd06fa08aa0f3c079062201c40f3825902ee05c43e888430fea0b5c1ce8fc48fa31e947448f470f8f03dc8d547c5878e0c020f3c07102ee40920f2c1e70ee207923dcc05f0fea495c3f947b385a61fcc42387ff0b5b0c4407d83fd0669120e03c81fd073a499c0cc437d80f21f7c3ed883d108e1fdc3e8922486eb476c16a42b180ee0e7418d825905ae1fd442187c704c307f402f837923c901c63d98261205641ac7e490511d1e3dec844837503f603dc12c8077061e017c1588f4906fa0ac47a480f700be06ec0eb8ff300e211be08981fb01ee1e843d2884510861f143ee921321b208b2158c11301ee096403b830f00be00ec8d587a1108a1e343f291a3002a0ac4270841f08de42a4033848286eb07ec07b825900ee0c3c02f83751fe61f540dd81bd1e920df61be82d30b5a1fd21bec0f7061e017c03e82eb05da405c02780ab0166033c06a810306ce42cc1be88430f72032c27290a90fd6120e02f807109061e8433f884523211fae01980310552448c0b0437d80be0df23eac11303f601dc02f819b0fa616b6421837d8f4a01c21bac11303f603dc12c8077061e0dd416987f510861e948d5817d1e910dd608080f700ee01f417582ed22f2405c7a4804f235602ac3d081bb108a1f3c0cd42618f661fac80f901d1cf63e9c7b4831100f20e7402d80f703fa044c7c1837d06ea1f540ce81990b5606ec7c98fe507fa098481d85ad0fe6211c3ed9201046116b607b805b00f20c4416b8f8f000a040c81b8069207a1e9437888431002462a130c11300f216b43f682d704c21c4a7c9c1bb00b601e418881011f1e1fd442187c71f26435c0b34f9381ee016c18887ec9f1f01e403e82d705aa095c175919f20111fb63fa87f31086211c3e387b724d2059a3eac0f700b60e7403c83110fa61f54421883d0f4a1fdc3f64f8383fa03dc02d839d062247943e288450f42016c03c87cb105a1fe43f6d22d05ad1fae3d9807d00be0c6c3f6925f06f23d6c7b68e6d1ed601dc0fe80f7073a096416b87f50fe61fe44218847105a1e943f487b70fb61ffc3eb82b1019619fc27087eb0b563e0c7c7919b1ec20ff48c583350dd21b4417582ed1f263d94373804f01a6038c055860f037646a28cdc0f702fa46ac7994f8381ee032c92284f11f163e0c24291c91f011fae07b80770fd606723f6c31b233639cc7de8f5b01ee08043f6519b8636017c03b926f03fa0c6c90690488f6747448cd925f2412407c80e8e7b1f4e3bd41888079073a03dc01c82ef05aa1fe441687b3012206fc0e08fe524d705f47a0520986f248247ad519ba3a2466c8e8807703fa49ac80f901d1cf63da477a8311073a016c17782d50fea210c3e391e4a4d707f403b805f063649ac74190491eda3c1c1ce8259022603b401c82d70fea1fcc42188470f261fa43db8015056a032c93ac41f08de19fc2709273a0e249c60338482a4d70c6c02f807724d649be1ce825905ae1fd442187e922ad49b61068612a4d70c6c0fe920da41a3daa934c5f901954746815906b1f9241447478f1700be0c3c03b825901ee00e417791d105a5466e7d38fbd1dba3ec402f831b00ea0bbc8cd5267a3ba0b5a932c62d24c7)) (q (ReplayFast.packedGroup 6 0x194603e80790ca218743de882d23e61f64169822d05d640aa328c4e109ce13942748e9f1d2a3a8410c80670ca1011e0f98259061a011c73381bd021a441c8a5404781f6087412c805f061a01e473381bd021a011c73c804f0fee0b4c17580ab015e178c0f483c9061a0964733810d03e606f480d839907e117ae2f785eb02ce47d40cd47f783e61fdc8cc91710fbe47bc0cd822d09c216ac2f586151d3e08643054f61900a46cc7fb4ee98d8e195433182a88f4b10ac938479985aa096403c807107a61e6407b87a51ec23ba27fbc259236a0b5c1cc83ee9ec31e943cc80f705aa09641868f6102fa3c34177803921b53fc612c8f33861a3cca7b0c7a50f320b547b080f704b2017c186807902ee060c7f182ef1d763b2c792810d00761f1c0fd87a1105a45dc8b6878d09c2059c3cf841f0afa19fc9388f1c9fc7096418682d30fea46b47b24f6184b20c347868f4705de1f1c90f82d29e7b16ac0dd819a8f4b1e943cc82d500e23cf47f890e91fc6013c07b825900be0c3403c81731ec206047fe911d05d63fdc068910924061e848da901905ad3fde0b98f61022607ec02f8079015602bc0dd912504323ffc2bd8167222a1e9c3dd923909ce00fc7fd84d31fed449602f80792211448e33f9270a213044c0fd92030f4245dc92d882d02ce066c2709108a23b096479951098bf216ac3098ffea20f0e6480dc19923ba0b5a79ec7a50f3243a47f1804f05aa096418680711e7a04343e3803b0f421e8c8da915d05a60b5c175903920330e640dd914b01551e963cc82d500e203dc12c830d0f4a45e47aac2eb1e670b4c7a087f48f4b3ccc3d2804f21d2040412c830d1e8e04343e3803b0f421e8c8da915d05a60b5c17580ab037640e2799c7a5009e102c0be81771e653d468ad87a924053cce8748101041603dc12c805f061a01e47b287a10f4646d48ae82d305ae0bac1cc80ab07de06ec1958f33021a00ec81c4f33a4b63ccc7aa81fb022620b40cd84e909ea16ac7a790fd1ea13d9607b92028f4b43a480990e9020203dc12c805f061a01e40be817721e61e9479f8f6503760bac08687c7007607ec05587a10f1a20b400f805122da138480c879f084219fc938901a9e9b03dc3e39239007e3d32879c259061a1e941768f3f021a1f1c01d87a10f4646d48ae909f85ae40e68dd813a8f4b03dc12c830d22120b4c3d28f3ea06f13ec9385025a13a1a1c7f2d009213d3ba677482ef21e53da629b87049cef0cac28480e88f331e6473b4e7b8a5a1c123f1c30d230e0b4a023c259061a0bb441a804705a51e6603887991d111f0e19583f485ff013c08082ff0f73077405547998416102c3cc4443905a4852023c259061a1fd43f187c323e6017c03c80470f72110a3ccd0090d89194619580e88887011c3cc8287027a1944221866e9bcf0e641fd83ee85ab379c7f280fb00e239ec16a8ef505de06fc01c809121661ec216ac2d520493d068d692028f9707cc0de803b00d10b5607d830d07a6441c7a0804d02e63da40c0903905aa480c17580fb03e61eac237880f037602ac0598103097240dc30e87b50662147216ac1f30f9648dc0899177236a20fc16a8747073e0e0a889c10309a602ba237c11303e61e8492d846f0335442612b803d21b5441e02d80fb03e60c3403c81bd021a00ec91c87a10f461e9c92d882d22ba1f7c0cd813d045a15142f585b2a02f02448ec82d29bcf379c77a80f105de405c7a081c1008202443d891ad247239ea879c4010a9510c6218842f0e511f2e3e587e923e6445416987a7000a48e281dd23922c61fa26f3cde72049402619583f69bcf39ec07b807121d249ac804804f081604041058de7021a00ec0bb818324723da481c87a103f643cc8bb81bb02ce02ac05682510af60bfc2ed903b0c661dca879c03b021a07ec91c87a10f4645dc8ae8165027643b619e8358a1d303dc186803d05da095c86dc2d30fea42ce8d69238a1531dfc8804ff381e2010c1798ff2a0a3453c3e3503d82fa3d0a815c1bb0155405e0be90248f6b016c3da454b861a152a7f9c07523113e4e02f91589f1f01ec90e4f83861e485a3c7c0610f1d3dee0fa917489070c5c2414f498622462a747c07b2469211e18d9226908b04348f6484380ea47a2420c1f524a920fe0fa9212907b07d48fe483989ca486241bc075244120d618a919c80df016c037419980ee0662157c05f055d025603a809485a701e4169419b80ee066a0cec077033911de0308476812301d404844a380f6128a23ac06108e911ee030847a88f3018423c42b580be0ad2159c05f0565059e02e816682d301740b4416580ba0592250c07b0941024e03a8092812f01d404b48338a2a130a16bc07905ad129603d84a485ab01e416a479390861e4a417c84310651f8e42187e28f87210c3e1482d908a483a3c6c8450f1920ae4228838903b211440e480d901a2102414c80d106d207e406882e901f203441447f9905a20fa3f9c82d10691fc641e882a8fbf20f43ef4791908e1e423f0c847101d1e7642387e0802b1e7400a47998f3200523cbc79700291e4e3c980148f231e4400a478d8f1a0052034c0f500b601a23f6c05b03e603dc01d81bd00d11fae02f881e8fd3044c02e916e86fb07cc1be47e5877e44ba3eec08122491d9639587648faf1cac88347d58e56442225bc083096d) (q (ReplayFast.packedGroup 6 0x1f8c41a919907f647bc3678fe486eb013407d8f3305d602ac0dd837506ef05d484d43758c3a480c8d7822c8333066408190991ec242720ccc46f02770dd47a34047808e04ec80f8fbd20923c1c03b83771fd207cc0778e83007206647a2817308e23db21bbd0491f7a3c1c741819902fa3d1216ac03901da405a0ccc1c1021a00e40768259062a48e43d087a3236a457416982d705e240e209dc04700e2078c187813b01f606647d88edd04b20bbc16a419988e60ddc7808039037e07cc07d83d300d248e43d087a324b645741be8f4302e63dac089883d21ba06621bec10d06f90dde187825906ee00e41cf437786ea3aec0b981811e4a0c3c07d8ecb022620f41bb837f0aee3ca2239c4731cfd1e362ef856e88e71e342398e651cda01040b98e668f1b0964187805f0f191fde78e86891e511e36089807701f6399417781bf0fee0b4a239c259061e39941cfc0fb037e0bbc80b413b83c60c3c023813b1f623b7412c82ef01e20b5616987f5235a39cc01c92388277078c02380710f323c047f38e7f01e20c3c09d81771ed504ee01c92390f4645743d091770816082c03b805f03f6044c81d8167105a0ddc16a905908e6095481e81c106b204ea16ac4e9201241820f1cfa705aa4072023c071008e407c7de90491d060e7c7f481e320e603d40f9831504b20f4c3c692390f4245b48da87eb0f3e0b5c1a28745070a01dc238c11308e11e36081831504b200dc01f906f09a63d540574471862a096402f92390f4245b4416878d24ea1e7a0f1c0f503e601f42388f6d042a05cc7a2803b01ea07cc03b83150f9648e41fd87a103c6034c7fb4471822601dc238803f20de48dc18a805f22da20b43cf84e109ca19fc3d2907088e30c5412c805f24721e848b6882d0f1a1e7c27084e5083e11c21cfd04902fa3d1401d839e9d2b44543cb439f88160e7c83b44718cfe49ca1cfc10104160c5403e806f0f4245b47fb879f01be3a520f1c0f9062a017c91c87a11fee20b406f8e9a808f01c4023901d1f6239fc02f830f00ee03dc1cf8f4302e63dac0fd811302fa3f9c0f1905908e2403c82f8367009a05cc7b580f7061e017c90187a10f461ea48bb882d0fc220140b384e108e6094c00980051e723a8482b857d1d393ce608180af055212e4269866508964152750c2eb066e1ba437690611cf21a4c363447389c245b402f92470cfe11cc82b9271090a107c82a803f0f1911c602f825523fe00f47bd87a10f461e44270917722da107c0b3924708e219fc938905683c705cc7b58fb103f601dc03e87c703c6034c06883f707f61ed474ec18120b51f1e4169236873f3ec41e9810d00760e7c7f381bd0f8e1e843d1925b22ba0df61be813b0fdb0cfc1d0439f873e41640818fb1021a03dc03b830f00be082c20581771ed607ec3e387a124b620b4804906109ea417431890fd1e7a09421cfc0f71f6201dc187805f00fa0e7c7f381f30fda1f1c1fd87a124b620b41be81e3073217ae06980d107e90e7e07b8fb100ee0c3c02f807d0202078c0bb8f6b03f641420f1c1e309ca019c82b40479e9e040c74e8259061a01c41e98fa501f6011c7398ffb1e7201340b98f5b107a0ddc7f882eb015e134c7e7803f24721e848da83a305ad011e7a781031f4a3a740388047073e05cc02681f301f6040c286805f061a01e47f882eb015602bc0dd84d308de3e047c891f90f421e9c8b6882d0fbe06043cf822d1f1a1a24343861909ed11be7f8804d05d602ac0dd846e873f3cfc02781f301f6040c286825900be0c3403c83d31d423f8c17580ab015e06ec2698f4d0f421e9c8b691b5105a1f7c157879f05ae08b43a286890d0e0e7c1c281f3022617ac27b440d881a1dca7a7cfd51d3a01c47a78e731fa63d847eb4f4f9faa04047d080eb1d3a0c34038804703e63d3c0b981811ffa3d8407580d101a63ffc8644ffd861a3e2c8628113107a0dfc1bb90c70aef480c3d0917722da20fc3cf85770d061c4a7a7cffd1e9d3ffe3da83fb24063fdc3d04ffd9d423d8607580d101a60c3437892030f423d843d44fa18f323e827eace9d04b201c41e98fa501f63ff47398fd31ff63ce4026817303023d6c7ea81f50c3a3ccc90182eb0f4e02ac3ef91f69ffb3e9474e80471ffa01340278f3e9ffb3ff40b981811fe20bac05580af037612e407d846f1f163e447c686f10c3a480c908851c88df03ec2374ff181f63fc27fec0fb043a096479f8f3305d602ac05785e303d20f347744f4f86ea3d3a7d2ce9d04b20c343cc8e731f4243a40be81771f4a3ce47ad8fe3009e00ec3e3810b05d61e843d180ab236a45740dd909e9ff7096418687c70f4245b48da82af05ae3d4e1a283a29e7f43a487981bd1e7d11be23792029d430dd47a94e9f861e1a1c376911f248d3a7616a8fa69d37139c74d821920e93a6e27084e901d20cac83c4e958d0e1a2483c8e7720e11946416916683c7139c0f1821920b9078e27084e901d20cac830404780e2011c06980d107260fda023c07105aa1e640238173009a03ec0f9825900be0c3403c8d3d1cda044c0c08e9d0ca23a6c0f187bd232e47cc8c082d302ce0bac2bd80ab1d3e078410c84fd0c4e18420f1c1731cda044c69e804d04b20c3474a82eb015606ec0f081e320361dcc1cc840d07e13a562708259106a1f8c33f86e90d9e3a8473cc32b0dcd) (ReplayFast.packedGroup 6 0x40762d387649fef0f4c7fb4a21849e107250ec5430b1a1592501c64b0e2527b6325867093ab169c2ee86408fab0e543ea49b9829e0db24cbc29506d525de0ab838b06d924763c1877291bf17643b94879823206c20f0c91d144207843c0899711be280a0f0c977143a265c03a81e110f201dc0e3821d11be280c80f9186932f24742d48a2092ef078443c807700f601d40e3821d12ee237c501901f0c8e1434295905e91bf01dc03a81e110f20724095807b11be441c4dc91a913d925de03a81e110f201dc0e4807b123a2884395902514063ff4883901912ee27b44cb85a10baa26e44ea877291bf078443c891d144201dc03a8ffd039225dc0958137225a237c3908391213907868ec8a030bba40740f089ed00ee01ec03a8fe9137241c4137856d20aa265a8f4c43f0ac5476603d807703c247628f2c56d20b71c8c33b501d83c240744f65025923a169c510501d923a28844a385a71405251e03b807b220d078648e8a210bae407439587730f0625dc8128a1d00ea01e482d891d1442175c80e872b0ee61e0c4bb807700f207844a348a78a9a09ba0f0c1a9123a28842eb901d0e561dcc3c08a03114e01dc03a807903c20b8476951dd86460fda8dbc54d0ad9409680e85d723b9407603b8079079a0f0c80e48a78bae2474510872b114e46dc50e48a78bae2474510872b00ee01e43b98783114e25dc0f681a9128f46844a34fb18b4646a2453c91d14421e045018fb1114e02a48124fb1923a28843c1919f12ed07862eb81d103c23ec28eec91d1442464639591b69f632474510872b236e01dc03d8079232212bc2e685cb1f621c8c36083250a161b9a8edc1030a7d44b648e8a211ffa44b44bb51d9a20e27b28e8c27f05f147263878672a36f1dfc3b951b3820602ba84cc277207940e63ae871d0cf1275609b9038923b24744ea89b921e6176484c8a02923b24744ea89b921e6162c838856ea35717b431051a98ba615342b749d58e6a27543aa51a586920ee22ddc5fb0b75468e2a68572a3430f5c1d2519f80ea01e482c519d8d961dda8cdc7870dfd46464cb90191439463e2c98754a317117c2ba50618e6a41828c4c7850ee5461e3c285370c8d45d62f38776a2cf0cf41ee838493ab163c4ea510f878a1dca84ec3c506d9247648e89ed025601dc03d80751fd216e40e489b90e22427443c491da2ce443c501812b1239452e170911a923b174403b8075039221e48a58947123a06a489f85e70b9145be3588752a2cf04ac2a0854d137227548acc58f0ac9455e32a86c0923b0f4c2e883c303520ed438d8773123a1e241ee8976a29701dc8e1891ca25f0f4c1da51258baa12bc2e3511d8bae447288fc43f0ad944760d485c8a21f4264879510988be19da883c5ed0b6d41c603b807b0a82153483850f38e6a1d5286dc7870839432619183f4a18f1e1c3b950c58aca1c243aa509d82ba427284fc7070cdd42761ad88dea137196432b8034a13316444ea50918a1a189283cc54d0b8d41de1c98412a0eb163c872507387821dca838c5b913d941be39c8754848f091c11c80e8a0cb166c31e50618b161d5282fc4c5132d41760a8856ea0b7229c82cc33105ed415e09b81c8a0ab10fc26350518b1e1d5280fc07700f617442ec901ea0970b843615049830207a281ec6550cf140e61e288dea0570b841d95025a032265a80fc9b91fd227b280ec94711be406e19f83a6a03301ec03a8ffea02f0e241b9500f8e661d527ffc51509893ff603b80751ff708a40e34ff7843a105a7f8c4fd0a7a03a27f4c5450b713f9e02f88192326456c8cb800b248d3f9603d84ef10593f8e03e810101d13f5e2ea85cc9fab01440564f5f9ebe07ec7ea4f5f9ebe3d641018fcc9ebf08040fe82051ebd1f6e08287da9fab07fc0fe8f7e9f9f10947b94fc58a0e081c3db85c1048e182a7dec20d020a49027d3c31107fa0fa27d2c03f1f4303dc91c4f918cb61b027c6c0f1097e011404a4f818bba07ba7b9c4771edb48ec91c4f6b841e047c0d847b78b821eda7b0c6eb0d0a1b62322c5a50c7f19143b4863e9eb71f543b282509eab0ff40fb80689e9f08041bc8164836b06c40da81270b8d1f8e17682570fc53d363d09238827704ec373441b8cc6106a7a3c5ab0c153d1627e86108d271a4c34c87289e8717843b94f3f886e10d43944f3d879a0daa79cc079062e0e748db4f338d1201bc783d161248d09861bc82610f920aba750c37902161fac3e481649d3b15142d94e9b8bd208b2744c063042a03a2741c039098239fe91c8e79a3ce024a739c6550ced39b630a860a9ccf018c9274e658c9619ca3edc63104a11e662ef87728d9f0f3c183457787da03a20f1c21903c5152e37384738cb61b1a238c42108e901c636e80e8808f011c038906488df20343f7439f822e05ba065c21500c6032a1bfc22d01261ebc3ed4071808e01c4825437d807206fc03443778a1639e21bac50724e10b5618786870dda1b620f1c32b221d066632a86c68277196c3534071808e3f140f18259061e01c417780470f3206fc16a8e8880e3011c7e280471e1a1e640f1804700e23a240f9813b033203ec1878f73042a0dd4069810321323ffc1bb4375842a013407d8259061e0dd484c837d015602bc0dd84d3212200fc034923907f61e848b690250f3d0df612c8079061e017c17582d30a96)))) (q (q (ReplayFast.packedGroup 6 0xe4c02380d911ea49e406b82cf032e22ea167c33d06b20b3613b82c8832f0f1495a4195a09a3c441779066825f0e4c24f408d8b4e1f52023c393011a1e240238135025d011e04692a30b62011c1c988b3110621dc041807d010201fc4cf808f0332065476b89f6832b286c4cf80d901ae01f401680192536270c23483f9088a0f8c789408d808e1d841c9891f1e16267c94d89f71166212c041807d00e60064040802b00fe066450d8fbb11060f242f081ed02ba23c4154827f1f463bac809900b032a065c0468089059a0b3c24e4fbb933e01f403f808f1daf064c76b4f0b810601f42ef845909b93b1e13f82f4923f011c3b085b1068a270c48f8ec70106020436386490cb61c4c3a28a229d8f020c03f85410a8a3f5c4fb491f808e1d8445985b1133e270c06c80d7010601f401680190102066450d846907f211141f1904f1e260bbc834488b8f0e1c123b0cf0b1d8e21ac3b08ec70726222c06d80d700fe2724305891e8ec30e4c7dd876110913eee76389c90bda273a79bc08300fe175c2e5437d83e60df2785c3c907261e0c06c80d707f24a12763c5b10726036c06c80d71116182c1fc8e9507c6423274ac5fb0be2279a4c4c42522d1247e0c98fc691f70e4c424488b8f060e4c3b0875e90b7145430f48498f061d7a3b0c0db01ae020c03f871f0c22173a2d8c047072624a424fc7830ebe04d604180810e3a1b1a097c5a70ec1011e1c9927d010601fc445927b24e6011c42d89130b622404097890d0ba2172c2e689070bce150438f87230e72163c2c287770ea211ac34286cb0d42247a097c901109201f4039808100fe064c7f4887711f6023c24f8ed31d8e07240e382cf026a04bc74a884090ef176c78548558bb63cda2d8c7890e5e4a6c2ec890d0326020c03e8019010201fc7d58ed705e23e8c8878ee8808f222c93d839324e6011c2d8834500fa01fc42a8193074e3b5c1778fba90ab49ec023929b13ce093c1c9927d0b3606322d8c87324f217643978773078a21541a2873b23760d6c808875504ee04ac43b858b0ade1c8c33c4047911649ec02380db01b2020c04085b1033227f480888d50e620f1436286c70ee6196c3c386e68b63222c93d839324e6011c2d88f0b068a1cec041807d010201fc36286c70d961c8c32485cd1312023c76b8193252e1de2785c08300fa4ac22d8c8650e7641444354047911649ec1c992731e16176c2e88771068a1cec2d892b7008d16c6041808110ca49ac4374047868a1cec06c808300fa0204015807f03321b1c324865b057a011c4c4808f0e263b5c2d889ab13e627ac35892bb888a19ba4c4c9890e2615144c74f0b868a1cec041808113663c2c2ea89e724d7151493586c69e170e4c4398993011e26cc041807d005a0064040819913fa11a42228f0aa4e74a8c48992c324e54a0e2228562a4f701f403f92bb24f64a0c1e492c0a507222c95d927d07264a0c93d92c510ee404442a815721ca162c0c552c5810602040cc527ba50649ec30a9272a53f178c26d527ba50649ec4325273868a01f403f83c9048207ac0f285d70256053c1ad9272a507185403e807f10b60f249619283120209040f581e50bae04ac94f52c3879201f403f92c18bc209040f552bba5764b04480929b121a064c8f18906a5834aec96090e50b222692960c34525360f8c1d1819321ca4afe2c889c8a577164c87292baa57b1b2c3bc52bb8b261d5439c8906a5730f8c3bc52b78726036406b8787256b0fe420a52b38db61bfa445c88b072649f439d87550b164acc450824f03194ace2c88898a56314ac26d52af8b3215b2956c73b0ea54aae1e392a980fa020418252a7867a0d6a951c3c900fa01fc95152a58ff21ef2808c27f2375127624e849f22d13cee17882ed1e093bb677682ef20213cde041807d0a62136a772c0811e6e3b940df81c11e753b9679b807d01023abc0de8ee4a547177412481eaa543164c862527391aa231493988cca53f15942a2890ca537020c03f85d325354a76095835aa53715342e6529387964a4a94cc50d09293cde03e808100fe3b4c7ce81c31e6d4a5e1f1890ca52b00e47e7c4eb1f9d4a4e14a8306a5231cec1c2528f8e62443a946c02900321cc43978160a51717b42da5289807248e48f38836a50f26ac2c989e6a50b090420b52839202164c489528180fa01fc2ee824303d549fe1eb913ea4fb00a406b816ea4f7164c872527981b6036404180810f0e49de2a586c4a4eb0f1c20e52738b2615142b2526f8ee21072935c6490e2549a602880ae84e309c41398728a4cf46cc1e780aca4bf1844068853e9027204c2525257822645fa92ac07b09da20b2927c31b040a465a922c15306e5490610883af036148d610580e8a4630834074522d84ca0ba2913c5450b6948963588674a443483c074807f0771487e25e84bb1d6d487619883fea4333db423a5217820a040475e438789ca3db423c438187021c2c1c35215807212f404947fb901a1fea909c69d057948468f38090a41f020419180e8a41b175c0f647c18ac21f0491c52098216044c75347c18f8204f2900c125228d45fe02e917ea3fb015c01a51f7878e028418251f5861a095c17682d2a3db13cc3428476a3b31bbc19c512d841e427608f816ea0e308441d790c8a0bf0ebc3ee5055811e1322812c5e3015207ba80fc4bb0c3d) (q (ReplayFast.packedGroup 6 0x52401a54018bf616ca9ffc73f27fb17ec3bd53fb8bda44fa9fcc0e507ed4fde2fd92e6a4a3020c2b6856f085a49429fac5f119c94fce2d0856e923b0f1c48e53f18b2243929f7c21107e94fb609591d4a7d71cd48c753e987ae0e829f3c02f228d4f962c7859319d94f8e19e835ca7c31ac495653df8a5e03a29eec21d08014f6e39587810ee54f6639a875527af164465f53d58b1a33e29e9c71106b14f463a083dd0ef14f3e11a80e8a79b06840f553c7887e4b829d2c13723a910ee21d93c684e709cc9d253cb8d5e450a9e4c45b1e154f1e2168676a78b0f4c3bc53c38c964c6a9e0c2290395079e19e81e6a77f1d243504cbb8bda17c465d53bd8bf633ba9ddc5ed25ad4ee62a28eeaa76f04dc0e5444381fe110a9d0c54327414a2e2a2928aa76b150c8ac5345a68a063248ec72b12394ece39c913ca76317c431053af87ae473a9d6c58d0ac54eae09b8a1ca75304dc95053a78a621c129d2c2650cf14e8e2c7906ea74304dc8ac539f80ae137a9cec45d09bd4e6e09b92a6a73304dc2b25397955e04dc67053958d9a45229c9c20701d14e4613b835ea71f04dc1ad538d826e0d7a9c5c2990cf54e26114938787ae10029c2c5930b1a277a9c1c2990cf14e061c982c6838b08a40e251cb878e472a9bfc1370ad14df669783791a4d4dee2b293798e220d6a98fc5930b1a2dea98ed31d0ea93ce60fe8f388f6b03e43da4f3b8d5a4c7a1bfc0ef06fd1a3e39e868e80d703e40354eed9e763bb28ecc0ff23b1493e02f924ea5ff03d4116525f89fa497a1c3c0f9070d3d862798f609d430804750426186360982021c04325fd4a8e0ff92a29e23175478849d5848627522ddc5470b754dde3c28f689d0703cc7414f4981f63d229bac4ef09494d9e2758e8ea55f176495753178bae4d9a971c21325c526e6109931681270f344dc40418082024a970c5e325c14dce3c3927492ef0f144bb53718d5627b2909c32924254dbe10c9008a4cf040c93347db841a1f6a420c05d108120de0768836a69b0d249a645c1842617023dbc2130f6d1f3e19087cea6db013c154536b8d1a1e3a9b4c61b09894d9e0d485caa6cb06a49b1c5c90e4e0ee29b0c07700f2406a9afc50b064a03a29aec1510ae54d6e01982bca6b3093c320535780f601d49aac445098d4d4e095835ea6a30e5c880534f8e7e1dda47dc74911f54d361df83b2902b2054000800d24311ee608087b8a6971c94353534981ee1e3a9a3d16324714d161cf818ea687040c058534185da16b23c7cf730f1d0ad612c82b4a67f014c0b0533d8bb215ba99dc6530d414ce666f8445196d210e01c88428b83049c2e047c98f9205a299bc54d0b914cd61098878a667197c01a53318b261d42997c7870e054cb61fc83f7077a0ee2995c1270b8a451a84ec21121394b8e28192e287230e443af53298cc212b436053278bba0f3c8c4532584c60af2991c2e106014c8602880aaa63f1cdc3a949afa63a26bc2c889a0a63b164c2c789caa6370cf438952c78d1a4b1a3d6c5e303dd0dfe020837e84bb097438944a38f5a207425153198db61a9298bc5c303654c560fa80fb22fd4c4e1ee8902a6230e5c4ef530f89d61094251530d84064c2e2c18166a6130cc420241dd83ba1dca983c20122c94c162ea84daa60718a40c34093838603bc049437f83860dfa980c37910794bfe17980948d1f1b3434752fd8d9a4bee1ee9148a5f309fc1af479f862a1e7a97bc2f322a54bd603282c4a5e70f1c18452f18e160d6a977c6290c214bb63298678a1eb1cc487a52eb90fe08a44c046a98f0e445a352c6a90e3a1a92974c00d08f54b9e39a8776a5cb12bc36052e38b86183a970c0a909bd4b3612a92cc89431094250525783f6495a738c5450ac539860b081849cbf397c73081c11ce1397e0e181bd1cbd4b7e13f86749ee7004c0028f72a5ab0f0c96a52dd88961f843d152dba3fe1e84156882ca5b3143403384949d47481c19b4e9980ce018c7518e6f0afa3a62852c3970b52411485250c38e7a43063668776a14b018c03380652142425c7bb90270afa1d8c3a489d30d124292822c0e101ba184281ad0c1208640d43429044a1834b64860868721854b66344868d21a54b5e1ee9130a04b0f3c81252d58bae06a40f450f5879a43d2969c3bd08314b462eb877280d71e9c40b806aa59f1af435f86a09f4f07dc7d352cd861e3e4a3c7c78f248d4b2e1e083b4a5930954963c31d248d42ce8598824804f007c013802d0066438c2b852c38cb61b22960c6e30cb61a8295bc4cf256b10b425b52b1821a07040cd45c18b82451a952c3c321e94a8e2d7819ca52f10ec39452938b8618d215ac315056915ae02a84690ad61252942c12302dd49ee40686d8a4f34a9436c5273859612643644643848e190a935c1930b69494e04781caa22f0ef43b9510f8d62450a834c789222d40de2499037092d419e2ce826ea09f1c3c1ae46438bba190a826c6b1202719c4805c7070ea53f1e105920e9f771cd43a84fa38e1a157c3394f1383d607a402680ae9e2312bc26e4f0b8ca619da783c64b0cdd3bae2f685b29daf0f3c0548304933f114c2318034923f006c92948f587ba100245dc59b235111ce041808108e5220e9558046909704ac1ae4761808e01f404092928b630a541b9449f8d5e1d4a167c45f0925065e7839238808f) (ReplayFast.packedGroup 6 0x57462f090e3006a05242b755cf8bba4622ae6c1ef03da08d48a355cb846a086aae4c0a9253d571e0a78372a4170f5c90555c5848618faae1c73d1809331e65e85fb198d20560308814ab831d2c3944c0b98160f8c5d855bf87ba0f5c5d6411b8236047439455918e6a56429e7c23f279d56f60f5817f03d956ee10981eaab73178c26e55b78caa4e0aadac2591e7156c61eb9394a71715542e45363879e195417086c32b624e2c0d485d726c64dbc1db55b18caa0b8436186c701061cb4ad795b127174e2cad9c2e11dad4e2e17086550d8e1b0c282938b096d15de1f58576ab6356b41e781a90bae4d8c1db904503c556be2ee9068ab5b0f3c04e8304ab5744b40f44b958d5a1ac45ca55a983521732ad3c73d19f5569606980d107ed568e58c827f172d4886294853d2441568629b8494ab3f55941b5559d81ea48e2a97c5452a5d566e3aa87570e721cec3588be6ab3316948c35597963609fc5cc55958a56564e2d28496ab231cfc3a08be8ab1f1d243c085a30eb9563606a8612ab170f7490e55898a56490aa4dc5452935561e299852101d156162f0856eab0710fc2495581825615baabfd29d0add55f612090daaaf7162c8725579815e07aaabbc5e12ad54cce32e9332a4bb116492e557584fe19c2a89c65f2a2555ce0c895718e2216d2ab7c787082955b62c8859315e155ae13f956986be0d64095870f2a7e15caab3d0ed159d5596145829b0069558e24c85b2a1b70e4c86d55238692548aab0c7872549557e39c873b17c55576872906f17c5556e1c182ab058955662c990e11ce219b43ab555781fe1bbc1899152aaab164c83755538a761c02aa8d0ed17a1553e05287aca4470cf4911554d84fe4dc2aa5c5e70ef555260c881e8aa8f1634a0d55458e1216d2aa1c5150c490e3e1c78762aa830e5c3b1553f887e19caa9ec5ed0be233a29f9c15127e5537e2f694dea5e34bc43bd53d3a7a616d2a9dc17302ee07a2a9cc45929c154de2c68cb0a7bf147c9ef55359e7e49c2a99c43f0ced54c6a7a85ccaa5f150c632552d853a0e343d9552b81ca14faa94c7352a4f439c3aa5525871a024aa91c38b012554860c89226aa3f01440f646f78a2a1bdaa8ec99f0ced546e15f86a68d031a0498d51dd877247741da504983064122a8cc3d3272951b6a3690d4aa2f164c3105515a1ca2ec2a89c2b90d4d54460c8928aaa1f0cf41c24c998b1e3262a86c5e725cd542e1c9818eaa131644647550783d207b408080aeaa0b1d543848562aa070a7c33e5501867a1cec1c154ff89fa129c26b402180fe0084a7654fda9d20eca8a0c105228153ee83790e5120553e60f794f7810a1322a7ac5030c2153ce2f885ed16e153c629f8490a9df082c0f454ed876a0edc04094e8a9d701fc04083b6a9d30d3c1a88034a9cf01fc03e81eca9cb1cec39c8bb2a9c71ce439d8be0a2bf04f48af822ca31b01748c6534f8be24d3aa70c5e102a2167c2ba54df8be23192a6ec5fb269d5236a468358a9b704ac9c854d98e5a4a92a3bc33128ed535e2d487d6a9ab04ac8ac5471866251c2a69c2770cf553462c694cf8be2187aa66c3310ded532e21f92dea9930bcc1af54c784fe19caa3cc73d0d9a51e2a00c5472801413613f904ca98b09fc91254c38e721d4a0e6c1cd0365530602680aaa97f17b43bd54bd8b421f529fac5ed27e952ee1ee8b2aa94b09fca5254b98b161882a5bd451161952d62f6861ea96717ec2f68cf2a6bb17849ae4eeb8e223baaa58c725076552961ae94a50ce552be09581c8a95b19641468678a9574bc43aa54a98cb20a4433c54a7811e3feaa52c43f025615caa51c59f0add528695390e50256162c2b7549f8ba61534a4ec05700a615ca897c191225d4f669ec8ccea937151c6625499a5ae2f72a4bc545292b150c67551418bc645028e4d1c906b1524e10e863ea92317ec676548f84fe4382a46c33b0765522e29692e0a91311142b354878b262fd2a42c58b0929520e38a87170d4151962ed9464a9031c8439286a0a8ff160c760547d888a4de2a3dc5a90fa951e62f88776a8ef101417d81c306bd4f5e9eb8ccea8eb1e1c73d54738b222d8aa38c229080951be3a083dd239951b613b8678a8d717143945449878606a4a2450518e6a41445ba546984fe4e32a33c19107a60eeaa32c5310c79518e29686fca8c3163c5b9545f8a621bf2a2ec27f06b1516e3a291c69ccb09fc7325459809e02caa2bc33d196951562868700a4970cf492554538d964f42a28c27f21d94d962eb83c326c94a5e21c9296a867450c1af835b0cda50caa27c7690df951363bf86fca89714dc37e54498b921c643b954478a0a03a2a22c27f2887023c17c5441811e131aa1fc04f015950f62c88a78a8770cf4a165439845223d2a1bd43306b91cde39b8754a86b04dc9bc54338e22159aa18c301060a1c1414b8103015950be2f8913ea85b09dc1ac542b89f2141438154298aaa06bc2e4542784ee19d2a12c08506114de69bc8566a847150c2b35421888a15a29ead3d51a29507e09b90c4a83b16349d8541b8a864a0aa0cc29906014e2e216938aa82f0f745e9541587ba1deaa09c5ed07ba44faa08c5450a863392a07c58f151150361d982110365502e0538304a8133b6477187751dbd501e03b807520ad472e3c191caa80b1e1c8e554038106438c2b6856f085a))) (q (ReplayFast.packedGroup 6 0x4a662d295c4a2ab03fc2739154a47f015cafd51db899a476a8c1c61f0dd61dda881c30f26914286103807f020a460a0efc207036107760ef81dca08b03fc91f503f81fe0cdc28c880f100d409e01d810d037a03d40cd96292471403e101857b2bf1401621986c30cb649c27fcc081064203a27cac4eb084a11d273fc4bf1cfd3d8e30c81f925fd3a662669343140302b402793228f8300ec3e0440f83f6059a204c40f08121dca4fcc6550d85272e28a8622938b174c99b49afa7662602420c0f5108200ec9a3492f8cb6412a487c92f20c2243c4d789de921f24bc07080dd0c2223444fc89cb214a24940c0858b138a473c5008379121d272e49788d10b52272a4fcc92f11a227e42d489cb072659544c04a018a861cfc2c349f9925e162c4688063030a08744d789cb0c4127162cf89be935f16a4497c063125e062c4fc90f313f22344497806700c626bc8d489c5030e087494c862293f323444978063262217c40c3821d25b2188a4b4c727076924be07080dd0c222344032806312d224bc2f88e99214a57fc81f8f95214205f480280f503ea45948e7492f92d22344095892f134227e49509541139527e646890a5270a43144ef496981c20374308806512d2271485289f913be240c89f8f631402409a7b1c393262527e64b489c51ec642947fc88d092d323444b490a513f23d8c7fcd3b311d93d8e46893b3214a04ac7fc49f9a14a277c2a688c70ba652f24b4c8d1025617c4463835b11a217c419e8902925f1c7c7b189f927e63d8c85289c50e3e41144fc85d70b92064488e88d112d2403c8e1892e93f327e48818f63201e162c031839703193d8e4fc9651220623448078f630b22162c03188c7030e594e09592a7120559468078f630e3e162c82e89ae9ec7403c4fc871f11a23d8cb2892ea9ec727e4807965322063d8a7fcd2a712493d8e4ef88d101c203740338063139618447b1857d1ff1594e807871f2ca3277c2c5905d2bfd403eb2990a5201e27e4b289655a5ae2492b29c9f9201e594446880df01ba019c032965313be1d241fb896913a60f742d490ab205a1a2485b56538be22342b28c8d1130242942f8895eac9f09dc1625313a626257aa51c1a907860ed24fcc9f9294544f624c86c093f344f44fc88d10b22162c481833d253a018c1c9818aa0bb178482e54bda942240aa51d0f313f1478e0c991e2a38f17840a894a2a27b1ccc4fc88d1227a231a506c6cb25cd280603183791eed27e646889f911da231c2f890a493f327e4a3d89df137e23441c98a1d00c604ac09b8185048221fa4e2c8d10be217b44e249f9a97a0e4c4ef88d101c2037403380630c22272c84b8f770afa167c85049cb8be2277a4b4c5f11205234646889ca921f019c03290230b06409a468c8d10b16593a468c969141a1ce484a8393071a243c468833d2c9e26bc94e8969141a0374067806700ca018c0c382510bc215bc8c5871f0e4627e48e386a71401593e4b4906f1419425603282c692d325a485280671396160c2bd83970b5242524b4d0a501be0374031890f2c9e16a4a3d89cb12d20fdc2bc83dd1ef9593e1cb806700c63dc2b26c34507aa0e0a815c3c120554d36170934cac97412c17094b0ac93117c78555ff935e26fc2c68a0ca3b30c4c8ec55b9815256e2ae3c3cd2b8d56a62eb95a8a7e717849f9525d8bbe4972991c3c12645010e078804293ab1e044ea538b8bae4e2a96dc3bf2bfd46de2e991b6a433017c96d449d80f612728bec05d22f928863c48a2080d707d4afc400380d6445441f80110006486292bc07724ad5326a648404ac8f0a6497649978796265ab22c2bb0d45590e33b94ad133d59061e58772ac7f05bc1a6836ca37f04148df563d8b364cf29acc59b26b158ee2f69130ac7301f404184dcac6f01fc04185ccac6b1dac3825633a142160c84a56318ad22312b17c6e10e0158b638f87210251195e36f870080430f0c06b80d907ee008222bc65708ae19dab15d27d031958a68b587a2ac4f07948968184ac4b1cd4ad356238d361ca2b10c181058d587e10c83f4a18f0f2486355bfa9d256fab0ec54d0aa2451ab0dd0c9041608440f556198bc20544a7355bf8bc2438cadf8034ac2f00d40d294ecac2b0544121859b0c8207942e0856eac27082c8ee56118786573ab07c1511175583616581910749582e17683fea7cf1b6c361504780fe02041dc500d8ed607ba77ed3e705d13bb677690471dfa0bcc80655fb810657eab04c2190769581e3b586fe957f0f741eb8abe87470f5c1d156059e8a172a9c5c1a72715580e30885caac03015c33b55ff86920db2afec211228d57ee2168034a85710b4a1584b6abf3042c0b355f78caa1b0c36386dd087612daafac439096d57cea598ceb0be23412af8d1bb1875570e3bd91312b855636068958cab4f1cfcad355ef829e062aaf6c74122cd57ae2c19256abd319548ab86c704ca575aaf3c4ab09ad579625a9156a0ff401485a83fd20fd5256a4d94951999578e0d185c8ab7f57440a483c3034a04a40bc81e8997756fc65d55e1988617c461955df807648e2aeec42b2ba9576eaeb9156abb3318c1eb8c2aabaf1b1c36f82e8828f051c01a55d586960d3401a511380a2444a663c217031932ee60c83e3177d24fe65d8cc6926b0f5c3bd492f925e24fc2c68934aba7067c0a0823503c9) (q (ReplayFast.packedGroup 6 0x8fc6e28a79037a44b46d55167899e11a27f1c493092a5aac7eac4d31fa929e611f8d45007601bc3d387df047e37146a2812b0b16061c3979167225a3f8c53c8dab0b2607cc97f56a1890a38d2b40c13716c1556e396872b0e622e4c09b8aa88dc30af4160464d8eda1cb43b7872f085a4ad423485c32a3d16563958595047e1cb439886e12ab615842c9931f13ba278467c8131027219d4337827b0c9a1e443d1806f1a89556e11f872b0e5e521666292ad17a11b8611f872b228633ca2cac58b0b2a18c424b86e1290a039c38b87150f4a0aec37286a2a90b165431894849fc71cac398955a8b2b1b8418582430b165aa411f876d0ece18f42958595090a3f546a28e411ac2396427880ed102a07fc1018dab225a365a2cac23f0b2a158471a45958c2a08fc2ca87f10f4e38d46a2804900dd1b862c58243047a1b847f196458c62125a370c58b048608f43708fe3ad421db43b3872f0e6218f429288cb10d604dc4d246e1ad5208f4370863109291b863b6876700ce1214215863d0a0e3f8c37080e8ab4f140c28586c0aab72dec395872f198a04dc5485551954604dc66a54f98e5a1cac39794c599b633843558cdea84b0cf43a083dd21da09dcaad4f698482542a66ec2772375323e396872f191e335e35786b119ad323e396872f100733643568cdc8dc31db4396872f0032020c26d8468847f162c095872d0e2e1c54395872f0e6208fc5bd8cc513c633e44ef81370ac215745489167046a1b8467e86ab19f6200c9e78481092a46fc35048038e561cc45bd82bb058a50ec5f446e18e561cb467c873116f61d9c38294f919f6192cad3931b17d108fe0958c8f0b2615842c5876d0e5a1dbc3b3872f047e1b840c3912d03d25a8c32096a92b12085c0b7801b123e02b469c8db91b46200c6ab8843108a2a3ca628a8a8dc31cb40958c8f0b261cc437086b127ca2dd4121813715151b866788b79048604dc547423f8256323c2c994250ece3da439687170e2a33b44e788d12d461ab411a823f19de5ab429386e12c8a03a2a12c5930b1604ac3b691872d46459eb40912d030d323e3a7858b0e5a1d9c3978cbf0d621ab46618cc12aa2323c36d86fc991f1cbc4d289a10e622d8c3968cbf0ede14342968c8f22ce5ac461091bb04ee09fc264942515e1459e397873116c61dbc86d818718ae058c8b38bd0aaa31cbc3988b630e5a32fc3369550ad631c6c3b787670dfe1b841058207076953e639589df13c61d9c286852d194253e411a86e10dfd53e63b6876f29f15abe29d87048dc31b848df56ad8ece1c12b55c10309295aa63b687672d4f14e41268646ad4b1db438c80db2c6e182ab51c72f0e622a245b9813719795a8639787311342219c09b88c6ad3f15f42bd8e3ea2a303fc8a852b98e824ae2b4ec65b0d855a6e86e82cb06015a6639783cf1e855a5e7eb93350b8d5a5613f9012ad27177c232856ca62f12bc98b56918a16140c7c8560984265822b47c5d50b8d39ae02d805d00c239aa7f9c3fd06223fcab37d66f23fd2a963588aa4ad1b1cbc2e98772a5cf17b4973515f821607d48af4a9d8bc22a72b45c04f23655a2602a856c87430f8c1a283a0a8d751ac1dc53e78cb64f9ab43c5e10ae55a1636d8f90ad07020419291bead031dbc3b681e8acff0c6c159567d895610f27dcc07900ee3ee29b5cc1507c62eea96ec4f326d53e7e01f8423097e4b74773c0ed24713b6e2f695450eed36662ef85749a9b35346cc81c31a9535360e081bd1a99200e40181c1037a3b9a401cedb03863e7a117c22f0fbe200ab3dc039012159e6089816684e309c4174567784220ebc0da56758a064ad2b39c1f500d159c62d581b2acdf481c19a566d8d121e3ab35c31b105959a621284eb08ed598e2ec9662accf084c0d85665900a3d22b31c59b0c8d598603c80771da545461899150acbf3ad47528ea71d5a0ac4757565da0460de4843565b8a0210cc93852c98d0e4b243f788290d65460e7f3847715db0034575c0131f252ba62578fd695cf055c1b94ae581ee3a8c91c4891a3062bbc44890f295c7015c92682a8912b09041e490da91232b948c18aef0b1e2b8c2c88ae70bb2162c44888952cb62bb435886af15d25924575565b8f0a58be29b91872c5218f424a823d049a141c074962f0f4959662718518acaf015c1545183872e460c2d49100a3071e04573877f15da1da4572918315c616743eb876315d61c7c355856d08be2ba28c1c5f10e7e2bb42c69182acab575401a814306d90dc61df8370aca3176429b878520c958a629b9592a97b175c8c853498a0612da80acc3d07c62fd2657c65b0d452a76871856c94db0b2c3f64849909229b2531c4b50b8d28b619183f8909352f45168a6326922a844248aa322864f2c3588a9f25da2a72424c8fb072a212454f87210e3a32bc33c8a3f153a09fc3559014a693298c81e8a9d0f0e1bfcb14934915461ab436d8a9eac53450c5519349872a0b22531c2772c522a7c5318aa31e76594454e4a6384ee298c9a45651853a28fc8768a52ac5323ec551914321e64e1455086b1153a3c2c22f940fa81e29f2531c3bd078a298c8dd8a3ea97b0f1cadb8a9d26922a8c8a18f3b0d622a7c55093858f0e4aca9a4c87311a223ec1ca8783153e105420e83d304164e5455087050dfe0cac8df53378d3a124a96cc37b0585) (ReplayFast.packedGroup 6 0x1c3c339843f2c52259a0edc873025e284c43586ad0102076c9f388a883b7284c43581d91132035c066802911c2167c1fd827f06b20d7c387812b0ce610fcb1481da9133284c041925d025e21ac439807d003201fc2f081512a0e07941e18243113a226446093b3127122669d988989183284c435901111c1227646a88a1202225020ecd1a507f60764509487390e601f4040830514260f2c4704873825e284c023807d01024aa418193770ed60f0413b86ff0d9646ec973894090d721ac46d887312e6509448d487390d6006401592ab10df0e4c15482c890d71d8402391a512e625141eb93ff13a12196097813728651cde19f91bb0ca719a438941db84a204ce0b78186808f284c0998047234a076696289488267011c509812f07160f143c3841507a61cd43bc86cb0dfd011e041807d0052006403f8047025604cc0ec816103b6175c0f585cd07861c8c329812f0e6e21948ea89330b1e24e2432c86511891cde09794ab11d258c4358843f0cee236a329c019005205842eb8f3701b6035cacc861083b7011c09588cd27222334023812b06be076446680190052011c0b086cf113a09fc96289ea83b3011c095929b0e6e2332099c047025e00a400c813303b2058494d91e913e61abcb2489ee83b304cc023821d025604bc041808100fe090c0ed815103b2194c2e685410e4e0ee443588732dae21ba439d1d5129d21be0978967043a26dc4c593b322b226ca435c12f12ce23a496188c111aa14544de4133808e04ac09781330486076c0a890470ca74a1c86289aa8267011c09580d7019a00a400c8161251a4a6c32988cd02664aac12887850bb241cc8ea893c826721bc4c7821d24a62272023c047026604bc10e929b121a256c4cd89c912ce21cc43593b1119521ae94d886b283e4ec44d2486ba76221aa439c8d51366264c4398901114127264ad929b043a04bc79b85e712ce188483789ce937b189446a499b81ae03349558251079e266a4adc95b025e020c03f85d10b9618c403f80830b96179c5068700936f28249d989da933701f403f920c9317273caa1898a92cf259c2c78593139d259e4d285911365256e48692c52536020c016801900fe11a44ad85d10b4a59142e5495b93364a6c4de821d025e020c03f895b0b9e179c4b386b12a2e28224b3ca1513fa14542c9862492b74a6c4de812f12b608744b38a152a8627f24b3c5412505243694d812f010601f403f8fd70baa150448693052c7214ac22d89bd1dda256e87386b127c924362ea8855208d194e041925c8267194c023821d0266279c48689e70c423a544e4490da57e04ba099c047119a04cc06d80d70f0a166c2ec85370c2618f2329c8cd1356194c43781370e6f4a9c4864653808e23340978243250e194c367827721c1194e0979287113a523c87089eb04ee4bb439b89ee8267087409780db019a47a44f986af13de4f24329898f2706227409989ab120221bc12189e7250e550a480c08f276d04ce2cf845f231614fc24b40478266011c96291e8808f04cc466804712ce50944864133a58a04ca432c58f119504ce03e807f03ca4a6c097886500fa01fc94d8a13025e3b9450f88e1026e04cc4db86ad008e397c4ad806f0f4246d48b6879f12021cec87694512a020f64b26827b05a1011e02390da943f04bc50f929b118a4ed44654a1fa53604bc50f92a71201287e9da943313a1284e9628a128777020c040807f076e0eec3b887270b992196ade8864937b04bc4de86b1136d284e239812f143e28543578a12943f287c0974949825e020c04093e70d8a1b2c39a894892f302049f3897891c304bc04092c527ce236c35688e0ab7b4e8c4354979825e25cc356897892931de409789490d5a25141eb8972929325241eb8978a30f16648c354aba95604ba961c12f11d21ac435788db279223828f4c12f13e61ac44f5499b825e266c3588994a31717642cc918a930b261439296cc8d9f01f404086ce929f04bc4a286b1129d287e35686b1143d411e06d80d7010601fcb014eeda3d258e2730c7490b5255024c2c3bd208d1d868d28760825f04bc1c680d908e600ac15e82c68ebf020c04092c2825f04bc3af898512520f740978e610ebe56f41e0892901b2035c1fb8eecab7b23c4494898501b2035c03e808112a60fbcade8cdd060556f61ea8eed91e23bb44594e61825e1d7c4c2892911e2036406b92a9116639844a983ef07aa3bb6a1d8eec9cc302043af80d901ae01fc1fb83b68ebf0e4c164802b008e006495492c50551011e1e383bd008d04be097839724fa04d406b80cd00fa00a400c807f0ec61d7c2d385a10ed21dacade82511cc126262758988adaf116cb1c56d5a2e20672776c07d01023bb29a5c72126955b4e755866d1d6d5b4630885d10b995b3e04180810d895b3604180810d8d5b2e040807f07820edab64c3bd076d4696040807f077e4692b63c5410e1a54fcb4355c7852a571ab33c0310aa63f5cb3385c6ad8b0f04b6182dd29f95b0e01a81af29d95b0632a803105c20d448258199223614140d784b6825b0d0c096835aad7f1bc46e256bd86561b0ab5cd6b916dd5aee5ca8b8f0d5e2e42b5cc44516c15ade2e1910aad6b03e407b8e08ad671c3c1ac4233a47246bc11956b184921902b51c2550b2b0c3c923423f8b2a08fa53cd23b00dd08fe095858b030e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9c107821123e90c7618e88a8a0df196c35e86a28193032476280bb24523b042788eb920de48da914c0251d5a07c410b82191d4a459475a40c9817603240128ead03e213d47608217043247d640c8eb4a0df45b48bb80c9004a3ab4837867f0f3e491c1598eaf001e47d475283791d6a082c10c8ea91d8220fc2bd84891d7d47d610b8ec109da1af475d506f8176009475681f123ea3ad48378ec1042e459475251f584323b04837c4ed1cef596c75d40259d6200942fcc0f71cb9009692681f11d660afc72e8ec31d56016c914906f0f523b0440280251d6a0c4492a8ebb0bf23a941048ea907fa4d0486d8eaf0d7a3b122fcceb3004a3ad41888e5d24521ea44028ec320de3b048d6805b057e3aac926925b22ee39dc8fa8ec51d52081c2fc9209066a4c341768eb90fa23aba012d24d22ee07c410a821124a63a949048eb91cee059c7628025242517e60f88209040e082c3f48ea51d4e482475a83d907aa059c03b819d0bf2465a929c1f1042a084410c8ea524124c2c760524d8f4248be9148e5ca1b70c4c86d52299eca3ac23f4c209040e1fa2906c21504221fa63f48ea4a0df086410691f51d5111e62c184789cef41bc1058e771d5141be72e8eb5063e48347548207041a3a9c76084f520de03dc758520da3ea3b0a73bc2191d8213d41088ea700ee07c472e80f51e9a39da3f4c7e91d4d47d68fa8ec523fb3ac472e8eb507fa0c4407a89c91d5600f4b3782ed1d5e1f441bd8eb90cfe1af47e78ebaa3eb397407a8eb51d621bb47a48801139246b48f4d1ff1d55436e3768338a0df01dc0f890db23f539deaf58e771d713d361898eb09cef01dc92b91fb0af600fc75f84871d6d284e41680051e992036033804701d2483c18583271d5e3ab475882591cee491c3f7880d05a900961358eaf04c63aac015802523d21a748378a131d7147a6019802b004a459c75c85830afa3b0475f850b03c608649328ad1020d462e34e91678a1249c28acd1590cfe0dec757830d1d61458610a816ea2b302e47e790db807a3a52859ceab2da64b2273bc0470d121a1c75c8e771d89110e3778442a0df3974075803d24721e848da91f51d613e4e30a82309ec348bc3084de79d76596c75c42d1861a0bb4b378de705a118ee273863a904f149441384e91d79209e18986150a4a3af4377851b104e1b62776c2191dcb1af474dd6d10c253a5675982bf1d55397e0fb83111059360603c8317232d32be0bb8eb2982345841594ba9861e3ac2568c4ff25dd2b0690b882b89ca138c27384e91d723aec7608ec51056596a55fc43123f9287e3448ec2941300f45044a1383c651fa506c00f055d282607c92388ff70bb419b431986320b4c3fd86d893e7017c3df8f931042004c25249ef81fe27ae18e92dc93cf078c4edc0471d8527463768687061e273c00589db248d273e187805f24f122a63438197115117de3768687018e07c41878ebd04463ae40338501139e274475a85f7241e3abc3cf89dba4f61fba4e8c20503fa3b042e18ea6939f1bb431a84b90a320b54413c7f9104d17de75e82231d72140403386ed055617dc75381f303f63aa47528177058d17de34380c70b863b0410181f91d4a3aa408f89cf24823abc3cf87ef101e17dc28d49cf81a6011c9e741978002002c0cb482b841a141c0338ec3008e1b94074820d0a0e09343084825a406397240cd2291d4911be23792468447273c8ec868506261394111847710321fe47b042238dde0c4c07f868509ca0184006822308f220648c987f3104a465c35b851b07c217dc89f4223801a1bbc18980ff09ca01841118825232e146c2f9873f07c21dea111c00d0dde0c4c07f868509ca018441786b71ec2203441587bf1046146c11185f30b2218824e7c3130ffa20ac7b043879d620c4c07f92dd1d5a0e1c4e4c2bf1d650e1e7588ec30d0a1bbc27280ff1d5600f491c83870f521eac3f9880f0d6e4ecc28d49bd89e61ae476249b7936e05dc75449b783e644b475349b38dda3ac2117c5ad07fa07dc11743a987520f3c3ee49ab879e02740f749a58ade417443c499b98f6164c62e493d8d3a596c49e499393262ee41f18c1293270f741eb8ba6931f4dac1ee83d71751262e55f8ac107c62b424bcd3250591256e5db83e3182108ae07a822a90e70f04439494f9a660ff469b494998c629c409b8b50928b175caf1493d8d3a142493884370d8d24ce2f184d6918303e485988c091f337546c08dcf11f23592486c42123d92406085917c919b075c46648f98afa08fa470c05708d1236e0769288919b01340b048c580a21cb439788c4919701540b048c5885a459a460c4bb2cb122fe396872f003a4932454c31d2465066e0fd911522e21f7c0b38e9b033522666c78e3d1ae65a7c11f4897830234d2447c6db195d221e008847490e7446c10883b290df08f4320486b96522b2413f8bf490cb09dc991485187ae0f745d2460f8c1e411c07441db8efe4d42097c6df0dfd011e9628019005621cc023812f111e0e4c1648761055104be097886b04fe011c0ed90ed11f1076e00c802b10e604bc1aa886e825f011c4398019005604bc15488bf03b30e4c164412f808e284c3b08978808f04bc509886b10e6011c0ec81db1132225c44388652ab22144450889d8bba090cacc489983b607640978a1310d62384a47827f06b2) (ReplayFast.packedGroup 6 0x42cc3d488050fe60cdc35982eb0cca3acc1c682a8862b07fc2fc89d11d8507fe00380e701a6047c75380b9004600a405b80c703fe07f47608eb503c60c9c7628e5d1d5a0c5496e8eb8862b000c185c80d1d85001e011802900060c2c756831501d203ac6578ec5000e3aec4138ea9020a3ac44e785f71d85273e014802300060c5407488271d52485c6578ec51d621bbc27480eb06163ab408f8ea700ee3a3c4e74827995e3b14014802300060c5407480eb1d1e3a6c27a84e91d823af4758882727be14ec92f4e8f9d1e3ae40038ee51d753a6e08f8ea703e63a3c75c80071d763a6c772c67f2cb53a6e1858ead00be047c7538077017200a40118003062a03a407587bd0ff232bc76286d913663b0a747ccaf1d8a00a40118003062a03a41858ead017203ac96e8e5c800f32bc76284ef093200a40118003062a03a407580071d6a0c2c756811f1d4e048c05c81091d1e3a6c7604caf862a3b9437386e90006047c09080071d6a3d3475d8029004603a40758ea70172042499683f907ee0e641fd8eb106721ffc8b592a3195d3b966a48003023e048409180071d6a3d3475d867f0d263b9475c4f4d8d7a4cb2772c0290046000c18a80e901d60c2c75680b909d61e3c72e4e8f80be01dc0ff87bb22e20fe41cc92a2862b3a3c1858ead023e3a9c0918261108e3af476284fb09fa13e475c8ec10b9e3aec34685af1cba03d475481791d7e15e418a8ce69d1f3a3c4db8eb29d1f047c753830b1d5a138403b80b900be27ce8cb91ad1049001e1858ead00be047c7538077017207f4003884713e61384284850b0a0a1efc75c8ec11d7620842d78e8e93e7001c423811f1d4e07f41858ead00ee048c09080b9000635247a6867f0d263ae491b8eaf1dca1af47608ebb09e216bc4f95237817209641ce879f0fcf1f9c8cc82d69e9b00a4011800301d2001c423811f1d4e0c2c75680311e9a493491b8ebaa49b00c4003924d22ce3ae4423811f1d4e01dc05c81fd06163ab402f80290046000c0748f4d0f7e20842128003094a16ac309524d800e211c08f8ea700ee02e40fe830b1d5a017c01880290046000c0748f4d0f7e2084760924d1d7616bc252842524114936753923780be1af4ada8eae9e9b3d3476084f12413459c75c4f4d8006459c75c84e51d7a1b9c29e8610908f008c014800301d6098407484ff1d79001e011802900063b1400380eb04c203a475e84fd1e99001e7628847000d2bae575847a800f001c7a6c7751d810dd63438ec2800f379c01883751d720c2c756868d00be047c7538077017207f48cb91ad2326001a6f3c4f309de379a423cec506163ab402f811f004600a4001884709c213d42748ec11d7a149430848479d8a3a9c0fe807701721eec8b887df0eea3b04b4881fd0212008c014800301d2184c30885ab0c2a09340ce8ea907ae08c2409c4f30d2f39743ca86851d850c2e0918121005e352415e830b1d720e1e34b869f0e510c2e6a48123024200bc15e86951d8a19fc08f8ea701720c2c72e8813108e07fc76084fd070e3af2409c4f304c23af427c84fd1d763b0421285af102611da423cd490d2a397476284f30cfe01dc3ca430b9cba00a4011800301d203ac6a48123024200bc15e86951d8a13cc33f811f1d4e01dc05c87950052008c00180e903e63aa41c39216817300bc6a4830b108e3d3476282bd01723a9409081230d2902e6014830b0046000c7a68ec5005e211c15e86e301d2482475c80c5021202e4914c003261a059c760857d0c223afc3168629020d02e605c91150f4e2092003c477000e483691c8e5ca413211c8c18f4d1d89460e018918a9ddb4a8c75d46958d2a588a73bc6131d8132be76088a99dda1554309484797523ab23f4c20303f23a943e4ccaf1d5118ee0fc863a881f19fc34e88391d710c56365846b0d4903263f7916d10361e8423b800700dd00961bc87c92cfd000e0648ebd04c2000c2738ec124523972001ce5d01923af413080251d5a000c03b800100123a9c10782111d4a3ad49a38f4e80070c5475480c91d7a098400180251d5a07c491492331d820c6c187861b24061e9c3ef83ff04610c560648ebd04c2000c0128ead03e2081c1058e5d1d4e3ad403b831b2465098607c8e5c8007397400180251d5a0c6c1568eb523ea4832001c67f00063afc20780011151000e0018eb903e2121c75b803f23f601ec73b4003804a3ab40018ea5042a3ad418d80c91d7a082475480fd1cba13943c7868d1d8a032475e80031d4a082475480fd041e3a9c03b81f1004a3ab402f82151d6a0c6c10b8ec10c761ba407280e304c1000e0648ebd09ca009475681f1062a3aa407e80030b063b0410c82131d6a3a9c904831b06f201dc8be400381923af418a8ea909ca03f40018e5c862b032475e84e5004a3ab4103820d041639747538ec11d6a03e42c188468193032472e42618cfe1b9a064cec3004a3ab406480f51d520824103820b1d4a3a9c75a83790fd2098488a80050f4e01ba064c0c9004a3ab40f883151d721a248c1831b1d6a494c8fad1632405103e0128ead2452103c7604315862a3aec03d80251d5a48a476080c909123afc207d2030f4246b48bb924f1d6a08541088ea51d4e15ec904840e862b009475680c903e2121475b803f063a3b1445483150d7a3aba454c0251d5a017c0f8917300ee)) (q (ReplayFast.packedGroup 6 0x7d472e83150afa3afc314860b0b863aec03d89f2862b02ec75c80b9102909860118029000603ac13080e909fa3af2159c0b9021245fa12cc67f057906760ce8ead000e3a9410180bb1d72160c05c8eb11d6617e415f8e5d1d5600f491c87ab0f9247ec40d867f25d1067675885f9000e3a9410180bb1d72160c05c8a1f1fce2bb423d416b81763ae40038ea500ba02e403b81fb04b23ab4758816b0bf219fc0ce8ec10b0613c43df881b15d506760b58259000e0644b1680bb1d7206742758ebb137a1a9a0cec39d1d6a00a475883150046000c2fc82b301d2001c75281fb00ee017405c810923de45ac1fc8399033a16acac6439d9d62096475680071d4a0de41ce42b385663b140038ea503f601dc05d8eb900ba02e427085050a161efc75d8ec1103611e20b5c2b31d8a001c75281fb00ee02ec75c805d01723ac42fc85f70f7e206c0b585050a163aec7608479884a160c23a416b9d62001c75282591d5a05ac1bc8eb5062a0644018801b004600a40018479000e3a94001819105663b14758831502d6096475683791d6a3acc34b8ec10bf207ec05c807700ba17dc8f7916b0212000c1fc86bd07323bb234bc029004600c400d936f07f2101ca7488a9077117de0038ea504b23ab40b583791d6a3ac418a82b31d8a064405d8eb90062006c0118029000613ac75d86bd08f30fe4a74932c82d73ac418a82591d5a02ec75c80071d4a008c014800302d6138427280e9242e397441e8ea882d73ac41ce8eb50bf20acc76280071d4a07ec03b80bb1d7202e4084800302d6160c2be8ec11d7e142c1bb8ad10c2218ac382439d862a17e412c8ead0bee02ec75c80071d4a008c014800309c2139407492171cba4c0475443158bf20acc76282591d5a001c75281fb01763ae405c81090006039c19583251d6a3abc1bc839d062a17dc0ce84f10b5639da159c2b301763ae427982591d5a001c75281fb00ee017405c87bd22b64b1c5098e5c84b30964159c5f91d61096612c8479000e3a940fd807701763ae405c82b30d2e3b12159c259005e0aca23cc0bb1d7200bc2798ec505670ca415e42598322001c05d825908f23af40c882b3064e1e540038ea503f602ec75c8109004600a400184ff01d220943d09177245111e6758819105660c9c3ca867f000e3a940fd807701763ae402e80b909ca204c3de87bf1d8a201440d8ec30de211e419c8ec107f64dba3cac0bb000e211c12c45f7800e3a9403b81fb021202e48be42b3832202ec75c8007004600a4001825906520acc27084e501d2485c8fe8ea88567001c05d819104b20ca4423867f000e3a940fd807701763ae405c87951cb90966b1694810d421c8c09440bb800e3a9402e80bb1a9217dc12c8ead05663a9c0fd80b900ee1f9c3de87f91d861a74762867f13661b623f3c5f704b23ab415d80230052000c075826101d213ec75e42b3824a049c1c342599cba17dc33f82b3000e3a941bc82591d6a3acc05b81f503f63aa4753840b20e20ad67578f510f3d09667588e5d017617dc33f80b90bf2065c91940bb9cba096405d920284b313843d0916d04b23af441582b51d5a041c3f34259800e12247618eb104b22b040c342598f5220143d0916d017613842fb82b3004600a400180e90fce3ab434e83271ff23b1475a8eaf21b60f5412c47e78bee19fc15980071d4a008c00183790f3e3ad49078eae8bef00c42fb92708a3300fc13088c10a323aec25c92928fa747d40b347c981720dec757807923f517de0038ea50172042427085070a0213ec7608ebb1d7a080c03d826122fe13ec75e8261000e3a9402e84e10a0e3b0410180b90a023aec03d882d0f4215ec75f84871d6e47e472e42b38566141c76080071d4a138410184fb1d7a098408480b90a023aec03d917c85670acc88a87a7245d0ad627482b48567001c7528031000635243e48eb50fa602dc063820303ea07ec7608ea91d4e049409385f71d5a49c41598693242e0c2e1858ec485673ac405c803100063524938867f0d260acc76287ef0dde203c7b045f7864e17da3e9c0071d4a04240b247c9800e3a94084820102c917de0148023000603a40038ea50062352410181f503f63b047548ea71f8a04943e9425984b23ac215ad1831d8909660038ea5040201e402e80b900621f2475382591d7617dc75683790fce0ad4404919707d23e9c27184ed07f63aa475e8ec10fb6069c87e47e78a0e142476087751d8909663e48ea7024e04940188d490a02096475687d3870e49c212cc501000e3a9405c803104b20de415a87f505ad0ad68d8912305691f2600383d305960644b2f85f780f20b2c2fb80071d4a080402e80b9232e46b475982bf23d239722fbc03109c217dc34e92708bef138476284ef200a3aea18ac7d3236209640ffc379055d001e01881ff1d8a0c54904800703fe3b141948ead064a3abc12c80b90bee287c92345f7800e07fc76283291d5a047c753832b1d6a0c94757839d04b202e43f34315800e07fc76283291d5a0c94757832b1d6a047c753867f246d07fe75881ff1d720c54756800701ce00c415d927083ff0c547568e5d00b6047c7538007064e3ad42fc81ff00ee02e427987bd100a17dc1fe87c88bef17e486d8ec2863b0c7476143158bf202e400d802f062a13a42798de71d7a3ae433f84851d6e397476186ed1f4a) (q (ReplayFast.packedGroup 6 0x3ac0698e5d000e000c0ce8eaf032e3a520ced241048a41c20cbc25705a1058e00680bb1d5a058c758806d01d6397402d9173006e00fc01e82231d6d058e03680d3000e000c6a4807900f601dc7578ebb1d4e09ac1d7924120be451c2de89ab08120fba05dc00d018e3a9403680eb01a63974003800301763aac12a922f0f421e9c8da87df1d663ac41688eaf032e0fec2058ea903ea08ac7bd81bb00ee058a0cbce5d000602ec755825500da03ac069800d245e1e848b682af236a3ac41688eaf248e031c752819720e248640fd8ea6817700340638ea500da03ac72e805b01760fec91787a10f4e06743ef8ea903ea08ac4168077039106762058eb281773ac400680c71d4a01b472e81970176080c0fa8ec11d52485c91787a10f5645b4407819d1d7227bc9b78ec4833b01b40638ea503ea3aa490b82031d8207ec75380d5019e033472e8007033a3adc1308518833b015c215803504a6491c33f87a4817702ec036419780f201dc75790711d4d02ee0758e5d00b61f1a006ceb100da03ac72e80c71d4a3ad410080bb018e3a9475a82011cba016c03680eb001a20b43d081971d6e067401b803d04473aac131806d01a6033c0668e5d000e0af433f80352bf610ac75d8f8f1d7106760638ea51d6a080472e805b00da03ac0069172832f397401f8196801b3ad40638ea50002002c0068eab032e1e848b681ff13923ab20cbc06d01d64832006c277058a01b475a819d1d52485c03c8eaf06f639740068009018e3a94100806d01d647fc0cb87a10f522044402840f1d8a0f748ec419d9cba01dc753807b1d76002400080c71d4a080403680eb000e0ff47aa91ff03761e843d389b922ee1f7c760883f0be208c20cbc16522c647fa0b5c5910b26315a036c06d1d72065c0b585070fd23b020b5c06d1d72065c0638ea504023ad40b5800303f63a9c03f806704063b040f1830a832f0ad4757808102d601b475c80671d62088c756830f1cba17e402d8003033a465c03d8ebb0a0203a41928ec5062a19fc0cb431584463ab41ba81e0856b05ac75882231d5a0c3c72e85f900b601e44f9419d9cba067475842b383ea3aa20b5c06d1d72019c75882231d5a0c3c72e85f900061384063816b1d6a483c75782b31d7a0ad476284851d6e00fc91c87a11d8645b4343879e85670acc7608eb104463ab418785f91cba031c0b58eb500da3ae403384e909c63b1475d808303c50ad61598ec11d62088c756830f0bf23974063816b1d6a01b475c806713cd0ace75882231d5a0c3c2fc8e5d018e05ac75a806d1d72019c00184e709ea13b475e8ec51d760cac8c240c7800e000c0b7406d800e000c15980c702de01b2159ce5d1d6217e41118ead061e0aca036c3151d7a3ac41118ead061e39742fc80031d4a01b433f82b51d8a13fc3c784f11d8202e43188610856b397475882231d5a0c3c2fc92dc80db3ac41118ead061e39742fc805b056a3b1434684f303c201b215aceb104463ab41878e5d0bf23b0c3448f8f1d761af415a43159d62088c756830f1cba17e427282b3943e1e3a111c22306423abc1948ec51d6217e476186ed13921f8c755422380ca000c1118ebd230a3aec18a82b31d710c561118ebd00ca000c27d83148567088c75e806500060acc76084fd062b276c07442b384463af40328ec31d623974001804701d213fc762868506261fa47c7422380ca000c761804701d20c5472e8ec31d6217e4003800304463ae434e85070a023b147608ebb057205bc1ce82b2844719fc72e8eb10bf2088c7628505063911e618687fa873b080c752431d9d76486c40d87ab10490c5675886f10bf20af4131826b1d561f8c75742b380b601ec18984e1088647ec90f803708564442130c6f11d8506762fc8f4082d73a94100881882c749047534127890a3adc72e805b00ce000c7568ba9024e3aec0b18ec51d620b1c7d287a122da05ac75a819d1d525a0c75787eb06f205dc752419d8bf2001c00181f702de20620b5c0031d86011c0338eb10bf213ec19591bf01d24f7c2928ea90a7605ac92f8ec082d707e492a4163824e3aec0338ead1cba3b0c02384fb0a1a000c277816301d203ac90b831d1d5207dc0fa81f31d6a3a9484e8ea682c73b0c75684ef1cba000c069880d1d6a3ac416385f9063a08044db8ea4824f3ab45d484851d6e049c7628eb11d863ab43438e5d0bf23e9437682c50f421ea413b916d100a1e7c17c8336824f10cc2428eb71cba3ac47d287a122da1af4757879f0cfe459a05dd1651d5902e627080030c22058c9814007806202ec75c816b1d4e001c27084f109d613947608ebb1d7a170c25b852b25c5001e05d8eb9000e3ab47588e5d143e440a003c19d1d82049c1908eaf00f202e475885f9000e3a9402e83271d6a08043df8821056620b43ec80e70006098475483fd04023e4c30542b382d63a9c05d8eb90b56170c9b38eba84c3049c1908eaf00f202e475885f9000e3a9402e83271d6a08043df882101ce0674760816b1d4e02ec75c82610afa3afc316831522163aec2d5936684c3049c75885f9000e3a941938eb504020c8475780790565049e0b58ea7024e04940178d4904c23b1434a82bc84c302ec75c82611d86088c75843158a065ada130c19d1d8209840b58ea701763ae40038ea500ba02e4011802900063af47de84fd1d52) (ReplayFast.packedGroup 6 0x22ec1e783c114d20f2c9f68a46a4a7166c9f6933ca48348d43b593a7079e0f0453483c714e22a4455783d724821cfc3bc877b0d9617ec54d924d895e3e42920d5b1155948de2cf840ea46b0f3c1e38a7115460f0453493af152148ce365934ea463167c453522f8e7a52fa914c6db28c5487e3b8876b0c7a48662f392d6a42f141425b520d8326470a904c6ed07fd47f6165969ca3eb00c400f8160802f005c01191f4a3f30b2c9f351df8dca3e4258ed4a92a39292658e8a49026e2e7a52ed1df14b947d60b0818aa3d30a2414b8034a3bf0f5c1f18a4aa0070f5c3bd870b07453fbe07a930684030f547a94025840200927f5cfef1fd61bb48014fef8de21bac7f751db970e29041148b4aa3b31afc394430386f60c0a8dfc37b057a0ca44fc51b9837a4e1a8dac3d72381077e99a81df0c7d46be4f985cca3070f8c8e7517f87c644c28b9c14502aa00d275ec1051d79409e0f9902693670e4c4d949d1807e2742568c21915a107fe18d81fea2e312acb334e9982063a62822c4e92089128627584a09ea3167c7a84eb58f123ad2762c7891d8926ae3c389aaa2d70e34ae34c8f991e53e28b2c0d72d493b9e01c8ee6a2c71694b54515b89f2476a7fcc0651ff100660168018a0f3174c83c48df83ae237a8acc0752cc106e610781b89fab040c7ea51418786585a89bd13f2b8544a62749556a2471d2435151178bba5852885c5e12805008607b8fce8033006401051038baa579a87ec5db2b11436e2ea94fea167175ca24509d8f9e0b1a4bcc979058d42160299136a03f07ecb3c50178476104a506d181236228347a7500d85de59ea3dec05d04021ef2802c0f125ed3fce108920e9fcf1e14a324f5b9eb64d127e2c58f19613e9e2a28e71203e16ca7cac61f0b66143424c89329f273a9c1d343b18762502ca744f8f892e1e9424a4f7b879e46427b6c54d238d3d862d481da9ea305542308570873f4a141cf856e9e9b0b741dc4f4388a215b27a0c59b20b93bf62ee91289ddb04acaa44ee587ae4ffa762c5dd2d613b0e36686f29d83169c1cb87649d7f03dc8b94ebd89fe065a75dc5a703b53ae6b26883521b93ade19482c69d6b17649ac48138e5e204a23dc3c728310ab61e3956e82d33a6c1bd83b2802303b401c92390f4245dc408807500b6080c278930d0b0645cc0088169055a11ea1a9c08f05f5048609083529d671954758c45b0ced3abe36386c11d5b0c943734eab8f124a3a754c5df0ad93a9e03c91b89d4b0fc48454e9b864e0af274ac64b25753a3e0de86208df3145437c4e778496107272ec3e315ad379e89f90f31b3318642004d49ad6619c2673c6490e0e32be95e86c2975309543918ae88f3701843cd4aed88361b1a136c69b0d2a09b41a94aeb83ea08b2560c77f0dfd287e22d867c9427019caee49f3836206dc10985c693df1e2488b49e787164b6a4edc4f9096d27467b191af2b39273e08687c0809b07ac02681e89393014c02781ec937b3db47ca498980f626224dcc05b061e45ca4dbc0cd01ae09424d9c24b031926ae1e3968c928b04640d948df8202230602680ac915315542a98292908f1cc4aea8728907b482c5d9482b8d8e0c1c28292b6904f181c4a2482580660ba419293289033198c12a479b921a13cc3cd481585c20f0418348138f0a237a006c15900192036b4293e70c6a4b3a404d643295a426c4cf95028ff71b6c49740718dbe01c23fcc3c5202d1fbe3b484de8fd70f3c0f447e980a6062a006c2a100191f9e2ec86468fc72c6c587851515dd1f2604180650652511a3e3c0830a0648c23cac52b22091e3e37586ef21091a5e67385f11a0118b6a9e8d028c171b34a6e45f98ee2105a2fbc213228d146603a830d05de454a270c7312c81103e22c8d98870b117c82d857085a31c7c16890f30b164172168c38505a21c84879858b0b1e54945b3833d284a0d6c62d812b1ed10ace1e182b2870b0e14676903d04ee0b4414e90ed16e5102e19e942d20790e1616887330e4219fc3aa87530d62439c20589cd2a4a2dcc19e840f185a0f8c1c283830ef244c48ef84f509c2225463344e1a3c24e1c07d92cd2375103ea928b73078655f4a128c6688171ccc3aa87210b1e54945b3833d06ea0f8c1ee8c2318b60e761e1957c86eb0e142bd913086e3163ca0d431d887e509a18ac14120490c2e2f0856f09165a1a168c71f238e2f849d18bd4856b56ac0c242b3a23a56a4b0494f4855f0864308426185c21b1a12ac4af0d8d08ae0679141020a48fc26d42238ed2135c26e80ab820602aa0e6c2071dfa4b6c08c81cc833b0f0c3978f42832f0cac91a416383863fca093c3c9083103ae3b4900c818f0144afd40bb8dce141436340b980fa0f0c05c40b1899a02c205cc0a52c2d01b62548f90800f133c934400380da3ab472e80031d620c4c18680071d8a3abc75c837b22b21a6c9678eba80db2ea4001400780060c3475783131d8a0c3c3e88eac800701b40038ac1000e01b40838ea901723ae40938e951cba3ac403680eb01a6000c8ff87a10f5246d440280bb1d5e4d040cb8eb481771ea44028eb1000e02e475c806d01d61f447628ec30dda436c7a483fb2b4a3ad205cc0c71d4a01b427284f11d7a485c05c8ec0801b0d241b84007818e3a940b182b300da058c91787a1236a031c75281fb1d4e003405d8ead1d62)))) (q (q (ReplayFast.packedGroup 6 0x4403293808be7176c75545ef8f120f248bd45178a2e45a224fc72726790fbe2e8918887b3174c8d142cf8b5612da09cc29d2079038685d90310d1242c2067c3d52c164372033c1e924ce079202cc3cf0601008e8568f7e80234bd413b8059004600441c680e10272008c02c92f5019e00441cb838d04ee019c2cf8493087e0b3c87688ec859f43b4472922511ad04e6008838d26ee243a067c011071a09dc0708067019d038687688c2819f167c1674063879e038202cc023019e1cec02c8063113a4c72070c0a90611033e00880cf004601941c688ed28760b12031c011071a03840118059121e00441cb80630b4a090c0c3812b27464a9c47640e181c24c4400840e180461cec07089d70272274c1ee806700ca4af4352413980461cec24f4059804601644338011071a4e6c463405980b241d401140df887e39ca05bc0b7247103762d2818680b3008c067887f00220e349cd88ec804701642d2801100ce008c42b8903019e249406e89210926530c3588917071a117c45a93a111f9037603395a0819f0e5c00840239206004401180590b4a018c121818702a223f42a194d480b3240c4688011072e4ecc4924023872e249200bc14f25b5004600880170046234402c93b31341016606e80cf00c6167c4bb818d02a20942011c02300b2037c2d2965312ed037e2d2897702ae231a02cc02300222682011c0630b4a0634121806700b2037c011963281bf019c0318f711eea15e47bb405980ce1f6c24a402381c20874200806500ce15f42bd8e872046425c3ed909301f24c1a00bc011130226fc2cf89df130226bc49240119302038403180110046005c2d293dd0319005e07089810022005c476802300c601640a793dd030901664c088d101c2004401192eb0801008e1ee8924802339dc46885590b4a25dc09593b50b4a25dc011814f00c60634989806700ca018c02c8f6f210e40847428fe3092a3c243ed80112119016639880df01ba0fbc1df80670c5e125200bc063002e04ac0c5858b29f603844c080171d16018c09588d1030a062c2c5821d0c42277c73485f30bde04e4492884d00b2100420283d91d7d39de73b918e9d1704ac2d289769cd3019c0318e690b063a1a00bc3550ab226047cc801725422344011c0631ef1005e07089811f320d542ac80630046277c0c6818b002e087446681bb048657fc7458f0f2992210a7bccf7903193e662c590c513be169450e88d0935f038406f80dd07ba0fdc4d74f7d8e4e0db27bcc243002d26be03189af1ede15f484549af80ce019403189ae9303260406e80cf00c616a4af78f5a935f59747bc4981a03a243a4bdc785289525d62ec906481c3038484a495f88be39ca4abd2e50e464492070c0e1135e257a070c95712f60384879898092df160c7cc45a3a15a3df2070c6e901c2037c03380652b1e168c4ba86e70d9a42fc820868921a1255e4ab83971301255e4bd858b12be019c2c78957214a1ac4249845f12dd4296a61895e92f7257c4bd8067135e14dc2d28494935f23442f890a5135d461e2ec9186a9ff1c9ca0194f985ce0ee2a7ac0552a3d4796170914b076e1c9410c900920950d362cf834c9cef1ce439d890287170e4c73b434d82ae0e2c1a6897780c6062a1a6c1570ff225dc393857107161f941a691e50e5e48fc2d887250e421c9c138c6c10d8e0c9413851e5869625da3aec45f0b3a1d743b491e4a9e717842ba53938e3a442281cc77f0b4240e21c2c59f07092bf6ab68afd0b1e2bd2544ca930bf62a22841c6eb0de2420a961c07f272504a638c871b02512df6a7992c316f952ae3b3876d0c7945462749150a9531d9c3b7841ca91f4a141c34edd80ea01ec76e518d80ee4632a3fc5bf0a0657d2a32c3c10765518e63785fb18f151262cc94478bb215d2a16d0e30ae5509e2109194a15b42b42c1857b215542b6856857d2169507e23f9480a32b01842799194a83745cc2b84c598a8e3162a0cc72928071554a01540b848617743f554038aa600d29dbc38b08254e9e27486ef0a354dae323820d0c794d9e32a935fa3be3aba9acc53709194d1e130850520954cd68738d1b19fa1634670532d81aa034430853218cc60b7c361530b86f61b0a981d2391dce00ec001530187820b8418245b1879616c297bc1af0aaa04a2977c08126bd4ba62bd901e9d4703dc7518fa4a5bb1dc4930841d0496065a961c5fb16e51e663978798a53705040f250cd89664a6a221c4e9088541ee86686ed20f54afe1f894e923b94ade58c8b1b0d562c52951c0db0966172c2e681e30e461b2294dc5d10c0a172a947c20902dd440e2279102a51313c4944528d80f20c348cb528988e200fc53c4eff80f201d477f52878f0a4e9a932c2e113f149562bc857b1ef1490626d932109ad1d0e1e787432b6e2aa291ac7710ed61694b174743879e2a449208aad0e8648d454285430796291c1e08a69067e280a920c3cf15220f0453483c714e21cfc1eb92550ef148d692083cf246a0f2c52383c114d20cfc3b88599253a15d292ac6cb07820f3c53483c714e20f2c523969d07ae29b2920c3cf152249542a383cb148e0f04534833f2482192432d87130e862ab2920c76b0ee20f1c1e79235248249542d592650796291c1e08a69067e29c4363927b85964fa2932d675054e419292bc505256949561e792351536) (q (ReplayFast.packedGroup 6 0x2a96b3786af154959d616e8274acc31e2412790fc97c359845f08bd4acc3164cb304d179a261ab468b566f95561ab4553566782560f62950d2a1170d51ce1988352a8c351cca308b66a8e7164ca3956618b222f42b2fcbff0d5a300aa30c59328c1542e127950aacbb0f1c907565997f216445f3565599b2163c67b565397b6164c5fc4117831e045c0c65513808e1c7ca8989d6ac970cf45d55645857258c25edcbdb0d622f5ab21c30f15c959061089008ac771184b19c59f092d58c64eb8f438b3e15bc2cf8f43212558be9fa942c97c3163c5f05623892a125c23f8468a92306b4a485617927e1deaa7fc1ad27ca172c3939608a7cb06b42e647c5878e53fc3e253d7a7662eca9ded3e527ad1a5e34b85ed277958561c6814f2c4d582e356898eac072fdc3568bf4a9d314b422c94e924b94bde1a892f6abff0e4c992c2c9058e4c94194919aabf72e942c88ba09e8305442cf91c70aa23d0279ec15905360a2caf74159879a3cf41b981591e1d57be1e680651e1e0db2ab7c7872ade107410583f92bd70aec16355dd871a5772af1d5e30e76579ea818754abc72edc9f58bb0abbb055c2cf818f031608241285221877a4882aeacb2927662c9275ed2f124c21c1475e841caba34ecc56255cf97ea4ecc5f155c784ee0762ae1d4030e0156fe6cc90f2ab7b53fc18055b582020c12a0dd41b2351366696b83dd1b3156861c99344ab3f4ecc5f355998bc20f240a8958f84820ad28d7c5d1235d562684f81ab1fad21ce1e0887306020c1438d9327287d561e08290a4a0834104351557d8142136aab6c04f00a607baab2cf7703dd55667e28b78a24f17743c49126aaaf427c2e35549851a00d2aa1d4ad053e00d2a8fc9d72a3d103606980e70a7d101e203840ca25744ac29f5525879a573aa8fd0932c7932662c98c98aa3b011c4cf8ff10ced545e61085911845540e0b58c670b1e316a3e1c2110f8553fea1f8304a0b7119482d9692855b466c4458ebd0559436e86d8610a9fb196484954fb8a6a148c07454ef81aa039412854ed9d7a061a3d2c5370f0a169424a84970f4a142437e54e9acb61242a6ad32d2481530e2288f6ea9630f5c2008619227d524684f85cea8bf17443b9544b8b3e1252a16d49119fd15ce2b7848b0ae51f9e2cd824f0fcd506e2a685d3235e04642e65419ac7a15cc2e98608a807149c29d80e8a7bf171c3b68728a79f15ac2484e8585ba0c020afd2f51d09052e0af814aa76b177c22ad3b50ade15b422a9092a76b177c2a789d72126119c2ba53338c22084c2e64a5f94be17ec530531d8baa4c142e3809b213d4c4e03281eea6231e14a2f52f5ad1215ba978c7690dfd0dfe1bf82faa5df0864074513d8d9644f2975c119036d4b765c593b316f14b0e63f93b318d9052e0a58034a57f174432386410c0e1492935c5470bf649aa951c42523293da60a8859f1ed14a869d98b74a4cf4fb48d452518662478291fc3c12c9548d621f851520a948961de920e8bdf0e4c2f752218aee3ef2907c393144126be2f189ae801b0d24006914b034a26fa8f4c3e32c75479639d94bea347093c83b51858b361e142ec8640a2f7176c32351738bce4bc28b4c4b50d8144c62f39130a2830f3c05485e303d53d4e1f191310bce3d4c0c889c4a22f1e241248126a2171b8c37280e8a1ff1b8c96085011f2143de4ef8704a1c7034c87f50c5803a0ba285dc5e90c453d060c7818b046a05ba183c3cf060d170610894ee80cf178488b8f4102a2166c12194f30c8e190402884d30b82019a008c01129fd42c6008942ca15b004497750a580224b0a850c0112831427e0089402a1370044a0d509780224b72842c0112109425600891e8a12700448b9508b80224a8a843c0112469419600892be963b004458e4ebd80223af27f9c0111fe50ec600883b095db004457648a9802222a23e3c0110f8d190e0088642a083004499948478022211a038c01100e102e600880b8a06300448c240c78022031a55fc011157d408e008923e832f00440cb502180225b12805c0112d853fc6008909a8c1f00443074a9d80222a727e3c0112d053ef600894fc9f3300448504f9580225952404c01110113de600891409eef00449e74f75802256fa7b8c0112bf515de00885769edf0044ae84f0f8022575275fc0112b0d3aae00892209d5300449ef4e8b802253a2743c01129d93a1600892509cef0044885499f8022267a738c0111f8d39a6008920e848f00441234a6380223fc24efc0111f79078e00881e28527004414940e9802203a2292c0110a4900d6008803493af004487149d386920e344cb49bf8836412a0dac1b50b9526be00880a9204a4b84adc90a103d92686738843f1f2926060c882cb203525de13f8d48860f02a41834925a13e1d4a490c6eb0985245e095821d010a0792487d00b2575240e1e091e4875f004457481af224a12bc1d78aed0d8a078c29a809b260923f617094b104c123b647683af15d123b625782550d8a196c1bb48d1a24a4c5c39188d091cb142c30848d787864b42468c5d5095e0954b3b85ca918f0044a018a630069230e394841b8022106a45ac14310ff0044acf48678baa1dca42bc011051655943309418909b027498047db8baa12bc89285cb21ee15540d8462f80224d9488e82dd2805051e22a8ea880cb00440ac81468023) (ReplayFast.packedGroup 6 0xe47fa8f7f06fa4b5c81d440985920a6c145834d290250b4a4082c905360a2c018866128421cc40a582c905160a7414d9481081216c468b93bd0ff116c633084b5138616c436083252dc9345e398814b05920a2c14e829b29020d3420482770ff2345c23f8493087e525c33a4d17a2861ac4b29967b1b32345aa40c2c90812052c14d829d05161cc42c587350ff23e5402387508ff31cd401886610ea200b42f294970ee61fe47b8843329021242a4bc9672bdd00b6330802d096a427c4e1874b04e1520616386fb0f9e1b0a204c14b05920a7414d828b04ee0d3452e9061081250b67ca89b72c5510264c580310cc21024a10c7f91ee24ede21984928813264c204898f208627b2204c47f2c46124c286843f20aa19d433986b10e1a10242b18c949387196c25a89c2a64b1b1cb6886c0a58319f47b882709efb1cc4b6d827095cf57cc3048fcd1e963c640e08a9127fe2a6a0a5c15715ce0a2c2cf836d0e4a1c8439387311efa052c13852978ba250a28d3d5910ef144ae4c98cbb1e76263a821c9932c1632ea75ec41b0db65702510c0e312f1127e24f836c93871b1c8ef82e88ff3575c36041b3836647721e2c6c30f9e0b021c4d4970ac90d361c483c514420d321c5d33519c2347ca108cb8869b0f141c48731071646941a687871d7a1dca3ead5f30ef51026655859319290d364e187d50716469445a866100661fe41c4834d2a7a12d43a5847f2cfa125492f9491268a1b047e386c6869b270c1c4838b25b6469445a952313a60d343fc83c50e620734b3c83ed07d6092c2bb84b1208617942045043889e410a0e6c34907660ed4172912d039a06324e1c38907164b6c8d288b52a5a1fe41e2858b02fe16a420e93b70ed20f4c1f683eb12f200c401982c72dae4cb446396e70e6a1d443bd89678c5a1ac4b17476192ce270c508858d13c516c633095310d8e5b4c219842d081a123a1fcd1112d990e2e1c583892ade4c921c5c38b0ec20e241e2836d06e616c43fc887f213a50b421986610d860fe475b80ba87f31c8433083f925810e2e3fc83c50ec221fc33080330712520414a92970716105420e87dd234e05fca98912b2db210cc216848ea52f52041b282950ff20f143b0887f0cc200cc1c487310f0650b421692970e961a7cb7182c70fba1a6c36156e7abe657bab72c2e92da55b8e0bf93b6a35f12d48d755efab221deaa78c0e90a4a120424a548187120b221fcd1a70e4a11fca4086e52a620fe478780d1085a53c2960c6a725821f3cb7184132a6210b4b628490a223198490391110dcd54c625686c6a85b198436086c7064a3c3a8e2c695058d42e6a9885c8a0c711fc2188492a087088c75491c509b11a7e163869f09253f7e4ed863509193e6e6908d0f245e346a158d0b91f36410c7ef82b120c54fd635586b1155a3014686920d18911a5ea1686970d564fd2a16c6970d5650b2150c47f086e5702147d65b085a12c429f848c82b3056414782a12bdd5b8e3e78f0f06521b229b9caa91a123114841d20d18013c3e91686c68297420c041842d02950ab6156937282973c3c0a54f7d9efa15c2b70c5df09b95b7e2ec9068adbb16bc67156db810612b443f56d98aee1f7436356d7a2160aec7c884b101d15b4e05d86c2ada30c9417452078d861b14041841a855b4aac156433981ee0ce49039238ac7f58fc0c54417acf2105aa9ec731234a0d2485050d1807600e400150cb81ea08c2840c4fd0c8141ee67c85fb1a1133c683d90d121021bbc865462daa7a18b20a5c14b06d918b667885fb0c59469e07391a6ad8b041429f43918e920e42b61d26923665636ac6863ea6b35b0c62e51458bb21e1429b965126b24dac8a256c38b1e31a28dcc247009943f68da91b923a91ee61b5836f0ed6054c3ca87b921f95ade5d88a4d173e2f4c0c983a2ad6709dc80954e3a9c61d4ab58c43f0991521ea438bd6ad53063c2b8818b04124a12a84cbe10ead524e2f394928a2f110428b4c91aa123242b52c54703cd54beb2d848e98b354bc62c4e85806642541e08e84ad2f1dac1e18066aa4b0b2c1d04ff182b605247f853a7a5c23dc4ae45171a8061c1279bc7312a4901160768044916b0d2445a400da34a0032317cf370c5d403607f93a69dfb03b48064edd8f123bf23f3c7890fcd23f61e088fc9cff17548b8482b80ee3b721bac73f06e90ec641586c28457027c1154189872e06221d5c3ab0761262603089888a3303c428c49b981ee26e20cdc1130335110e1898442808b011473f561d807e26f2805c03d1ea9397e07d8e5e845f03ec11749a5ac3a26921ddc3bb201553ae2ea96968c9b140c3265021ad9640827ded4eb1f7950f63c29072a81f503c2c9943cad3f113c3ca563b80aa11a2aeec24703d155be1c683c52add512e1ee908ea00b01d48025083853601541b94c5998b2315a43fc38d1e1e21fa509c59f03165a2410487312bba26dc08282c72c7658cca25928514260e1a83dd08320f559d615c9674ac4f563c2f19626ad272f84879558f87920e4cac756919eee5852b3ec65d08fe113c2a9967cad130e340c7562784820f24b138185015e44b41c587692a0d21fe7ca802f10fd5a0e9d18be6acff1dac180559fab3e2fe2b3dcc850d5a3222b3cc18d022e458245ac38d077e22d496d47f98536054c3fc5677852a0b22b37c43f2b25))) (q (ReplayFast.packedGroup 6 0x16c49d18168802f005c01485dd029e090c15a40178052005c04941b38352175c2a984b50b9904d607393f8812700a409a80932d9e3cf2049c1350052024caa9801f006200cc99486610d82481c25a81b3132e0a5416d941f0dc106ce05792f106d5024e09a9329026a00a404981b3086e1b021b9c6870d0a40a21b6c40d12f1024e09a866101261b020e6d2ad290d024e014916b005210b409a809309221984019840d2dc9024ea0f8092826b00a409a81b3039a3cf404080d90a12152cb429166839b04d423f81b68367020c2198f3c826b00a40d985e3039a04d487a86fb09b624cc03e844f1e79052e2b48fa30ac504d60e681b300520db41b9844f1e7a04d40a543738bc658e4adc8f3d0cc22094a98436d869a00a40d985e30e621e2c3b941cd839a06ca1b5c14f2b990d9675780e72dc909c606980d50dcd088e20d86bb01b244420d9c1b30052024c39287210e4e45ac3988270836f3adc4bc41b38052024c8b580831e7a10b400f8505036606dc24891b30a76585416382350f9106de21685050dce103424841b3a2d64d2c24882bb23665a420bac4f10a3105a641e83e324163032014c731036e00a48d289d3116a05a41b281750856088c8788029234a22d40b4932902ea00a41a4850903660a76b048610836700a48d288b502ea10d41b281692d1e0d3401489d306ca05a48d288b502ea1cc40db834900623cfc34c8509053a10d40d980e30dce076c75e429d88564b6c1b5914d091213620bac36502d200a48d288b500620d241a681750bb60a740d9816f0aa6171c1b6837326524dbc85683b286e709340c6436d82d205d42ed83650052469445a834d00620d2414e81b30aa6171c398862b0ee50a7601491a5116a05d40b492db13a64534b4f417586ca05a401491a5116a00cc4e98349036e0d341b5960929220a740ba436b80620d240d985d50aa6171c308850b26510a7601492db0b160d940b4812b234a22d401987e5069206dcb04949126521984365829d0e3e1ccc21e843f0ad224fc3bb429d8052469445a834d0cc20d943f281b700660d24b04949125b6162c09587310e5215040bf90f30aca335414e85ed19990d960b481cd836e5b6a0b4c029234a22d41a4873102d240740e681b700521ecc0b4901d06ca1d2c2d291a5116a00c44e98349069a1cc442b817503650d9601481690b4a469445a83490e6219748318493085a0ac615882c685431e143bc877b0d96179c978864082d30d340bf8029234a22d41a4873102d2073621a82a082d3073401491a5116a0d243988169092610b421896850e9505a601491a5116a00cc1a4816900524b6c2c581cd069a1f9409591a5116a00c40198349036e1b6c352870105761434a0192f12c12231c1b290f307110d9649f829d0c3e44fc5ea83dd18b5073601491a5116a00cc1a481cd02d305a416341cd869a05fc01491a5116a19741a48731039a154c25a91c50d810ac634d86c0853b526463141cd8052469445a847f069a54b43f289d325b604ac01883490e6206cc06880e502ea14fcb10858b092210fc21784310d2a1ccc0e6829d0ad2585a14ed2db025615a430482b112ce2f6c14e83650dda1bac83e43659996334c9dd8c608563318c1ee8bdc853b18244b390a6839b18243a895f321a6433c3c7838a82eb07341059678829716a41c740b3886611f47574029acee052c01487a5029600a4016c6db12f500a60a58029036e5b6c43b817510fe0a2c3309324805306dc3988029053a0dcc1b581430e4e1c84392834b258100a60a5901d005a0d340db80291326052c05983650562011c43f80330b5d0d966228d1f190e56c468e40b3869a0fc40db80b30052264c0169373056230745528f09011e2c4c9ca8b1085634ab45fe939517fd00b60a582b1069a0fc40db80290e621694164828b06ca0db40958143005a16bc023891b289625ca016c65b005a127c34f843f2822159a016cc2514fe33249068bd6805300b40db814b05620d3480e82c904ee0a2c1be85af010200a406c83f88b5f21fc84f8031235d0df61be93f5183a102422286730c96156e5558c471a1648346014409900633821bec6750ce227b4383870f26721d44204855b088a0df45019339255a2f2a1bec73526721d145e742b18b360df2016c14b05620df43eb81b70e620b2414585af005a11a443f84930ebe484c16345af82960ac40db837d069a0b241b2836d028604ac14582770fae196c39892eb093e1a7c21f8f710cea19cc386870f0ace0fc42d896b70b5e3334615920d150916be35890891f8644fc2d78cca8b63302c1eb83dd173d127e39490630aad0d961b29689047a58fa204d2ad2d6d0df60ab849e856316940a541b7853649120bfd4d70b5228849a28f5b29de04147c7417586e60dac0a987270e421c947be414b82960d34a6b85a90ec6076c390871d14420dac9a2828b21c65b920a5c14b05920a6c145834d07e25b6c99287230e4a198432d836d1f2a050ca7592eb0102035c06c8047136e49f490391bd057a063415890612be5052e164945902960a7414d828b04ee0d341f88409197605d4a1680310cc2508465d85b126e605fc23f8493087e19cc38387d482ff4dcc7cd93f50cea4dc499c41758e6205d47ca89291422254c8c189e282eb00c401681b72be618245738fcd1d263c640bf817501da) (q (ReplayFast.packedGroup 6 0xfcc89f831309ea49e2576c6b10e6a2bb4541c6b121e62c446308bdb150626ec1ee91d325ae0cf4af693d1025a23d41ba831309ea4c52588c44526f250d42ae8a5926362bfe33490ec95db2db42229558954b005c81e874d22861ac4b2f96bb154a1cd49cd84090bb2194e19e94a10a82194c8764ae78e461722555c3d3297d278e325957491db514458b468f87260ab229ed0c30af21a3a20bc24f07261e242d2841684eb0e4c127859b04ea3ad2294d0f30f121c14294919b0dbe011c29e80e90b160e4c8d189e303c621ba015c02b1d09197e32f88ec91a3006c46849af879e26ba1d5c379075504e61cb813894431984a9841478a9e051a3aed3930eb9284e1c9962684db005c1364a118bba5772439c0d110e52836a739564879b0f3498949ed819a4c724f1c769212d18ee07e863a8457178c11548ed869e59d2468c0d72b11231e42b88c6875f0ebc47688d083f707ec8c649db81ce4d9a4e9c0d52115077e08c81de87570c6c506407f80fe0eaa4e1c393202d07360e68756936f0b2c8e849979862163c614496784c24d1c25b495b8e5e5b7a4a9c3ad1d55251624c8ffe916b1e1c0ce487fa36e451242bc07f0106172a422c3c925a120f612196c31f0120967b8955684730f0c2ee80d10472068493481ea9007420432347f9993a1644654441d848210723f2c7231fe25a1a0c7c161031d1f562f0801b02b657323e4c6111e8a142c38147b985ce0eea231c46308a63de23d9c2e71ee91e3e89385dd078606a40d994f51d0e004441390648ebf167c84d4417882e09d43b886408ea3064c5c141b5895e4b942ea82611d5e142c07281b48e1b084c07446e1831e4a3c0c546a5895e4b94757827109fe490217fd10b05fd1a7e3c4945e8d37325c34bc08f15f51a562228afe85430874150465d8a6e487a31ec9f922ae0ba407392b48c5730cc8f48be88c1b0344a95414f8ace5734027814e87630b7c1d845bf9d5212522d8c04f1e2116be25480e88ad3310c615858d1865159e4e49506885310a48ca44d581a60c8cade830509aa1c0a2b1cafb160a163458745198a4a191a1dfc3bf19590fe61fc8bdc89b34f5466d449f8e461b021fcc3f917d111f6582808f194110de68a8aa90452321a1fcc58d17f50efe2c68ca0873f2a8c542858d15210e4629589da871b33542228cac87173afc886438799f2336c50e8d1486df33ec66f858d1a310dae57d8c97011e2a12181c30305890da623083d886cb1b0c3628661096d0d8e35e870086c301c4361434d8a5a490215ac2b52d990d2e01a84b515d90bfe9038081083645a401a42e38c961a4215bc50b1d5d02ae05584d6856b1c8cb1b429baa5e135a14acbff0d5e2ff20dbc201036e4372145d5170b1e164c616423dacf61ac43578c82844721444ad41b7859606445d440bb877202ec4a24017871a005a0bfc0a92d3d054e04782f68287196c36187cf0d45048e1d983f701770ecc10883b88053321c1988b14802f00a400b876b0246005c05d8028827316848544123836e1bfa05dc6db2c0d00a600b83bf079a050c2d2815303163dac0c7823d0ee20adc014813901760f2c3b5829505160a6c17f82b5123e048c295910d15d218f4254861282a7005c01483f88287005c014834d079a050c1b4815306d6063a0a9c34d002e0efc1e683cb027205fc0148771028644ac1b0829b05160da41f882228287005c1df83cb005202ec14a805502860e3c0a942b782ae167c0c7818b04120e7a014c0170052169415b82c906d2063c0c5823d24fa57aca7842b78b4a1dc43b596a68053005c164836105360a2c1b483cd056e04e405d83cb077e1cc41c4842d204611a42658029092a062c0918387058d00a600b83cd056e0efc1e582c907120d3409c829b017610b423484af0516408c39883610cb60da43b5839106aa162c01482e321c648b41b742e38c120fc40c28f6b024611f439495f30e66259c3a842b7869a055c50942b5a0460e3c1b240bb869a005c1e680bb203a05fa0a9c1b7213a1b0a05dc017077e0f2c15b80bb06d20d84145834b0e6216940c5874b086e198481b40bb856e0a5400b8363056e0d2c1e587710ed61cc43a585a50286054c3dc838b005600cc33182b51d5e1ca4a9a80bb096e16fc24786c310de0b8c29244318356172215bc01706960adc39882c906c21694b44818b09260824a4782c68697127c00b834b08620d341e68731052a0d843a59689031626dca7790e31cce54d4082848c893f005c3068771069610c41a683bf07e20f2c1e6829505160a6c1b0912b0447088c0c2836ba1c625e2111c74b0b161cc41aa8f6b02f210dc391822306d6182423e95f30c5a1a5c7dd447d9e963fd47e688451d2510deb72872901c64a12218c34b002e0fe61b4836307960efc0a181530716198c15a8eaf01760f121c5c22307150e3e33182228697196c00b847306960d341df83cb0ee20b24145829b21620b1c3e7836f8d861b2c01491a68697005c15bc36905910a561a5836e84eb331c9a240bb8d720a5435e80bb056e09d21a5c72506960e2e14a930b05850e2632d91df1e1d0df61be83e307ba30221becb9d07ae2eba1b5c16d1ed642e2160cf4529a9088e20d82230102481a15ac0e72da609ac160414f829e573214ac6e106520b020a7c0af01a2451a049c44f095a14ac49940299976) (ReplayFast.packedGroup 6 0x30dc8f28c3e94871ab4257925d250e06dc61393a9187d28de3568c15241a31d4257925d18be4ea49bb8c7c91db450c35686b111da28ca424c201228623b439d86b10176009c52e884914ce29bc0db8a9927fa2a3a424c6ad146e4a1c52193e70596212486e8a5f25ad212642491e514d5290e54b8a6523d22a7a51bc6ad095e5a1492e8a8120ea2a32476c6650d6202ec01388ed177a2eac1eb8be7274650bc5ed8bf9146b1164aca48ed804e02ec35886ad0cca23b42968a35095e4a1c51b8a3b8db61c0251bc74d20862fbc9fd9602946b1ab4b42925d17b24ea49bb8bf691db296452b802d14a5080601380bb22861ac43568a3311da080451a8b4f167a2e0c1ea93ff16f128d61009287146a2df496b4a3596662d248f48b4684031ab43588201095e1754296968524ba135c5b5843f1f8a2dda519cb2f165a00b4aea48ed946e291451a8a3314860f540168a3b285e28fa3a8c351212908065a78b3d036e1d44100489185c2048a3fac2e71f791e362a0878c8177005c39a802722861ac405d94752cc222443fa862d008e1d542c58147081e424c8ce93208ab71ac4356855a9123009c8a194752cc21ac4a9341438cb617545398891095e39fc8ef8f9104aa0b7c01a88d122163aa4abe40bb95da450c358802715422c4c3fa862d008e23b40a183bd21e6162c0a3826f081e424c39382e70175050e879858b04de1c7c8ce814291db1ab435888ed18052c4e3c3922929d12a868a186b1154254a2476c6ad0d6223b45ca4aedacc2009a550d475004d2a0e3a9873b2a1129ce2ea9047075d1fe62ed887720d21c6c38b87f891bb175425788670e321c5c2e38fd725ca084c36f807129f655f2448c0a708ba3c4243fc6cb125d0ebe257826111fa1c8c1d747f985c240ac9a391f70aed1fd6257854d08b241e4574821321b5009e33280268a530b8449786e5024513de2f88a86804f005c01342ab8b3221fa013c5290fea0aac3588bc321ca009c4488caa804f09f429484f70fea0aac3568bc3004e1fe487248918b22327a3fac4f70a5209f413b82ab0d624ddc8768bcc89ef14a459084f716821fd41ee8b548feb14a415586b10d5a2d7c0168b5c8a531fd4294889104fa09dc80986b121c229cc013c2772d0a43842c590ed06b20d7c387812b0ce610fc5f091a9004e3f7a448c27d04ee3cec8768c088a5309f429487f5112209dc80983fb173a2bb2448c02d04fa09dc870858b12f61b7429b8f8e8feb14a41fd82ab0fea2c5c44847f58a520aac3588f3b0fea29145898b2e8feb00b45218b2d03c223745884529855609f43fa8529150609dc8768bb6950709dc3568a830d6200b45de8bcb15d92a0e8768bba8a531fd415586b104fa09dc294849b14eb4384539d0ed2cb114a615586b10fea14a413e827706b2489423647f585561ab435884f7169e2d340168b1689ef0aac20b86b125ba126e9c295fe88db0cfcb2542abad6609f681e82ab04fa11b465393b3193511b600b827d207a0aac5ad81d9207a0aac13e8c5114e62f2495383dd025604dc6498c9b11764ffc651427d802e09f4236849b09ee40f415593b317ea0cf455044f7a07a0aac13e92a0893740f4155846d04fa33b4545943917c511b60ec903d055609f416bcc6905434ecc63d427d978e40f41558a7521e6302c60682a104fa0cf4541427da07a076415590f321fa30b40968919122a2ffc9918acb011e0cc4984921d20b20bec0fb822507be095c16b827d0fea46643c991ef093611b428886d10bfe13da616c993174e204e19e83748543450c02390f30dd20a848438812981b450c5f182a123a64f443768cf69817450c59582a123a64f443768b90978f40f41558a7514820aac81e8a55067a2a2c550d0f315070f741ba4a7583b240f41558b4b17720cf4634897321e64a9c2c5935906ea04ac8d4933d0bb2264c63985410e46153c2ba84610bf616cc9fb951f09321b2c17386c8940b126416586c690272f8c5ff858f10262f5a329c5ab0c690a8639d87550b1623d41ee82a0855729d4155865322861ac465593b3193d194e53a82ab002e450c4488bc718162814541945128721cec3588a2f2646299cb4d87710ca52a0e0ec903d11221cec5414a058d621ab45028a0716222a82605c6b12b3d2f1e0ec86b12585224635892dc855729d4605914303b2005c5e1889107ba2d5419e82c5055632d25aacb59285e2d52448c0171682313ca288891189a4c8c1be942e97872f1c9d98bc29817450c0ec8a75207a2c5c605833d21e65144953812b21da19a413d924b0aba30341ee91d3196a4f4420080fb1d3d3036876866d0b16514439d86ad181a5a1436d84992a06130c329850d289d30363a68c5f18fa2b748d4932318ea410ca5f4c0b83b229d48a18b1721e62edc60593e70596294c87e95fb26465114ae88ac894a7294c9d98a4e98171ab4604cbf717fb4ecc5f24bb7a7ae2eda58bc6ad002e575437490f3162e366451f88cf11a62c4258bcb4927662d12552d685206d29d69bb8017154a450c3588b5f0d622f3453a8b17192a2f2e2ec87350ca52c5e9d08c9e954b2a9400b9143207a07645768b170bb21ac439a81d90ca62ef452c90fd17564c8c5668baf84fe2e761af835902561c3ca9f9448962f1ac40ec867f148a2cbc5a78b1391ce238e4718b1191ea0f741ff821f044a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64c6008b170b61064e22a8acf0326301c2579685180a192c5db8673087e14b489044558326301c2978bfb095e5a146028929075e115465d87e517d114be0c99287180d064e374819314b617cc29784af1252189c5df91270fb61c5c30386051502297a352c52f11c5064e60381930be72fec5dd85b1a69e2fa20c9c4af0baa24a4352865b2d0a0954603819304ca17cc2e387190e3e1c9c2aa909f157e16c2352c1bb250e06d439185f3224906d62ea81b50d4917ce9438c0717762f0a0c9cc090be62efc9918cbb175a005c59891b50fda06440c982cb17522fca2f9c95b0be62f743fc8b31026e47545d64c09959e30241989661177d30269e48c01176e0bec042852b220a10fc00b845916622f7409b94369807452c392826097b31c3c93d8ce68c4f2eb41fd8cbb0c4e179caf74627802e2cc42eb91b50fda064416585c92b221c8c657452f8786175c257852f262e53fc38c87230c4e297a4edc19913b648b25e5c1a925a21c6c88d4bc7872649d258bc6cb162d2ede13f8bb69787179c46ed5910eed1f6e3c488dd0fb52eee36586cd249a30125dbc0171661103e2cc840e973b16849f9871f0ec52e5607b830f2cd9221e8bb88110b0613c4443930c804749540114b7dac264b2a373c4ff0dcd2dae3b4926e96bf00bc00d82a896bb3fac80090070dde3fb23f2c73d239919ee22f87e50ced13de2f684f68cb31964148867a92eb56d4ade491d8baa247218ac2430629184e27f8eae8a4314ac2ed859912ea4dac290861296ab10fc5a7c2770cf9115e2c685e916590e16884838508ae53f25a6c6552da52cf69168360965f1aec35e95da965b15144d04b2188ca39ca58bc65525c92c4e25a82b7118d20f6a9c96972c1e20f2588ccdf026e2ab2576cafb026e28c256ed5390761205633081a50836425405188149543073c1824a9f8bc2056ca7a96868aeb056c23096868a4303542548521248110f605984ad08790da60ad836888cf051c7b7846702b615d254ecb990d562e5a54bcb8d263e2dba2fcc7690bf102ae2ef80ab2dc12a3e2d087d6951b32646484a81a6be3afa53ac05305511e5629585db09ae1e5424c80850b66524c0e54a578d963e4251bc4af2242147c757872315d244941098f44945f481c3638505032d22ae16f88c68fab1764b1843b18bc205441e794e11eda471c23084510e4615444eb88ab07611f1605187d48497092c3e248e58512408c84a807d221921dea618a9c907b1664a70815108c220f242ac5dd0486490a321c01b034e0504a83455b8ab614b4321855b01763b5c1b195c88c87156c29686428caf12b422789328c87156c05d88770f0a215498886570d961b74a86864290ef02eca9c90f3002e28da2fbc5e3014a4e7a2adca2f10ee02ec2fb83cf048623948128141083614ac2ad4a538bc602949ce45f7945e14ac05d89ff145e566c2c5824322f61dac94095c511ca295c00b85e30cca024c53a841b006a294c1328a670d86564c267936f03d63ef42fb4a53ab36162c51780bb048645ec3b588e501264a042f195c514ae29d401a841b2b2612542838a53099e0b1415c82b694eb05044a58187037207a2537c2df060d156e1e792e12b924e9c257855a94cf0aa41328ee894cb58243094a5fa21a1b04363809f215929660d283b894af12bc3028607221a027c074935f0e46106c0d38ae894a756ec30942b7856e1b02522c4ad0069290e8f38ee6946f51845f0945115f9238e1e1852f0e46238a519c5e32c7256e42568158918f175c9c588c693ff02ec2f780bb112a450c35880bb1ed227fa517c0bb22861ac4a9c89ffa1ce566a4cbd04f0ce1252e0d2814103d123b625484ff126502ce23f80b291cf35044218d5e8b5f442c2d748e5829a553a297c4af2b51041e04f852f020d16be36186c105ca16ba471c5e3095e4b9498b94ff11c923762f184af0346172a455c9672b9a0bf436386c30a0a57d220ec3c907261072424d1d51dda4702008c1a90bae447402680108feb1fd47bc47b9895e506a2adc289076111563c383c711b902ee00b80ba847b3be43468f20840342bc346902e836f177c2cf84548177450c11e81b70ab602ec10087b928764c8a3dcc6ad0d621ee4a2888ab115a2c423dcd451145d080605d855b22861ac411e86ad0f7102ee8a18665047a02ec35881b70d5a011c0138a3314b2597c424820115992126358866504fe51a453a8b9d17b51ee647388e31489156e8a1823d036e1ab435880470176009c5a78bbd1912514456f820187820b8499182010a5108f6013823d0db614b4380423d836e450c35686b1008e02ec013823d0ab61ee4943884907ba379c35681e10d6227fc5884849952e504c54f47b98a5a28cc52b928717ee4ea45ec84592c65156e29685d5095e0ebc88191212482117406995a51d1658d43dc8122847b1ab4023802717762d34296865728a22b741e082e126462244100ca210ea106de51b820111da450c05d86b1004e21240db865b047a156c4a586b1241a439467493a30b22332c51a8d0292971ab4358894b129a2c422adc65b04aa0b2c86e90f32462265a11ecc17241a0f8c63b8a6d04a906de05d8a3711da450c35686b1004e199411e8c47036e156a51bc0270a5a28ec05d802722861994424820111da1ab43a69043146e290c9438a530d5a48346f38d0094a7) (ReplayFast.packedGroup 6 0x22a613f90df0eed159e3f28c49068a06a42b38b19120622a22b3c62f0fca312447181a90bae0f0c175875f1a3a40f413b93530acd1d7ea288c048e671f94624932304ee43b46024457868a18bc68c87e51892322c52e83d30ebe115c686462f8dba18bc1a28733191518be1a28c8b0bba1f9462483c3133e34340d483eb1a42487458c8401043a4b54026812b22e618ba52ec401043a4094a6d8062933f33ec2fd9136931746ec13b87ed05960162494d3ed27ba409222bc45719f51f9636e91bb068a322c1eb87ed04ee24a416582ed163201643f24929868a47846454849a70e087442448a987d634641a28c8b19f622a4170936491534ebc624475f8bae0d1464594a303521c9c60292190b910fae1a28c8b07d61cce1ee8c0487d71e1437f86cb0e650d163af8345189222a41f58a2307da24a4a01932e925322a4602874107a64af2426c84d0aed22a63fc94050ebd1f7616c83048ebf0d1462487f90ebe1f7444787f9068a31243af807f878e40ac1708a2100fe0eda447c3c705c248fc13895bc8fbb090483b875f868a31243fc83eb0ebe34743edc2e116991d7e1a28c4907d61fe451182e10fb65b4c39186490e4a198c330911b102a301400b8b97067a288c339843f06ba1d7c588434b835e0d2a1b7c74107c61de4365952513f10d161a2965d0ff10d161a28d0d180a47a468c4345868a337c7a98c04868b1b741b785d70ff20f1c6028345238604ac0c891d6868b30141a287f906ba1f741d0436f8ab22c443fc965d19f6150c2ac836f0ac9211e3969126901b17b49dc913d0eed1fe658c8017172e30143fc8017172e102c60247f9a8a234723f2c33f155a0d6c588812b0b3e46a4686926b19f51f7616587db878e09dc1804733ac4a1de236ec017172d1ae69f681e8801b2244815832b001908ce07a82328c4f32ec2ad89928c4b11cc88545f386520decb6945b194b604dc5ee45a3826e4e42011c0230b4514be2e1934888f713f4977447797161aac5c340c9953a2e4a002c4f30d1a03249638013000a29e423b4467a42600cc8c5443181ea47ac90243bf8b5618221d4caed15790e7e12280e8872b03ac33c42b7856e171a1c5c15b13ad0ba6982838b22310ab68ab863526750a4eb23847b05324b62134c2191cd1099e27a831303f20cbc3284235872a0ab210dc5790b063e5a0d5c397151d046e08d843b035612dc28287008357046c44587010d9610ec35e87050d7219dc33c963500ae3ef404181ab087e1da424c9383051a550c84f86430b92179c3be898b14ba51041be41ab82361c0436d87050efe1cb435c86790cee17143a5826882eb503c1cf416d9cba2b3a08dc537023504861df8c968237020c27c8655207a39cc95a842d00ae05b40ba811b1ce640f402b8655024105d64548846824305d4745812082eb1cb414690a08243099c090411b9ce605b481e823509f24ad429d86552212015c041872d02ea046ca569023213e428497b82e904d217243b481ab13f21b2c10d8169269e088a10dce73090a4d2caff411b80ae10b432a80830e5a046c1498035210a232c13285c52b960d820bace7302da40f432a8057085a020c3968175023655220bace73207a08d427c92b50a7605d402b9269287e0a4446341759ce608d427c92b502da14ec32a85ab207a015c041872d051a408c84f810905d209a42e4876902ea06ae35e86fe82eb3d7c739848b090a1ba48ac81ab004605d478c8f1b1de23c547318f831e0905d67af8e6b04363a4c7408e7d02ea3a3210dcee701da1e843e9925b1eb24ac479841aba05a3a4485590b5216e3e0c836416d8a7639cc81e84f9256a08d438f82e9051a121498c871f091613e495a8083204606ac2e48769025e500c0b6821b2c5a1d2c0be90a8835706aca01812f0efe1d2a174c263237e408c95993e70ed210c47fc42d1a06615ec7b3426f89e22e52134c72904d204948114235810608d47a28785025e298a11ac4f91ce64ad42e1903d0caa51fc396820d042e122c11a86db0df64d443a582692046046c0c3423581c639cc81e8057085a195436196071d0e4e0c91641e5820250fa0a7c06100f613ac8cb41418282011c32d93e72d0a1b6c0a7888f0d4209ac21981e50ab620320f2c54d0aea21dc01a88c7090e0524a0c414f8e6607943aa41419f76162c32d96cd0db65a149f38141029d07962c593e72d0a156c0a7c14f1cee09ac447871f238d053e2f0815b25ea46a438f880c82831784233801d005e09ac820871f04dd03ae075852d0bee3acc22a40eb829e0b940408235029e0b940a0845500a6013c04080eb03ca06848b842359eee08d436e95c2829f050422a804f00a61f3c29780eb029e060c163414f8a5e1da40a0845500a6006c3b5814f1392007c02b8aa509261dfca4f819104ca0ba419287010a1a1e143c3804f01d6087416582d10b620e941d482228b6332ec1d243a9a70e540c31242d18f9e0ea4b2d82d120dd0ea660c88f517590b46168828b0c49050613280811ce6267c0a0968b07520b94ae994028753050404082651ce6267c29795e90ed21dac32182a6828339cc13280810282118c5978700828302041328e73133e417c3ee83a9028216c43b487048b6339cc02b872d0d524024068820b2af1050637e87690282159a297c265025e0ba222ac265002e0aa20c9c52f17f6)) (q (ReplayFast.packedGroup 6 0x1edc35695b7170d11de7b084768df71fe437d4845ab6e1eda3fcc84517161fe45a4484596922ca440cd45315811f761e088908f6f1f745c5826716921edc5c487f9a5fa2ca2133c26728f62e323eec2671ec22e323dbc267171a1f7456087b716922ae45c5958b16511f763db86cb16924f4459447b784ce23ec5c642679572233c46987b7170e2ca405d89ff0e7606ec5a483dd0ef6474c3bc826708011ede739843f157219543db8a3f08b62d6481e82770e711ede3db845b16b11ede25c87dd0f6e27e492b86cb207a015c39a828d22ea231a3dbc7dd093240f413b8ab916b2195421f82cb04ca0e545c582f509861bbc59487b70fdf0e8411147dda07a19540cc86c1051a5b4436587b78e6a23543c1d3c508c51ce6a218a0528811c0e2298f0a8df72e343a9873916e517f632a95e9087612dc07380d501ca2cf212fd003074646842fe825f1d4d1a6e13f94768cf31cb432a8395108a267a148c2912645170e22c852b255e166429087ef0a9a53048bc958c84472e942e1867921ca310c2d4839704463a9233cc5c3174a51ec8728c428b871a6c2e1895f1879170e33c85c3188519e633c8c410d36005c59c89410d6202ec2ad969507622b5234dc28b18861a6c61e85c38cf2170c62046798d3630f47b08c43017619e437d8f3b187d1bee0a0828a8cf33d8433c8c428d372e9400b840b167119e68728ba48b8751ec2d4839729ae440461f85c307e21aac84745c38f06088a11ec23d1e5d11f623e8a908b6303b490893028a6b09dc13f8a1f1a11148e4328358894f53249e042dd85ba2b3a1f6c5db20e50eee34d808f2d010d9e524835e869b0d9c99f434bac0219e2174c5b116610b661f692d281432b5c1eb8ae08137028416c878511c617543b584af013653fc160409b8baa0b643c290470ed612bc04d895729fe0b9c37d89ed00e10ad63b9871b0765026e2ea84af056a2ea440c86c70d8a0d2c0d687230dbe01c4a7d85c701360ba216ecbb718010b6625785d501420b6446b834d05b217543b985352c690b6638c85d50b8e4f9438285311e8902862ea83c114de0b74a7f83bb2552129c184830101420b6485694fb0e05129e16e85d507820eec3b992a929fe29bc25382d905fa1fe2253c71b07824aa418294650142078c37f43bb85ba17543c290470fba29bc25380a9014e0eec3db8a80894f29bc28585230e010eee1e08fd70e4e3d3484f42dd94de0f042ea85c3094e0eec51982dd0ee528ce1e0871b2c124b2c1dc8e69014214d451942dd877612ac041909507820c24b3f80a705ba00d21ddca6f0956129c1e0802f00360eec73d8785055d29be2ea8857075d1f762ea83c129fe4c143ee94fa94670f04182830909be0b74811419383262fca453d10b125d161e39f85f10a8616349d8913b299e1ddc3bd81f701fa13a418f89010b0d14862cc88a70a4126c660386ab18010a9614c9322852319541308291054a5b0425a803491d32de401393a316d9009e5bc802727662e2a013c9b111d2257c5c88027076220f24d8d0f30b16416c2ad8b9080cb56e42568a3306ce29bc03247db8bc60f3c05487db060d26b6019801f05510326b5d80c8927f028c18247e58bb64f6a11ac9ad0fca08d462d47e597aa1f9466889ad157e2ab457a47e5957e2bd43f28a7d002e2d9c3a083dd0ef243f4365892f18451f9665e8747157e2bd400b8b6707ba43b43bd82770bce115c49f4235957e2bd411a87e4935b2afc4d689b119aa2f5439d8ae9199e27fc62d83dd07fe450c3bc877b08020c4c27a80fb03f21ac48a94ae9957e56dc57a4abf802e2d9c5ea94510816333a556c23517aa1cf462d83dd25fa334c95e8ac0846b472c11a83d3272a334a552c5db0bba09f2246c50909fe123205bc04908e2205c40d91150f5602dcafc4a9780b6453cace4a8f80b603d48a78a5e8ffb3d2472f87fc95034ccc304463da4ae18f253cc5ab054d298e07d923c94bf00fcace4a5d9dce03b473c4a23a8c22a5a4c0c50b01d1240e2c5849291570bf422a48a99af61dca40ac3e325721b2c89889568ff353ec98247e591f63342317c0a91e2218bc97293210e4a1c5c38e8abf06111f6e4c081ec8dbb06a417086dc8ebf005c5b4473387aa24a2317c1a70aaa2ba22b3c289118d115e1e783090602028c45543eb8a821734a4a4345a72e2e62075c017172e0d140758b11254e30121a2c457068a177c3fc87e51892159c9914345868a322c0758aad07d6346411488f518090fae3fc83eb0bb203ac3f28c4907824c8c17085670fb6034cade456784ee1fe45118d1d002e2e5cab4854f0aa2425222bca23070903ae3f28c4908ae0d1464580eb1a422c6419885671a3a0f0c00b8b972b463b1c1ff82cb07a6523222bc4570c5d1b7648193648c5f18bc65b86dd087e1cca36ec4570dba18bc65b873381d6348468c87e51892288c37b8261102a300a37bc4991065115e00b8b970dee115c66f46f7868a18bc075878b2d311b762b38d1d29c24ce22b3c0eb1a420d143178d190fca3124645936316320cc42b389f90d961b7437b8cb68dbb1f9462480eb0c5e0d143c594d88acf0b2c1a28c8b01d634843f28c4926c62c6432a946c81d71b743998b190ace03ac81e875f1a39159e3998b190c5e34642b38d0d0bda267c68e827f11521b2c362835909323baa4cfceb32bed) (q (ReplayFast.packedGroup 6 0xda44408a0f0dc61a944ce87fb2032289a3fdc1a90bae0f24039807700f601d403c87870d5242cc38d8d9b1b4e352c281845d0d7a040c99746e3802e0ec4477436986d2154600b88ee86d301dc03a85511162415c4e081c906d2599a2a8d4071382283c03d80751356289c7ff899d00ee01e45398465a03625421d8d36112a10da621f807b00ea01e48e88a19288211944ce428b85c223f460196410d89050639185510a9a153c2b889670dc600d208ac9ff022a578c4ff81150ab602ec489814115b625b41d84141a76627fc08a94e50ab602ec4898ad912c60ec4af341158ab602ec489828b022a0f0cb0c814106d20ec456243698282156c05d828b022a0f0cb0c83b112264ecc564414181760a2c08a83691226233c0a087fb160e151c00b873b128211da467d3b302810da61e1961906d1050639d828b12261fec0a0916f1605050605d891302823cec58041158516156c05d8913022a233c56989390761233e08a828b0ab602ec48988cf158a241c1d848cf92261ceca2d8eb8822b0a2c05d8913119e4ecc08a83d50ff63db49ff8b068ff70a2c2ad80bb079e58641d84115822a0a2e2ad8a8305162a34879428b8d621ab41458371276608d2145c7fb0176244c1458c2117a22bc41ea8017079e24fc5b1428b8ff61d34222828b2a0a2f842c9933521ba47e4677428b888a0a2ca8247fb92ae0dc4222874d130254142c993350ff633ba4c0c91315fa54124abc913046a4ecc6608cc30ff62bc249ec3cf0bae115cab688c68f671ac41c4400d869200321b4c369036606a43d9891d9d160ee2489c9ff127a244c4ab8017123a404458f491d927a1cd448e94511ea60f8c23b94bf168d255e5cd9451002e2cca49ec913002e43cc49e82230b2236645d0493da1e64e1c93f8619202211da489c0bb002e247400c82b322861ab4358893d04fe244c4ab814121da2fda4abc62d17f24b5c63f4913923a255c0a093b31225255ea288bfc927b450c35886ad123a11dc474814127662dda159c3c30a9a06cc0d482b3153e3a2a48ec0170e9a247451190f2923b5144b494913a8a22f9a26fc5e31266137c0528532921335dc6b586ef1af924065c98b6f2d72052a460c7cf12791ef67fe885285a70b4c23b46d38102020c06c80db24ed1b4653b8c55045232b230fd1f1061115c601986630ae1173e04085168ae30b7c28b45499802345468491e9188914ce0418a448a2f1b0c90b86c6894b1c043c5448d9ada1dca239c20d130111762bb83b4887b017cb354429891a3ab2204c8e1206d0f96227843c874f2cac09b8a54849b09342999662873710fc09594468713005c28742d3a3aa088a160c5e10c46187c10e858b03de53cc04296b0852b10043ba94550c4507eeb2f86b1052906d62048cd7298906c635880ea828746ec1114115822a2fec3ae8bf503622fe40a1859f035655041cb8bf70e3e44043b4911f1e0d06c608a813917f5050e35581ab17ed045608a895f17e9045608a8bf90d62538a08ac913070a2fd405d81411e762fda045c5f10e7e185437481430a2a4d3c36686d10da6216c935877b2306188c1f28227203206c40458191073606fc0fd81b51ffe15042a48499094a173c41089090f7d022e2f881430a2a185439f934f0da21b4c42d877b2306188c1f2822720321ba436681b10b1a162c93581bb0732022c7ff84c90392126421f8a8f284e108c09589010b1239bc25285411ed620842b885cf134e1efa045c5f10286145430a873f269e1b44369885b0ef6460c31183e5044e406437486cd036206ec1cc808b011e2a5c08a8e6f1ed639d20dac58908521c4a08ac7bd22fa47cc007811505a60e9a0d8c4b903760e6492f932d036a18442818507036206fc2648a8f284e3a5a0d8c1b105823dac7e992a31fa10b067c592a31f0906c62be917d1fa204240d841b58972084c10b81b51eba0174480917d0392003c08a808f1f2506d60dd81bd037e07ec79a88c11d99050ea3c8957037617c45028143275e06d48bf8a1e836b1ba430a85d5095e48c451b81b5087e1174391838f224a145c160891d2a6e317a0a1d3af12ae11cc32d81bb0732185451984af028609543e78389058928ce50291e3146528fea3d8c729467460ca3d8bb4943f49ac5f74a0592ae51e49d980eb0be21cfc502917f24d62fca502d19d249927b68e081bd23a9255e4ab947b073217c439f837d0ef5255e9d99183179d0ab63a482ac8cf31e1c33c494b93b640f24a0c33d0e262bfc956493fa37609dc536830091f717b43be48d7895e2a04892433387ba474c20083331089235636d8ac091a31ceca874291a58a0a4242bc03914b920960fb8a628f8b0f3c49f40f381e64852371c3cf0f8909161e1894a820f09140834361ad9a0d82058c103016100ae017802a8cbf0a2432f4517805e2342287c8e9173101b6371806c895b143c28b428f895a0a3a3d9c0810f651a2e42b882481671984059438f8cb60e3a1c1c68b0705234e1eb8bd8919f4ecc111489199ba40f2447d379087e534c1af44d58dbe1352422c33d27a24b5c8768cb509ea07e49664477912211dc5c689ff108a2e1a03fc07f111d2246a3d84768fdf21fc9e8447788ee2e245948b490f6e224416582e10fdd2246a29969c8df71edc23b8b890ff6088c9f382cb07422ca223bc6fb0ff22e3442284768ff3) (ReplayFast.packedGroup 6 0x3f840728fd9289a3f04377897d129a24d439f89d881cb456c080877f025e431205ec0a300021f3c07280bc820313348d940e581ca2b048ad40e58016030c060807700ea3b447718ee11daa0b54343846e817b01dc05e8fdd02765134063893b1f7d02f605186bf0002039409d80bd0dfa031a072c77f027602f4063c5f113b102f628a80bd233e25542f692e512c902f644992e50bda226a051c07700f245647db80a301ca3ecc06380bd1f6a185c13640c78e56031c09d40e5899a13e41b286c30bae2b9a063d15900ee01e430d81dd1f3902f603b80790eb63eaa051c07700f23edc8ac850501461dfc8ad8fb30efe4564039807700f204ec30d8fa91f3a04040cb8fb91f5a1bc406340a3a2b21cac03b807903ba3e7409d86190b523ed2000c14d00020394415807500f601e478082ff01463c5c2f58ff2814701ec07280750002028c79584570249028e000807500f6039417f882b0f863c5c05181b91d96115c79380bd0af616a4792414d81460bfc00080e508ae01d403d80e7105606e47658f2727de3c5c0a68509051e3c720a6c07b00ea0ada072c45705fe028c000872b00ea053407380e50a0a14041fa8207033e06e4900932b0d7e1ca43a4857103c20dec2e283b0829b0534103428f8b0602f2103c001079e0c120a6c45705fe028c00080750d7a05343a483f103c2596c1bd819f076206e4258414d85fe028c35e872b029a43240cf9201265647620cfc457000201dc03a9408829b115c17f86bd00020f3c03b8075051e178cb0d9409079e4ca4990800100e6081c0cf87ad029a00d2258c5c50ae10a3e22b82ff0146000431a84b7006212c40dc95fd0ae20a3c428896a8b8b02f403a87751e46160c767457180ea3c6478a8ec90b0627342f689c68963115c17f800100ee01d476f8ee30eea0fc476c44578146182221cc3dd12210bfe0009300856f3cac092c7751e4d028e36e80a3000204940d183cf00e601ec03a8079095e18bc94f8f01064a13fc7e382df01d24cb449e41a78be202f2092c4af1055031e063897c8147175c7bd8001079e01dc03a8079114e04940518ed32c363b64063901912c5031e1eb894c8147028c99680d501a600042eb83cf141a053430f88c6817b25841eb89368147000405185c500ea01ec1cb8f0c814701cc00085d71ef6028c0d183cf029a02f406386c30d820b6c2598a0c818f0f3c182865b03c2175c1e7807b00ea0b6c35f8a0d0b8e3cac2838f1d0d0a3ca205ec07b00ea01e431280b51e021aec15b40b58d7a0c12051c1a7079e028c30f80348147069c1c781a300660bfc589409d92864d8446c400181520f3c03b807b00021dfcb4c94bd013a4d8c0518991220e2632051c0a300ee01ec05a89e51fd208d205ac07b00ea251c9aa89a8814701dc25889fa813b0f3c00094bd051e04ea000c07700f210e4000828f04d900061e780bd0872027405184570152264404e80a3079e06ec05a800100e601dc03c914b180615c49b182e10e4a0d441a480c713f6481c1db8faf268e24445178477088a0cac7448f9d254e457c7ab445780e601dc03c914b18060b84392835122b6481c7d983b7145e078c7ce861b1f6d10e605e84390152175c49c845712fa01dc03c86dd0d1924b610c860e88af02a403b80790dba229c4a0892d1f663f2c17e83232c3e115a496c07700f214548d0892c928302a44a0851512c70f5c496494180ee01ec03c8fd31f661af47df8fdd12771bb47ed4939a2b61834b0248a780ee1d6603c892b2036182e00b88bc88cb40644aa44398dba04ee4b5812580ee01e409d40bd88ca1dfc09280bd0346069c21c456792fa06244a64439813a028c1c786c10d8e0b7c85688c6831301dc03c91a0817b0bac0c480bd051f01dc03c894712ca097e8d0893a817b02d405e80bf018201dc4b589e504be088a0c4c12508ca1dfc05181a5071e0982092c12525c6028c2b3828f08ca0494adb82770efe073c0e88439037206243ad8184887302a42b881d103aa027405180730342069445380c703c242c4305843926e22662305c077096326d494589e8887301ec03a84c7088a26ec4d1860b13510a3e232877f013a0bac05a80bd017e0304039807712d6281c14789e504be088c0d088a703c2182c4e6428f92d601dc03c81a902750496991812484db25ac09dd1a1044504960398465013a028c09d81252cfd04ee3bf80310cc202cc25a84b10872451c09d877f0d7a02cc33093bf0b520a3a09dc0e30efe1cac90396d30e9209b409d4125839e075405183cf0e560b7c35f803521d6049439487490eb24b62346d1a1129911960ea872b21f10ec677b8f2d0d1a3c7a1b4c741126902361b4808d0aa211941de83b088cb11941b4878900ee01ec3b9869f0bb227d47f489c088cb1cbc3b789c108ca22041b4878900ee01ec03a90571fd223bc4fa873128bd11961b4807300ee01e449c8941002e23bcad7871708ca255e9a3884c928322c41b488471432005c4779451124d24e688b8368920f27d4431c07700f616e42a389e086d3218c1b4947b119f27d403d90d913c1218e1b487fb80ee01ec4f287f78b7627321b4d47b06d11b8e2eb85d310c508f60f0807500f208f43fb8eef1de61af43428efa847b0784371807500f23c0c35e823c8fef01d434386891e461af477f46e380f601d43fb8ef486d3)))) (q (q (ReplayFast.packedGroup 6 0x43fe42d58002161a15bc00109590a9e0008650854700044dc428f80021e6a139c0010c7509b6000844284bf00048a8423d800247ea103c00122a90786000912883bb000496641db80024c520eac001249d074e0008796802b000400a41c980021e420dcc0010f7d069e00087ba833f0004416419b80021e4a0c4c00122a504ee28582ae818f06f40cd40c3ad3a03aa060cff70c4502fe16580bda07a09dc17a409da37643b45d1408d811a0bc41798df2811b371c1778dc880f708247e3407989fa1c3203bc865271901d65aa937880e704ac3ed400b878606a40d9865506960e5448e400996c2291c0478abc800301d40058001207a09dc03b807327a21b2c93290ed00f5000603b8009000201d4005873b0ea61abc0f086b100e61fbc451407780ea467c004400b801201cc03a800b12320a948cf888880170024887800080130024491800126ee24449d989048013000403a8009018602fc39d90e50ea6162c1ee93d125ae1b2c2f3800b0d0e01dca8083811ce6455c2bd81670f9a207c47a821d0c32180c03c85ab054e18fa03cc001002e1fe2005c00121ca002c00480c3017e030436c883b230246c492383810af6059a03bc0010e761d4c79d86872a020232039c07300ee01e48d0807480e7000403a88f322864b5c2f393d10d960fec05e809d0caa455c4fc8e73069610ec139807310ba50e48e982230dda4ddc2b34073800243942c580731ede231c49882a70b264a6411140bd800201d48a183fb022a3cec35881e1005a159a051c4a911da1b0204ec0170139023600b88d880eb000404689ff002e01d405189192b8e43b2051c00112be023400b89ff00ea028c20589048147028c0008755011a16442c78417046901d603a88d881471cd40004075a07a09dc14c80751109023630588f7011a102c4b8408d800223dc39d808d22de25f203ac07500f20be2046c08d26ee25aa046c001011a16444b0408d8002439447b4001802e000405e808d014604e40d5897d03c21b34063896529ba2582063c001002e02f405185a1018e01dc03a94af235101ee00b88848003031c03d800102763ff444f400180ea01e482c813b002e00040c487bd08ed062605183970276031c0c48a07122204e40ed913928a208d42c5871d26fe54cc4fd41899ffa031a09dcec10145031e00088590002005c429807b109e43b413b827f207a21d205ec001011a01dc03a885f018e22f203dc13b00f602f43fd407bab6e02f4046807700f201ec4b289e903120f0412f4189817a028c3c0872b0ee61f942ec898d26ae26a203dc189033e01dc03d8075038e16dc262821d0bce1434322419f80ee01ec03c8fe90b76069c1e5819f203623220d3c0a30f021cac3b987e50bb2261a0cfc3c1126d062605e800110da01dc03d85bb10d104ee05e800100ee01ec09d910710d904ee7fe80bd011a01dc03d910712c9031e82b8958817b0004046813b0c2a02f442f80c712fa0624539892b011625820c4c0bd011a031c4be84650275031e0468001017a217c09d80c701461cac03b80750efe5a34433895912aa4d5c4b8903d0546415c45e40bd82763ff405e414d85c2452c81585bd07a64af436240bd82760004039807b00ea02f41d78861029a3ffc43d414d800201cc1d78861052221d4051872b00f601d43bf907326aa1b8a063c3cb0782031c7fe80bc818f0234063413b81461cac046813b12d61e042e8907309c2031a09dc0a3000201cc09d83c1075e0a440a6899113f621c403b807b00ea131c0e4843f088a04ac1ec8234829b17449ed413b814600040c4885d04461e042e884e1117201dc03a9057126207240958fb081cb005c37d40bd8002023403b807910ba468442f40a3920e02344c18001110201dc03a81c91ffa04ac50788bb1382415c2a84001800202f445880a3011a260c03a807920b24ddc51340bd817a023436e800101c904962cc887681cb03944fa40bd800202f44a840e58002218a051c0010146249a05ec001002e4d8447740a3800215440008a0f014622c4000936112a2023436e88ce81470004876945104ee40f450c4001811a3b041cb8001017a028c072890b0fae42a40f092fd13e103964a3807700f61fda051c5a1000202f405180e5087201ec1ee93b911fd03961ee890a8147000405e80a313ca4ffc4e640a3814626a49ff89a2814701dc03d8fe9121651bc4e340018146000435280bd078652f4072889f140e562c48840e5a97a0394449901911590396a5e807b00ea01e482c892313320f743a0877b26d223d205ec0a3078625ac05e89650d4a2554a5e901912f902f64a3896a8147028c000807700f601d41f888a7017a223447983dd1f923c5c0e981d523222534198906a817b062445340a380ee1d6400b80a30bce02f445c8369116d02f605183f125c601dc9b088f307ba02f2063c92b26c222f205ec3971f85028e03c80a3017a031c49583f111e60f7482940c7817a028c072873f126a01e406340e583122582063c3f111ee0f8c82940bd817a088c2f88936817b049403b80790749028e00086bd0f9e1afc051912303c2596c81a40a38002028c35f86bd0f9e448c3e7965b0479028e00086bd01460394a26813b017a073c5ae80c6817b1af4a268619018e16a467840a381461af405e4125834e04ea05ec0a3000201dc03a80bd1dbe) (q (ReplayFast.packedGroup 6 0xbfc08a942f1a21042634486831a7638bc6dd855f03ce2102029c12b008e1c5c249818709f604140cb80259ce21b0a009c0131b0e36cc7f78dde802703dc7b287a70fbe20946bf93071b5d000e00280030e561cb439893910191000e002804700f61db439687170e2a1d9c395872f022e13ec24482bf0d46000c0b9817d002634cc7058d871b66377c07a93071c02014c32081091c19004e03d8005022e13ec24482bf000605f40b987170e2a1a8c33f80470eda1cb43b3872b0e5e004c6a08d271a56009402986411a86042699a84d90c3215ec3588cf2804b34ac6978d270ede1d9c395872f1a6e10644a78379004a0ec42c78bbe80a71db43b3832b0432146409d401380f6001408b84fb091211fc15f800302fa05cc02987170e2a1a8c365867f008e09dc07b8f650f421e9c3d4916d0fbe201400982eb027e059c13282fd006a04640c781090bce1cac46e41098eda1d9c395872f0e6204220c7cdc111ce357c0df8da882cf03dc3b783051bf237746c28db10206165498381f5001e37dc3e981e30af637ea09fc2eb008e1db43b787670e561cbc39882cb061a1e7c18283351bd636bc08183fd1bc2078c084c64106be288a009c0f702fa05cc029872d0e561cbc3988b5f05520d3412981bb0b2a37ac6c18daf15d6185451184d9022a4a9c1fc40038e2e1c54351867f0eda1cb43b7872b0e5e1cc46928d6b1ae2359c7d2803f061e1e843d1916d0f5e1f843cf92471ad2094c009832500064db40c786bd141a35d426e8f8d097e01147cf8449017651a4b5c40039ad60bac17e80031f1a1af46ba400580f61db43b78767000a1224b508d451c1e395401f813f11523e843d087a30f5e0e4c8bb916d091a383c0b98d97057e37bc0be8dc501ee4c1c71681f5061e016c39785bb02ce407c0848dab069a074483881bb1ac23bf46fe45bb8af6596c72c8e4926de3f9472d448d9c1e05cc6cb82bf1bde05f46e280f7260e38b418787170e2a19fc3519247001e20fc1c9857b26de396209fc0051a8a383c07b96a1007e122472a807b04ee1cb4398856124721e843d1916d22ba12344d682bf206e37bc33f830f0b62491c00790ed027d12360028d452d4200fc70780f724721e8c3d7807b0e2e0bac246965b1c923e346b082fd0d8d12362448e55047e5a840958d451c1e03dc27d847f091a1f042dd8d97030e15ec72c863124c516ee0bb912d0b763712246c76f2552042484a400580f61db43b787671a8a124c0c088a9000a05ec6cb40059c82045c00282bf1bdd001670780f72bbe1e844438e5922ee042c0028f4f1cb60ddc71641178e2e1c54a8d40b58e5a1cbc21684cb08d101ee246872d0ede1cc469a8e1500ae0b1c1318e212cae121470b848b0bd61a14711807b118a02d203dce1d05d634d46ff80f70e2e1cbc3988e190d8e0bf46aa8039137a15f46c4884300f606ec08b45eb9c2a121470b8dff0e5a1cbc2f588e1085a3864b34881b0c171eac7b245eb9bfe03dc70a84cb0bd64a5470c45b1861e30447d0448d8b621db4396876f0ece1cac39787311bfe34d47118313007e0b1c71082630dda3e9457287a105d620449b68a75121a35542468e1705de13ec2448df51c3a0c842b08cd919c2283405d45b1858e182c39687170e62098c2d8936d05fa1b1c21f915b0b4a124a2d8c32904c6182c21f876d0e5a1dbc3b3872b0e5e1cc430b861b05521af453a80371bfe34d46aa8df5091a0bbc2d884930376162c87983a88c371dbc05a4617857a19fc6ff8d351c2e386401f80208c170b1c194869d0dcd180e8128a468bd738542698d548b8b00fc01e8dcc89b34ef426c45bd8eda1dbc3b38d451b8a358471088430302070c45445bb837a36aa2dbcd4511b635822c8c4450295161e38b95a68aff2d445df945115c115c613f955a8acf4c1c6b745518e5a1cac284453d8e5a1c6c3b7872b1c26387cb0484aa8a1357cc08a962e895732ec08a8992889f175c05484ab089e1372280c49914ad076e1eb893e82231cf4325931b27a24a9c1ee95ed25ae10048e981110dae1b542bf81da85c71b3439e87790de61ddc10282e30dea0c6c10344f78a8a17b44d04333a5fa0cca270d12f297d13365e5943081e303c417983348963292c09b8b1e895b03fc0c444a9853e40f2237c34f29f1119608a843daabe10f20e6c1150399115e2f492271d1e44ea204c9ad0811048654681208887311413f8b3e831f4db453a8002822f045c0c7443da77a1d5221cc393022e550a1bfc37f06bd0e561ca899e84031b5c0ed40e18af225ba011c02305fe080407043f589ee2a2208dc3f1023657a21ecc3c121c653bc8528b7c86e71954b608b1c83bb4f4496b84f507ba0cf41ff840121da32d407d81f903b90bfe1b98c6b17ca0f7400b8b7707fe100407d82fe86e751ec075837313fe33d21b9c01716ee102c5f2420186e608021e5c3c30fe90ec61d88bb1002e102c5a143b18762318c62e816b18c21ac49568bb087630ec47308c5e8763315c0b58c6118ba1aac32583970b5214f4851416b8796318c1d88c5f0e7a4ddc11a816b0ea90f2e1d88c5f0e7a0f2c8ce8ac087974ddc11a85f118ad0ec6016823511aa318c0b59514874b07dc18888250fbe069a1c0d0ed17090da6450891313f90d2e00b8b6f04ee43b45ee4001800210f2199c00106650bfe000884485e3) (ReplayFast.packedGroup 6 0x4c2a040c71706421b0a034c62909fa1db438c925f11ae1822022c3290dcd004e00182c4800b004c6a280030916012c7078dd91f421e8440880f70912390400280450c522b448b28e5b13d637bc19389df08f6040c2de82f31ac101162448e41091638d42108e5909e211d42c18d9702f63882009c717002639546a2800500060114034407b820a39c2034ce0f1bb203dc01e92390f421e8c8bb916d0f5e5a8c6f781b5064e3764707876f04d601a408281031b8a0c246b0905f24b206fc6d54069810211ec7448ff31cb2365c9748daa808b351400280030eda1dbc3b3867f00d21214b508e0f009603dc91c87a30f4e1f843ef965b24e2392400f841f008a22a42b08449097212fc6b08103015a46cc2e08e69060101160188e490eda1cbc398871923ea06ec0228d61119a07446e28dab0b9a27440f98e5925fe08647364069800619fc00284931bb2383c3b782c506f63a6c1808dfd117e444c17684b90b6d014e38b801389f213fc36040059a8a004c00280030592060c7078e2d007a162c3b6876f0ece1cac3978731083237140fb83fd030201a445481bb0eae2522009c0031bb100160018dd91a8a014c720803d0026014c33f87170e2a02cc7078e2d0d4e520c07b8311000a0ca491c807b020a1e8472c88110f8e59a472440b380a6124a03dc205031d014e00980030e561cbc6a28e0f1bb238b472a80f7007a1214b5092390f4e1ea43ef880500a61d840ec82c500f60aec99b8dc513be058a029cdd9007a383c07b92390f5220143d387f10fbe1e8c3d78e2d0eda1dbc3b386150a5602cc02988a90ac2165c13e81bb1eaa49644e78dc51ac2073c6d5405380a618c40b88e590af6365a029c03d1c1e38b43b7876700a502ce6ec803d1c1e38b43b6876f0ece08fc45480b311be014e20c80531b8902ce6ec8e0f0e5a1dbc39783091ac20bcc021869515e1004e001813f1a8a376401e8e2d002618dc6e284890165004e00980031cb238b41028d451bb200f4707831101ee063c720848502c610a40dad0e91bf9063e278823c82cf03dc0768e0511be15e411f8d6a827f004c001813f081a1b9c0b1cd451c1e37647168e591cb603dc01e8311040a13d411e413f8e2e147c757915b0972000c6a28e0f1bb23584084ca43008503c669190e91aa103b607b80ed1aa5004e38b96cd09fa179c0018013009638d46a28e0f1bb238b407b831101e204144ef86310a7e12e491c87a10f4646b440e87af0fc2010c6b0915b1c92108c2248109091239040a7961d094207f489a41098eda1dbc3b38e550ac222a40eb90e302fa1052078ce0f1a8a000c6ec80f70026012c6e292390f5220141628e0f1c5a0ff4188871b0ede4d042d680f11bfa0bac6b083210f9e040c03c83b4816707dc707831101ee390491c823d0f5213cc27588051cb639249a086bd1bf901ee07b872d0e561cbc39881f707fa16b47aa8231076206ec2c9843704fe2d42029c0f70e5a1cac397831103ee0ff47aa8231076203c40dd86150b26014c21b86d10cd64aea029ce251aae3d542d681bb05d64d0a025c5c51a72012c6964013890a000c6a28e0f1bb238b472080f7007a00144ef8631081a48e425c84d30f4635843d78042800b351401e8e0f06221db4396876f0ece1cbc6e281f7000a13ac72488c5085a132c6b0963b02c622a2002cd451c1e03dc11e400380f6000c15f87150e2e015c24286a7016a1c5c30986c0800701ec39687170e2a1c6c3b7872b0e5e0014001812b00a60f4c0848393002602cc0fd8bdb0d4e1a8c87f86e50912045c1da862702d2264c1b8837c81670014009807b0726042402983d3000604ac023872d0e2e1c5438d876f2af6124c27d80b30d461b9408b83b51326045450880ba822f44b4ac381868167124c0599036802701ec08480530006001439687170e2a1cac3988117091205ec0c186a70192323c075813702ce004c9be4117800a124c27d807b0726042402980030256011c13b872d0e561cc408b813f01d6059c87680c882cf1cb439589b0827f0f4c3b687170e2a1c6c3b787670e561a8c65d82b5076a0c948968f77030d045e08b82770e561cbc39882e921da291a08bc3930e561cbc39881bb12920f741744109857e01ea029c07b057e000c002804700f6014c0bd8109022e323c09f90370062458209fce250ac238a208bc17702f61db438b87150ede1a8c896953b022e38047128e291b6e368407b81bd139d045e896876d0e5a1d9c395872f0e6208548b0832b01962d7c28c810305d6063c6a68174821305dc0bd80470eda1cb438b87150ede1d9c395872f1a7234ac69b8d41042a15840da86a3225a0caca9d8d290a3206f40ba405380060014029812b008e377c6f18d2f1b0637847b287a11022042464785611bd612246f28887121a37b41bb8df082131c5c38a813e80a7000c0958005008e1c5c38a81091b1604fc6c3830f1a4e00ec6c5872b00a612246c786891e6603ac2d8825b252104260018005008e01ec396872b0e62045c7008d371c4a3d943d0917722da059c0648c8f0ac238a42448183021258943aa80ea82cf04ac38b87150cfe1a9c351879f091237dc7148187064a403c08284731c55045e001812b000a011c38b8715022e04fe35386a3091253b208bc003000a01ec396872b0e62032464780530912060c2d2810901d6))) (q (ReplayFast.packedGroup 6 0x1bbc28783130e5a1cbc5728fa104fe1eac68f8cd9101e1cd4998900c808b000c02182b90026001433f872d0e623904a4184912cae376401e8fa10f422044b348e490d7a06d2021c0051a8901061848dd9118a00f47d08e492476486a009ce0f000b004c00282bf1bfd004e00980051a66000c704867f1b9228243d487f300a5004e0028d330006382407c867f0ede1cac39786eb1c221a747028491092a13942c58013057e3dcc6e48a09007a1e843d18fcf10221ebc3ce8e07107223142138d5306121af409f8287050a025404886b127321a5a010c181030605ec6b58db31b0e01040e1851515d5004e6ff80058cfe000c00280210dda1bc4728869d1c36000c71d84912d6a1cb43b782bf002600f48ff8fcf0f46390c3d7842d118a3574184804324b212e40dd856b0089008633f800500060084029c6b70d66012e3b380bb10aa0452010c8290c15004e6e982bf1c3500160018d3f0de219fc00290f31a82000c69f86f10e5a1dbc39587310d6e347c41888111a6a0afc69681632b2e121c1848d3b118a59a469e4005808e000c3b687670e561cbc2c5849509024cd49b59163057603a2001c72d0e561cbc001800500d200840098d331a82058c162804b266e351c37696551a3d012e00180510589004e03480050042124c00180131c163724701866d058a012c6e4866d09f61cb43b7872b0e5e596c93884d91c0e007c29585391f3e354c1bd8301015d012e24980470eda1cb438b87670e561cbc99b847f05761364292852b10de1b0430393488027000c16280130006008402580f7000a48e43d487f300d2124c023872d0e2e1d9c395872f00a219fc99b80530dda376c71b866d0d6a136429586c30d8209f431a832104864afa029c67f008e1c5c39787190d6e1acc87382bb0ab602ec29286c1104e18d2028c7170be64c2a01cc6ab0361004e0018021009603dc00292390f521fcc40280691baa38c433680391c8a004c02980790dda395c35e805080f311e41bd8df880a719fc99b86b30dda395a01cc00300d2375400280211c6219b402580f724721e8c3f0849309f63e7c2118d5f0896113408184b90a7e00e4162832100a343a46fc4039808e1db43b380e910de1cb44ef847b00f2181c6e08e291b5250441fe87cb0ac9008603480050006121400980810072350402880211c8901467058dd50e5a1dbc397842d118a132c058963b0612357c022c27d0201008603480391a82382c0018dd5007a3e843d08811090a38f40098005084a00848f6867f008a395a01cc005090a004c040804700a6014405988bf007202d407a8db313be059c70640398ede000c01c8005090a01a47f181bb020602cc45f805100a6004c040804701da00f47d080f10f4e1f7c084816d1c7e22647b18dbb02ee0b220b6c4fd00f2284429f41098376040c0eb8dbb20163d8c713847b1c7d03b607b81bb0206016c2428081008e373c27580f1007635940eb8dad1eca0e943d38dcb0fbe11ec7b18dd6807302cc45f805100a6000c2428013010203b405a81091b9e353c01c80f082131dbc184872d0e5e247c45f80810e561cc401e8fa10f461ebc0788d5905e649640dd88cb04fa0ea46b940f184b2008205ac003002602047028dc9007a09647e740b380a2014c0018005090a004c0408069008e1cb4395872f097214ac26985bf01da07c40598e051b9200f47e793350d561362059c0ed0166373c6a784eb007208f401089bd06260c4433f85791bb6372c1bb8dd6816700f47d087a10f4620743d78043261e3562028c0530006014425c84cb09a6374470381091ab501460298003000a1214009808100d2011c396872f0166040c7f188c500a206ec71c8dd11c0e11a401e8fa1083e1e843d388110fbe47b472584ff0a7e03a430a824703e24bfc6de40b38e5a1cbc48f80530006121400980810ede1cac39883090166232c13e80b501e237246a98d6b06d600242b883a881e34344001876f0612004c38a816d1a9e03c4967837a82db0014001827d00d21cac397873106d60024164810111f235940bb823f07520d1409b8dad0b1a0cc411941018e5a1c54395872f0e6243a417983a9256e4b3c6b440b58ede0c24395872f0e6237447038d5b1aea0bcc1d440b381da06ec0588dd11c0e356c8ff91e724b102c63b6872d0ede1cbc21680b52c7602c2029c003002602043b6872d0ede1cbc0298d3d085a231426580b52c7602cc058d4f51f3207ba040c3290101014e05880051a6601a42428053008e1db43b3810102063f8c889853f01d206ec1758615048e34ac320822f043234da080c0b1117e121469d80031a5a34cc0098d23016606ec92c87b123260964b3440b39a5a34cc69182f30ede0c24396872f123e1cac39888cb04fa0ea469240b1890a34ec21284eb000634b469984b909a6348c251804280d3000c38b87150e361dbc38c84890916012c00980690166011433f80b106021af408041639a5a19b469c40b18912004c03480b3008a19fc001848b00961c5c38a871b0e3202c49678101a7be04042d285508203350c71f8e0d0042391a058c01301660ca427f86cb0b16001402380030eda1dbc2a58163027e040c058915b020203a431b801f009a068c1c84163a1e61cac38d876f159e3e241e983b302d904fe0468d531a9e0bb46a840b38912004c38a87170d42) (q (ReplayFast.packedGroup 6 0x1054a548215020a149c03d83608053387c6c48005005215ec2c18e1d0912385a014c021000a00043b380290b16149c0c6818b0a7614b446f8d551dce1e848bb92e91b3e04bc8524029800a008470e84890916385c9448e14804300146a180211a4e00a46a0857b047e3494000872d0e561cbc29b84d91a6a05f46958619022a33ca01ed43515d500a66a180211a4e080c0028489091634ec69c858309e211c440b91152bf2225c69240219a6a350c002876d0ece1cbc0bd817702e6350469586411a4a186411f82350af2158469d84851a710016b568000800707e486540018e561cbc39880030002010402d96b5008a010c90187a10042060c0bb8029065a0014025803d00a2288c19983f880a339346c98e5309ce080c0cf403d8042001401e404b8e5e0454396843c807b08342c38610800b00a4021802102ee060c0be8393008a010400280030e5a1d9c397873110aa52ac2f3804b007a02ec96b83a717ad012eb5a8d671212358c9b78566807b00040228003000a01040218021043a060c0bb80290c2a00f437896b524061e9c3f88e550b2e1d9c0018855008601a40008045000a0104010821d02ee00a401e86f10ac20014b278674807b5ad46f48d91260e1002014c0430042060c0be839300061d9c395872f0e620ec40148d771c9a014401e894910aa3202014c0430726011400080050de2593c396872b0e62450c6438d4916a1008600282c50042010c1c9800300961cbc02280010e5a09dc03c802907fa014c01d81cc80a7000c0008045008601e41c9804b0e56008413b80290e5a1cbc1c383310e5e1cb4395873106be2af45b78477263e08a4480814b278e291a014c72b0e6200a45a893e3177d00a6397872d022a017a010c0430726000c025804500820004002872d0e5e0084014811500a6017e4cd90f280a701e41fe805300771bb41f9402980f209dc01d872b2d6a1cb401482eb00be023404090ed18010236095872f0e5a1cac3988b6f08ee01441148603120102069b88d490de237a487685b080f35afc6df405fa4061ea4402872b0e5e1cc41d88b51066a04dc062830f086236ba014c72b0e6200a42bf82770e561cc41989567157900a6396872b0051014e397872d0399012e3b687672485011600180450e561cb4603804b17fd0116002964f0e561cc4876850e8087001416340419a6a010c69280410006060424b404380a6011402140538082000c24b4045830634d2021c12b0086010469c8001000a34bc187805f000634fc69582731a86011425c84bb098234f46918083000a000c3b6876f058a0b1c24b849102f610cc949904902524254a2c40458086000c69f80051a5e017c000830f1a5609cc6a18041058e125c1c9817b1a4e07d41368d4726de34dc4a783791779010e0008003008634fa020c0031a7e000402080438de23512020c0010042015c0208d2300860014697830f000634fc07f872d0e5e0cdc3ff88070f5e203c022828900a612e425e891f204634f2029c76f0082000c69f800101fe0084691805700860014697830f066e1ffc3d78807101e0114182903f208a138c6a386bd1a79011639587310a1e1cb43978ae315f22c6c25c809727521472021c72d05d60bbc22a8d308083351402080031a7e231469e84e3004200040028d2f061e03fc396872f0de240fc19b84b9100223848c9842b1a761a24b344041918a008402b872d0e620bac5334021800a0b12000c001000634cc0028ddf1c125ad46ff818102e605f47058d871b664c1c0fa83ff0f6900060018e091a6600146ef96b5000201146a98d6b24061e9c3ef87a30f5e010c03c80bb007a010470580211bfd01166a992030f461ebc8d6876d0e5a1dbc39781bb03da210c741885701e60bac70184b91c0e10b445f864d11c2383404684e703aa417c70040439ad6000c7048d33000a377cb5a87670e5e010c42a80450469010e0008d531ad6000c69996b524061e848bb872d0e5e010c05d8a7f17ae070c6d98dff030605dc1c98e0b1b0e0ec480792d6808700046a980031c1234ccb5a92030f4e1fc43d187af0e5a1cac397873116de338466d8bdd01021454a288836800335ac0018e091a6600146ef96b524061e9c3f887a10e561cbc398804300a60d141748079150a37fc1c989490102144c89983db0001020639782350b2e020203cc0031a6600146ef80790e5e1cc439582e92d6a480c3d387df0eda1d9c6ff839312920ffc98383db1b0e10140bd8177045a191c09b84768103169470540798e561cc439780031a6600146ef96b500a2382c6ff817b0726361c4a4930707fd01a6396872b0e5e556c66d40538086000c7048d33000a377cb5a876710aa107439581bb24061e9c3ef804519022fec1ff83db045a1012022cdff037600ec90187a322ba01146c39307021604f40288e0b030636cc1ff967280a3163411f404582f605dc705861d1b65010e001872d0ece1cac397804310aa045426c90f2808734cc00196b524061e848b680051bbe1cb405d9143058a013c02086af0f3e22ac6f940418e5a1cac39787310a1e336409b8aa6807b163c11f40139c1e37641768dfc800b01440028d450006010c00980050cfe1dbc727803d1cb61a7472084911c420afc0204043802600140018043008a1a747278e5b007b00f46ec82bf1c4100f601e872b0e62) (ReplayFast.packedGroup 6 0x4c241ad90f3043a04ac2c5813280430f5c90483f280271abc3f688352a01000e3a68993000643ca007c7350ef246ec86e92d709ea095c18c40059326450c3a690f3000600ec1ff8b4b18d2204c5dc40038a1e33dc5ff846d06e9000638d80210ede00a41da8001000a14dc00184fd0ece498c20c8013001e34da014c0030002001429b876702761bfa010c0012d5a000c1098028801f000429b800309fa003c2f3871b0ede1d9c7a28609053a498c1578217042616ac20c80131c4e362c6db8da10042409c7148d6f030214f2010c72f0e5a1cac398857d047e1364511811523aa15a2009c72d0e5612aa007c00f1a66000c28380010dd21db43b387050dfe4ddc29d803d0086349c69b80451a5e0b1c1d588011e9234ac1068fc702fa0084698400f8006141c00086e90eda1d9c02080050a7614dc24286ff0086003c7128e031b1a5a8407b8047260e480c6f187a90652201487b8f491b71003e02080050026361c3b680030a0e000429d85370ece1bfc0218e01007e01bc3d0917722da01146ef8f4f001e07fa022c0010ece119c37f4013807e1db400185070002001429d85370ece1bfc02180f7002648e2021c32b1259004e3d4880501ee00142448043008a00043748013066d011600087670dfe0c4418687d11bed004e00087670dfe0ca429d80030a0e0bac02280e9215a01f40238013057e0652022c0030e361dbcb0488c08087201400087670dfe14ec00186e9008637bc6f080471e9201146d74043807e0004374964300021d9c37f86db00850116106807080870bac000852d0e5a1cbc39884090589010600096ad007b000c10b802980021d9c29b87c880433a8469240038052008402d800500021ba43b3853b0006122424586ff007a38347198e3f007e10847d287a10f461ea48bb88050db601046ca8181030635e46e1810b10823d2403581c91c561d1c2c08253068e0cac15e825d1bd9010670680411c563d240bc8dc2807b1d9c37f848b09121ba40bd81810306010c07b803d1eca011c3d387a9100a1b6c0228d8f1ae636ec7a48e270656500c10880c71b4901167b291ad0f4203dc02d84f104de221c6c18d7f03f24a341bd8d84807b1db43b787671c8238d46cb803d1151010e7018e051b0e35ac01ec4f10b0602da001c0010ece1bfc00080050006010c29b872f0e561cb426c8767007a14b401480210eda1dbc2498393022a0114a1595f31c1a38fc72c8e2b1c8e03dc1888cbb09d659b415a8ded0db60dea022c001000a1c6400184930a5a22fc396872f123e149c3b687670b921a2c02a812f022d010e01e80030042016c7298e0b1c5238f407b8311040a13c40cf87a11ec900f6001958300061cbc00080050a6e149c29d80210ece1cac39880431caa288c3b086ff1c8239647078041032e03dc6cb8dc5110e18643ec803d0469010e00180050002149c29d80210ece011c37f80cb032e0caca018211008a364c7298dc11c7a010c90240458006124c00080050a5a1db4396872f123e14dc286876f0e561cc40908187119653dc0f54043910e1e82001c021000a00043b384850dfe000c021832b008a3634b508e331c0638c410180470af603dca0187d30422044c6d140458a5a14dc396872b0e5e011472a8e591b2e1364090857b088a5212022c7670dfe0cac38c85270a5a14dc29d876d008e065ca0181f10422172431a80451c1a361c7058db31b3a381c2bd86192db90116296876d0e32172431a803f0ece1bfc36d80451ca6391427682a308ce37aa022c72f0a6e14b43b6872d0e561cc426c8a230242111433381152c4a2f741f5931a8087000c0028485000214b429b80210e5a1cac3978043008a362c712804b1c51011600180010ece001437f8485004201146c68e0301ee4c1c2338de2808b00040028021090a010c102852d0a6e016c396872b0e5e00fc0228e551c1e136409080f70622111491c82350f4217d40cf40458002001401084850006010c29685370e5a1cac39780451b0e382c025c57b09b20484222811519890116010803f000200142428043040a1d9c38c86ff0a5a14dc374876d0e5a1cbc39880f706223a8c11e82eb09da1b6c204965b1ba2171c336962e80871cbc29b852d0dd21cb43958e0d1ca638cc715831109b200fc751833912260e346cc83f8800700043b380050dfe121429d802900421ba402080031c1a38cc7158fa50f5220147a481771b85010693e80ca800700043748005004200a429d85370ece1bfc001804102ee36da020c0010dd2001401080290a7614dc3b386ff0006010401080010ece1bfc014804302ee36ca021c03f040a03dc188823d09da1b6c0bb965b1b79010624281771b71000e24280f500065a8470180470196480c71296650f51000e0018e0b1caa011c7d280cb0f52599471440038eda1dbc3b3872f0e62186452f89d1046a11dc3d381370fbe000c0b98d6b07fa22a46b78047019500a6010800500021ba43b380291bfe387c0208db50a7614dc29680431c3a186402284851c2a1bfc7108a5f008e1ea406588051e92384a022c73108ee1cbc11a8e1d1c3e1cb43958e170af21364090823f28f9010e29d8dff00b61ba43b384890dfe388470b804709e2032c1788e1280830004002802900820824082876d0ede1d9c29b852704a205c4a73812f1ccd010638b876f0ece))))) (q (q (q (ReplayFast.packedGroup 6 0x744fb805f05ce0194785846307a633ac39f82cb008a343c58680bd0ef60cc4af9920f18f1019600e804500be0b9c68789f7007e03ac366873d0f0639ca02fc655033210ec28b4045807e010632a8394803b0114000801d1a1e00fc2f190c700be30ec63c83d7007e010458689290149010602f80411875017e01f8eb31a1256cc039401d803a01167598d08803b005c5c28045161a14d4af88045161a00743748039007e178c4fb83c30cb601b402f81070aee16bc0d0809508de117405c872707c9017e03486e913ee00fc63c878b06620ffc295809307a6294c1e54045807e0f3c0548305008a0b8461d4045802e2e1401f8ceb17e6460c8bf87331a0a5984a31401d93ee00fc00e805f00c64b8413b850d0de6015c16d89af025601944cb8b84803b007461d8045003a30ec01f831d002e01ac5c2401d803a025a052c0171709025e01f806300e701cc5864095878608dc9e6407397e6005ca288b8480af1b2c36680c2803b00fc1e185e300e6007400d85f72ada02944e480570a1a08ac0d084dd0de640c436586cd05ca030a039c03f078619944fb806f08aa28841e58e8b07a60ee40d292070d961de43a08bf280df56cc01f406b80e64752034c001254a00fe034806b00de02545f98d0f066600fa035cec100d5025600b806b00d23b045c2406fa6ee01aa01fc03f00d601a47608c7880d3025401f806f00d202362058bb480d301bc04a808d012e02c4528806917a502c61998094812f01ac037937700b602560358017007e2d1c05d8b7f26ee2e0c59383dd279648745c09647156d02469c8827c80f73d845f8406b80d63d8403d40818222077203dc06b007e01ec6388c7900de00fc00b8b4714d64ea44af816a80f7005c03d8d0508ee2a4c040808d92be01ba040c2352742338a03dc07b17e651bc675407b80de257c39a807b0102463c53d4081a752505c899407b802e28f411488f5164d01be01f803d01762fb2035c06b00de01ec61c803f18ee4e2454c407b807e01ac03d806f181e29ac0458c6480f701bc035801700f628f459b808b16e101ee037806b007e01ec530808115360fc41eb83f50c120e5c846408180d601bc03d8a6107ae50bc543407b84520ccc9c38ba280df005c23b803f00d6088c63890fd152501ae035807b1a0600fc6388017066611da035c06b00f601bc01f8017010250e45a34081807e0cf4a1c8c77271e0ec40d58c7528f2319203dc06b17d6005c593803f176a2fc4899947107a62b1c81580798676148a037c03f002e01ac03c8bf11a1e01bc4744079807e005c03c8b4718f201bc5da407980f20f7403d91331a0901ee01f8017007a50e4205847680f32fac5f9947101762b1c1528bec80df102c01e406b94a2005c51e803f14d60ccc54c4069a71a2d54a1a405580020fb2022cb0d0083005c8088b84807f005ca3d803f170a2fcc0208d09296e00fca3d804519d62fcc3a080551536256c68295f328f2022c3bb80eb10fe30ea02fc017170a25dc5864045807e51ec00b805f17090106a3d803f0082329400b8b8517e62a6c5908ccd026e0cf484c835c808300fca3d8041161a2a6c00b8b8500aa01a4682839317e6145419e9055087e0114666859f0cfa0d5cb544069a8f600fc54d8017170a2fcc19e839304ea3334022c137059a0d72020c393052500fe020803f008a0a6413e40459d6600fa020c055008a00fc00b91431ce640f432a843f08b6114c13b85170596010417a90ed0de228f482a8b56808b005c0228ab7158e28ac9cd8af2808b257c01fc0bb002e2dfc5f68a95067a01ac9c78cc9007e0114034403f802e00fc5bf406b802e2dfc54a806b19924ea4b2e8cfe80d7256c034cce5276633fa02ad47b00aa126c68780bb1a0d017e54d8bf32736333202ac05500be51ec5f98a9b00d2333409b833d2b8e0d72034c9f70709017e02a8eb300b6257c00093772b6e09f42f286a9110617f202dc40b17e1015600b947b164e2e0c5c2801716e2005c9bb93f108ed014e7b08ce880a31de49a7816880971cfc2bd877a808b170c207404194a22b1ca218bc4807b02ec020827d04ee00f400b90ed1695010600b80bb007a31a4150803d017631a483a83b112e6166c9da80410ed6010c4c987b927fe31ca021c663005e0b9c1a7846f04aa5032020c03d017631a483a83b1008232143cc804307821482021c03d01762d2c60983d11326450c17580128083176c01e80bb18d22d2c83a83b112e614c43c292a7025658f42cd824d2cc622ec3918fe726d601c4360850324d900fea1d827c807b1cec3a99425017600f400b803f0dd229045c792b30f0a50e4020403fa3a643941ee803b0176005c1ee874d0a1e0cf41ba8cf6807b00f400b93cb0e761d349bb850f0ea60f7497d86872a0100f633f83dd0e7602ec956803d002e2904a2b86870ef100f601e827d04ee00fc47a404181ca344a01fc01721da476a01ed0e5007a005ca1c8477273608d201ec58b08b2051c81b402995962ee419883c30052005c595803d07a60ed41db833b05964c241ad891705ed00f65dc921d159500a65658029002e2caa014d14303522fb40c883c303760cc43748735122a246c1ff930921e60f4c1f083df043a162c01482cb05ce0bdc04280ef007a2f6c2c9854521de0a9a01ec5e110ee056c0f7402987660edc19d83510342) (ReplayFast.packedGroup 6 0x2dc5c9409b80a2026c04e80b7816e02fe9538c00816f004405f409d87320fec0088aa9142e345421b809d07c20f7c67c8017172617c439f85ab2762188c3bb858b09b213a420291a9025a03fc09581a72daa071204ec0111a2a44cc554409b988a0044554801721fa2e4a008ccf900a6321c39f809b013a311407283c30352286c3bd85e726ca447439383b5064643341238010813b1cfc0298c8707ae1dec30085ff00a6321c1eb86150e7e06ec50b840107fe1de407d8313054d026e67c8053190e345407291ce80a7300404d805311c62054622409b87921e2405b85ef00a7014c1e485d71436345407b8c45035206cc23782410c86018e026803480a7018c00b805280c70f242eb8a1b0152026c22780630c3e0f3204dc09b0482409409580f280c7026c622809d1436104476b82cb00c60644078901b172503c6227815880c702a41e4861f00c608dc2eb80f91436272484f90b8813706a4120914080a72e4c659810100a603c46224053848203e468a809b1a3e0f242eb839308260f4c8e08053032202144a285cc820303e468a8cb30136347c28a854d19f21364a67409b83761e1c04d40f98f1209245e340f79802460c67c40cf819e46ea07ac5ed2a8a52fa079cb9323aa3112078ca1b01df06a42eb82e10dba5b24ad689d30aed03961ee8c00817f2aa409581371176336a04dc743017d014600b8b92805b00b40728c6d00a23aec6334051805a03946368bb30e8203b456086cb00a21ddc04d94de81db00b40728c6d0efe03b463380ef15b2235417f8ac117661b2c3a280510eee0f0417084cd29bd03be5d980df18d2005ca288b4481db3b0401640e5805a037c63480ed0d560392076c02d002e2d1406f8c6912ba25dc17180e59cc20bfa016cc6f01be31a4016914281bf005c5a2840b176500b635886ad022a31b401682fe8003000487c40cb80021a7a063c00111850316000878e818700041f740bf80024b4205ec001287902e60008406816f000443340b580024c9a059c00113dd02c600091888157000434940a5800251aa04ec00121f5025e0009610812b0004ab0409380024a92046c0010ee501ce039859d20ce1c7c3b1839700e501ee16e827f0cd2488c5824073946a1164a9c923702aa01cc05584990bbe167c2b685412462007459085090b6501ce2ef84592c7206dc51a923108b2196428485df0b3e15b43918541003a0b7cab186c680df55ac23b40698baa0072033d1610bf1012e8f082ed27d100a600083c3005246245ff403fa58a0ebc148401d803a51ec01f804b18ca01a4638934f003a3d840258c770d961b3463a93c9055900fe00b801d28f6019c0258b47003a16a40258c650e7e2ed401f83970fae2e7463a8c592785019e0258a3f0039012e00b804a80a707acb0683048097012c59380170096014c5c180672b162ada033c0170096019c59b805317060bac3a092fd1d71019e01f83cf07f601bc02d872528a6412a02dc2e128ca048c09a832b06c9014e40c801c8097012c04080528097007403d805b17d600740338bef0356012c5e9406780b62fac86185f117bd016e00e8397007e169c4ea8ebb0fae179c5f890c317dd014e029801d00b61d745f6405b807e014c00e805b066643b496b82772c5e40e4316405ba7e61c9c2d085e10f025a5c121806713aa200c532405380b60ccc00e805b00e651bc029407380d200747b083331a0501a6760801c80b700747608bd317d6012e16a8bde80770f5c4c5401d807600fc02d806905d6010400e937719fd007601f803b003a012c03482eb0082016c63995bf17d901a6000805b003a012c01d803f00d24c9c0398c7317da33fc1ee809480e756dc034c05b007600fc0208b0880b7000401d801d007e0454993805b1e7600b4585405b807e00ec00e81151e6e016c0168f3b1701016e8088001003a00ec01f81151e6e58445d19451166d00ee00e805b0076341c79d805b00962fc463b801703ba2e0a02dc073003a00ec3588bed002e2dfc025833318e500ee00b804b007602345a3403b80b62fc481e8277003a016c03495b70e6a1d4c8dd803b174501a600b8b2680b7005c02d840b1705016e1ee95b7002e102c90e8ab68097024c02d8bed00b601a40498c35002e2dfc00e873507c623443aa804b19c90256a178ce4812727fc00e4069803a016c87989ff007e162c0348cff0b263da4664405b802e016c00e803f108e11dc4af8b652aaa2dc202dc05b207a09dc04e405b80b656dc01d8073a286007201dd2c5003a00fc739903d295a09dc759846300be0f4c165803b08160bd4563405b807e56dc33c805a808b195481e8eb1129639cc146863c803b0114684809500e619b413b8093012e343c01f83cf0612021400e8ca509921434445870118f21b2c9e88bf280e70114684801d194a00fc039809504ee024c04b8d0f007e0f3c0228d090612021400e8ca509923c1c2868a3b01d5025e00b8b85012e31e41998bf2812f571c04acbf3002e0e02049c017170a007465280451a1200fc586827f06b21c3c3398073887e1114a708ccc80d709fc8e440698f1209247628edd05b248aa032c43f05550116adb8065187600fc034884718f22c340228d0f0662007403595b101d501ae32a8703017e145a034c0451a1e019400e8ca51a0a40f44ed849901be20ca032c03f0786)) (q (ReplayFast.packedGroup 6 0x4c20b801704fa09dc0149143003a099c0138abb16b6290497386ed06a500a6001807304fa527c2e990472c62098c9c040139ed2000a002c4170006257c0018005001e005c00990150f6e088c67693ff003a167c9334013800601cc00780170726566413e95cf04ee4ecc05b40058006220c03983931e8209f414482972c622dac930823b145a092a001c0032b6e000c00983cf005211949bb85dd04864a042d28045052e010400280ef00b609141458e8b137e141495a93b6808b000c232937700524c8c002c017001e0012020c315015100a6009804103b209dc8dd802880270244009402980060e4c120841307a62dac955965d001e076414b8029044650bc61740298482091420d89568027004c001965d001e56dc9ec4013801e000cadb82eb00823174014937719b22f5c1ee914321da004c13b9323184900a600195b7001e317411a800f000656dcadf8bd68007000c0148003207a09dc02090e117c2000c7398045207a4b1422980b4808b450c001806326ee0104022840b2d050116001903d04ee19540318041002e3acc022806700be0b2c058888f05ea102c19884b0816340f413b840b271a28a2033c067008a000c25494ad2a3a018c02092970bce40f413b8735271a4e8c3bd80df07ba293a033c045000640f413b8041002e03c2022c0031d6639cc962806326ee0114062810b0bce1cd49d1877b2416037a031c003258a19549bb8041005240f47598e7304ee10fc5618bc10e7246ec5268b9f018a0112014c40b0081000e007800315ee018c62e8bd7007a0f7401485dd21e6162c033921d19b1019e32e80b080c7105c014c003001e4f62001c465082e024423285dd00060f0c0079281008200a4121824500c600742a290e526b200861ee873503ba1de434092ac8007019c2328091001e22740018ba717fe2ee4010914280070244232889d001e019c00b80032796003c02081dd26b24392033c4650bde024200dc24107260614509958f0036019a048c09121e5026e2d2950a81230104007858f01f60104048800f0e9a1364020852b2cde4de2020c1092b6e005c069847701363acc13e82770caa39cc21f93eb0081034e04d8eb304fa09dc9628655002e4ddc4748e73087e20242298041274602d406980f70a2e0b2c00b80ed28da2ad207bc0170ba250a42f380ed25ae2c92069c735002e1d4c739843f11d2276c07b849909861bac0b483f28137005c069809b08ee4ecc5b1409b802e026c47481092b6e034c559884707620cc48e98b22808b211c96295b70089034e0698107021256dc04d92c5108e0444022ce73101201140d28351078608e48ee41119d660422069c1070212042c32a81110d9657948ab92e50a5e042496295e50caa4b9481e954313f212a4adb8e73018a48b406980af04864a6a088c1092a1a042e25494ad118d0426007875f002e003c828409b913a2254007809b0ebe041e00b93eb08ed026eadb809a81f72a2c09b8cbe81e343b48dd83668177294c32b83ca8167176c05940b7a1da2dd204dc6551d62026a05ac24f0b4a10e2054c52b02fe02a447292e0815302a4183400f801e02d42a6854f0e46156c05b80bb0b9e050205ac0fb016e156c078827d079e003c2ba80b505be0c0207dc0b70ab603c4367827c81e309dc07880472d9a192433840f1816e0a2414b800f017602d60928114801f156c05b82eb0cca1d344ff8115017602d436980fb22861ac435680f1183a2f34629865b0b4a003c60d80ef0516412c31a92570925003e1ee800e81f7156c4ff80b70176045407d828b016a1b4c07783cf00b61c949a392b50c6a1cd4481875481f703ec083890f017602dc08a80b501e21cd48ea87370aba1d52083c0bb016e045405a89ff0cca0ec48a186ad01e207745ed40fb817602dc08a80b501f62e7c9f08c2881f7111479d8925017602dc08a80b513fe1ac40788c1703ba2eaa054c0a90a5644349d386bd264103ce5109094817f171c00e40b793fe02fc07d80f3209a09fc05b846d06b104064e2801c81e703ec07940bf81f603cc8a186b1017e2b3207dc0bb113a045207bcab11682494459a40f3a28603c63a687b281cb0c4c0c440bf8102514456f40b7817602dc1e180bf022a17741d880b1002e1d3439a80e501e245bc28740f18cca5a5413f90ed17b503965598081158502fe41e8114816f02ec05b80bf154a045205fc3c3002e1d3408a824322861ac4058850f0b4a50cc09595ab030d018e1e181a9036611bc03140b78ab6199400b8277078615643a68ae32d661ac408a85dd0162090cac9850f2d160d7c0958f80813740f4962800b023501065a98a390e722aca005c00b0081014e05d803d177101461e983cb132500460088c45180245fc04d8051190e014c83d40519552014405b8cdb026e02fa05bcaa90022311405b9083003902de55480e5162a02dc04d8c870fce14342cd8011236e506c21f84cb20aa32ca072c0b70136597464340b7816e00442a440b799f234540088c4500a20cfc8c182d519b6174c2a6859f2afd004667c80b70a8e004205bc0b70023004400e40b799f217ec04d8c870e7e0ef42d987770ef6126436583d3226a06441da87250d81026e04d8cf920f61cfc072877a813b10fcb144011802e00445548b93013a02dc66d8137070d02de2cf8b93235204ac05f409d802e) (q (ReplayFast.packedGroup 6 0x91e28786cb0d9a03ac11c8f90838b00f423b82290496093c0e2812b1ff6021412385ed23564a2c2da858b0f1a042a123c47700d208e405f84db048e4242127c03d08ee00fc02294a7027d092e01e84770452064412585ed049b4b5c088424b8202092623b816714464ec2123c029144508fe2d58556803b172400e423d8b96007211dc5cd003908e6257801c846712cc00e41ad835a0072118c4b5003908be302801c835306a400e422d8aa6007210dc5550039084e2eb801c8413174c00e42078f0e5aba102c3bd08b907be7b081ee83a30f0c109418f888e0ada0c6c2eb03a1032e1e08b7c81870f0429440a58cc20f9201fc03f0a1e029436580c300aa48fa061c03f0a1e1a3c08b81150412059c08a803f0a1e1a3c08b83d727fe007401f850f018602943659606814b00fc287868f045900fe052821b031e00fc08a8231031e086c052803f022a08bc1e380cb04090296adb801105d6063407580390e7a192c3668ec30d22430c8a480a50de9063e10d818f040e0ebc08a92b9022108c602b82cb07420442117c11707ae1de439f8166843708bc00e821b0d9a03ac7c884992802059a117c6cb0435081e36586cd249a03aa102c0ab08ed029618d8205014a081a01fc87f078200fc065822d814a045a10dc01d29ba059a0d7d3ff02cd061628a813e81df098447e865b07a64e54075407f8dd203aca8c807e81574d3c0b340a5a7a2044201fd32305c21ba436980ef014a527c01f872504360e3a01fc6e907821b4c07780a52d1a1e2ca4f854d0ba600fc170904b04c24d1c25a9221060a25d48108e8b01a209c408180b9223602ac0d7816f279e0612052c22d0dd21b4c01f82e10782412c13084b511c256f4182809904e2040c74580a50d321242116c6e90da60b843928661223606bc84a422b802e00f210dc1af223508667c880ea842f076c029421580aa4d32108c11b0452037a070c0e1042a08447c342158d0a086a070c0e11f0e15ec85f421185a215ec34390bc83a744540e941b7867e0cf4048414da7ce03aa03ec13f04fe050202ac05500e61a3c09a95a5260201f450080ef051612dcad2801f0a9e10b49ae80ac80ab0b841e0830104220b8402a83d3029a4b141b9414d80220f0495493e701d61cf432582770ce61dec3bc81b70bce1b2c917904b003a1c94330814d28524252109c35114b1084699183c125520b84510868f0ea20f0429683b92c821c0205ec235076244cc00740558422025c1e08785017a135402a943112a61c12108c78500aa0b84439420da39e05b2104c47704074ebc0b341ff810202449d780b683f709fc1af839b239107e611484a683eb0f743a0931b03ba0cf41c187788007000caa840118006004203dc00300f5015e001805683e3000c31541ef80060d2a0c9c003032507b6001844283cf000c2b141e580060fe2004c0030011078e00195e083b3000c36841d780060b720eac00308f9074600183ba8143000c05041cf80060ea20e6c003068903ae00180ea8393000c54e41c38006565a0dfc003272d06f600196b88377000c2b441b780060e320dac0030e8506ce00187e28363000c4a441a3800632ea0ccc0032bb1065e001949a832b000ca59418f800623c20c6c00311d5062e001887c8307000c45741818006282a0bfc00313b905f60018a2482f7000c4bf4179800633120bbc00319f905c60018be882db000c619416b800633ca0b3c00316f5058e0018c1882b3000c6404155800632320a5c003192d051e0018bce8283000c577413f80062d8209ec003194104ee0018c548267000c65c412f800632b2094c00314ed04960018aa28247000c557411b800628c208bc00316a104560018b3e8223000c598410b80062dba084c0030d6d041e0018bbe81f7000c5ee40f780062bea078c003163503b60018b0e81bf000c57040d3800622ca062c0031a3502de0018bfa816b000c60f40b180062b5a054c003189502460018bac80cf000c615406380062b3a02fc003180d016e0018a7080a7000c534405180062c12022c003157900f60018a468043000c54840138006296a007c003150900166708003800a4ddc001400580420014007801300b5000e009800300e6008413e8277008a0014007803d00a629545ff8acb28e62f22022c0050042011413e8299001e014402dc03d2b9d0146010804504fa0a5c144800326ee17643699630808b01cc0014041a7160072014c54d003900860018021004f0f3cb0c8adc8043000c03980130042009c002800f0052011c4b988a5132a28541b483310df100a60148f6d000500a600180050026003c013955d2286471ca70874f2c5e153c23080510ef500860028013001e009c00b8029008200740108477169617b439a94bb0ef500860098005001e009c01082d68083001400c82b300050086009800f004e000c2f0804117ea52842a080208083003c00990f3276636645f14029800a004c00780270052088c60989931bcd00a60098027000a00a400782d70dd2004c013914307ae1cd400780172376379c1f9886b25925932014c00f000a005c59d8477169652c48794027907a000a002c0050027257c00140058936000c7b48013000601cc13e8297051200141de839326024aa40f289d716d63d0a009c00f0026000c039827d04ee105c01390ed2b9d009e0018073001e) (ReplayFast.packedGroup 6 0xf0c07b945d06761c2c55583b48107024c036800d003a01040c880830f16002c00880af017203dca2e85ed2ae102e6052801c815f03b411a827f0a8a47242dc843f093214b44994083832200740418235014b06549134083812a064400e823d003a17b40c8808301f61d043bb910701471b2c36684990431020ea88801c80db005c00e810b08ee01b404185e301261e2c04fd511000d00760d4801c8107005c23b85ed00da143c09f885b002e288a036c01708ee042c0368191251606a2036c00d0082002c0088017021600742a2806d027e005c0858a23250501b600b84770bda042c5118b2c800f00341e1846f000e0354120804d1e26020c03680410e96091420d8035018e10bc05140838082020a003c3c3001a010407481a103d60134052915b000e007404f82cf093202bc05c83d3032a3a74acc8235239e05e2057c3c303d6456c2168433091e41242094007878611bc00380af040a0d4426f40a581d20f0c02081a103d201340f5846f003a029408180cd0172035c1c5811d047e10bc21a849081af03a493b83ad078601340208245018e106c1588eae819b0f0c02080e9034207ac02680a5078607a42098173209226ca052c00d008202bc10280838e4e02947454041930a006200ec213003a020c06680d701b2036c00c81ab0bde183a00ec3c30426023402081a508de03d400e872704360ed41dc8035064646e200ec3c3042603d4237801d0c6601341228034834b08bc11981aa80830f0c109808d01d2010411981ab0476142c24f40e987860b941dc83b70e4a5af2020c21301ea0f0c23780e9009a3de4745803507720104996826881d306843c580e924c606aa074c1a104260f0c074810501a20f0c1fb8363076d03a607487c7041625a400e41a1846e0e7a07ac22d046208ea03cc0c501da553423b400d81ea03e400681a1034a01e48388019201207c203cc079205509761d88005066603ea03cc34900f200fa10ad24b020d003607a824301ea17743f5812b01ea03e41e1914b001a0cec1ad803e81eb03d410981a907860b846018001076e020c1198055109a1e2a07ac3c301ea0854170914b076e1c941e980552096031436588fa842b4d8c00886e901ea0f0c170914b0da60edc02b872506920f4c4ab803f11f603ba07ac21501ea0314170805729ba05aa11ec5ed244e001207ac191047a06441e980f4842b064410a423d91fa12648834215a6c600443478055042a48fc01f86cb1db603ba0ffc017007d07c63e289be835706a4109823c81df056404080b68193196c062817704ca126491986c080f75984008809b002e597403d80c90072070c077407bacba005c008809b0356597400b80eb03fe011404d801103e23a5413a807a83ff026c008965d07f64be40c182e283e3050497c813e835703c497c850e82bf09dc97681d682bb026c8ea41398596015c95c409b8256026a03dc10b2a9a0012023c6a101d500ae02381ab0055011e230845f02ba0044015807b00e61434023843f002e057c3ea82b92c9e04e20afc83d00f50576015807b090a005c01f85d9008e1f54a89865f0ae605260db929c81df4f8c02f407b84ba07fc015850d087e01cc2458461090a14fcb55807b01de544c039813300be471c091920d20aa02a498080f081df01cc0ff848b00f600a4104856f0256052407781a902ba02a48ea850e81df00a424582090ade07fc039848504ba18340a4807b026614fcb5580ef260221e20a4d25f020103be091850d087e4154078407b890a1184015951303fe117c008848b090a0974039853f2d561144230802b0a1a011c21f807b02d604f400b816702be03bc0f888772b0a052415c8171058a514484a805083e3008482a8051260207c20afc43f0ded01ee0ff825d08be11442458011005610fc03d82090ade01cc92f8259020204640af8499008e01cc286801705720b1484a91c704b503be1048a8104b101ee00880730a7e5b1430682cf1e8e01ec05b801708ee0204ad0815880f701cc30695a10bd2569403d8017022e04446cc907e80f7151c00891c900f6473c07781a284cb031486c817684bb00ac27f84f91f21096e09c84c300f9096610480be84ab505401641ff80e600ac23084850a4e114402381ff0412591498c41ff859e5a1209cd1c9027e01660229055007900ae09c80eb04aa011c21f873d00b2122c230845f002200e4062801708ee096c347816b02b200ac12c80b6805721dc01581fe84b7005c23b8e6501d9021682a80ec80b3021409c843f08be016407580170022192c12d8117298e037a12dc0110c96571c33940598272117c008808501d6192c01c84610916011c21f80591faa096c347802d0ce64d3c13b86cb2c0e0c2212dc0eb0c960554339827725e5016643b828905be0162042c13901d6143421f825b08be0044325825d04ca1324339808504ee0c0a132c073028d0976008864b03ae19ca12dc25d002e096a12ec3dd027203ac917802884b704e4075873d0916117c82e8259802250542f38081038905760ae830a8273095409c8073081a0e5c4bc4257805208242b742558a6e117c12a8ec1002200e420b8155002e004404081c884ab117c29b8ec1002200e402f4253827e25dc0a04251901a4ee439e84992d0a03aa0e2c03f008a0714127c50f243a0f7408841c5a6ee0712125ccb10215)))) (q (q (ReplayFast.packedGroup 6 0x59c077d18305a9034600e800b01a20f3c079807101dd03ce21f948a81df076c05a40d1803a034400580ef013a050a077c01d01a210fc13b867d0022001c222827f028203b405093110d96492402840d181a2037402840d1802a10fc06880db84ee09fc04b40d1a376031e06e816c803b0074068809d087e036c0638211283a0142063c01701b6031c053c0a700420376a3782d4818f00f40e282290bce031c31040db802e11dc09280ed28d24e3406acb4f0021034621f800f02f2034404e823481a308a42f893b1018f188c2c5850d092d007600b8043007e007403390fd001d00760218017007e031c061801d143a05b2061c017018600fa063c043002e00fc05d80c3a3aa04dc1eb81b5127d02ee9bb822280a7014c11140af826e508a056d46f01f502ae0b5816d00424e2401640a7826e07e2052d1bb003a0d7a04fc00305a502560a58121012a44ea04cc9f3047501c621f844500e10236095859f04ad01c6739801080a708a4029405584ee09fc066404fa1da051a021c03500aa5b2c00683c105c240ac1a893230086034407995bc808748fcb65807101324c0201ad301013e569400682e10da60f0499195bd009e010c5108e8b006a452c3ee80c30232047c19586c51d321344267808d0f16037431c829a813f003498082e128ca0d3c1a8923f11fa14141e083b70da6026404f81ad014a029c29940a5815a007c167409f85c251941a888fd07820edcb3882392b790266170946506a20f041db88fd01a20264b3882311d1501a6034823909ad004e009833300b5025e33e8010812b052c09b81288127051c9f1813e810b045c074954b0389020e00b8094809b0134091808312be40f42d18004810703c4081801080db4044008404d80da0134008406d802a02a480880f0809b005444880a8808304e41d04037810a04ba017c05300ce088c9d5816c803b014c09b8066803300bc10985dd0bc2007400a80370032088c0dd8fa68033084c2ee801d006e00bc00c83d702b23e9c2c6802c806f178400e80150426019c1d883d7003100ce08e8476805f005c00a85e3027e02d409d91bb067e1dc49f491e103b60bb40a040198ef658943bd8709003100762ee8195042500662d985010ef9005600580190bde007400a80af012606440524019800e195400e8015015e010400c81070e8220340ac85dd048609144044019803a0054057800b0a8a006402f81f5071100660038655013e0cc481e8277053e0a3417a82cb03a21b1c7b88e7280170034020800b000d005600380410cf5001e04f800d0786004404b80070106006401b801d002e00bc0ad80332d8e01340c0812f08ee0d644bb92f923921c2c0878341087e110400a94f3032a05ac40d858b0eee24342c2404d82b65b1c0ca815b0bc216d40c8804d29ea0874a5c94f28067004413f811708ee17b496b81d6805f005c00e8097013e00440578033005e0354339827f00d900be05780170106001c00881bd088a031c09d4019800e025c00e8019032a5644017819d0f165a1424c90d704aa05c2017c01d0032564400b865b015e2034019401981d6020c00380110786005c00c801d005e02ac05785450e7a280c019928b06761382019c097000e004404f8159017611da017c02f0066198c06d40ab812e004404f800700323dd433080ef015611da077c9d72aed02ae00e80ab0bda1b2c360849921ae059a04ad56b0a1d001e04b80ef0bc6025400e8007032a06449138073015d03be0778185012e05cc0a3817100be1454a678f6903c903be04b8011013e03bc13f88b52b2200740578197032a06840a381e50b21068619e85b309325a1450180ea830b025c05b81738022027ca2880ef9ed203ba08ec1850a1d03be04180970022005c5118167037a092a041c09700e6020a074c11107ba045a04bc0170022025c04f80e901de02bc05d824e8207514402f40f58d9a03aa077c00d107903a62f7800d022e20f4008809f04fe17bc00e80af0a8a35248e486670429036e01a82e7240e1b1c28282ce81b309fc0d740d7802e045a04fc00d013e037c00e805127fe034e1ee8062819b40f4008409f8bde027c1ce80cc813f034c006801d01ae03dc06680ed0366178c04f40d3801a03b400e85ed019a035c07b80d30282178c04a9521000d034e006801d01da036400894b5019a0904006865501a6162c81e867708a610e206cc00d01ae03dc076954700a1035e7b480cd801a037c076801d0bda4b5c03140c7801a02ec04080628177033413f83fb003a031c02083d323920d7c2b080bb09ee14ac07740d58c921c1c40640cd84fe43b40a384452391031e13f83fb003a43b406380b901dd031e04b921d00bd02be00680f7002e042c057801104fe031a057c0af01d6005c08592ed04ee031e87680fa815f02bc002873d018e17bc1d892fd01f502be00680f7002e042c00e8041012e002c11a80110bda02bcab9945c818f08d400e85ed2181024e1e18083003a001c3b48093018e00140a580fb0bda1d044e594bf043a0f4c20c40c7812600741c982410bf20f4c05cc5ed277223ec2809136812700741c982410bf20f4c9ff816a8107178c0418093012a001a049c00d012601b4020878b00160044077800d0082024c3c5800b0022020c03680af01261e2c00e854504a213dc324858d249605c2057c00d003a) (q (ReplayFast.packedGroup 6 0xc30680670b3e10fc015934525be087407680050c45015e0208055002e0054001850f08ee011401e8075027d00ce02a8057002a00ca03ad23500ce01c202cd1cf0be20302019c04100ea10fc01981b300a203b407881410986028c9a74033802e0104017803300ee196c0978739024900ce008827f00fa00cc02c4077808200bc32d80770e720084091934f014620ca03bc02f0cb6005c001813d0266024c9a7812b0d9600342cf82570ca61a8203ac041000658cc033c39300cd01c6b19800280cf18342cf8493268a13ecb624057805e5924001405580e6000a00cc01902cd01069c2802e807704fc03e91c8807308240149568805f000c4af802f0f4a01ea017c02f23361b7c36587870e0a000c10380eb0e7a1de43bb83d30bce065400589c3206100be075800312be0044325801700e600bc01c803b018a143c02f934f239e0cf4b5286cb07a60824014923f294a03c201dc039002a000c039895f0022005c01780eb00fe51e403c4039800601cc4af8011002e03ac01d800300e6257c008802f00720314054918300bd00e617580eb0e7a1b343bb80eb0006257c008803900e600bc1fd85f103020b8a01dc03b03921aac026403b802e00ec07889e30a1d00ee00b8ec30066278c0d9402f81d604f40b581770a2a00e4761401988ee04448c18114801f082404c400b80520962002c0ed0be20142001c00b001e005c912800302ce1cfc00286e9021611dc51180150be2534401e87770066115c123400f802e000c08a800500820442006c6cb0d9a0862001c00d001e00ec001802e801f00ec006800f046a04949cd80b6801f0034007800505c2015c9a7817900ee0082007c00f00760064076400f80aa00ec006800500ce08d4007817928f24d3c07586cb0cb603ec19e835d00e23e4424c90d9047101c6006803b06aa00140c680951ffe49cc17c4067801a4e34010803b024a43b416a403b882e002a001c33f00760d6c006800b0136000a01dc00d067e00ec077938f004100ee002800f011605e200cc00d06aa03dc0e78a1d00a1003600c800d0076002c07c82230726090420983d3041900ee66e801900160f2418082cb0fda406c1e9819104820f2409387690d71006e02080b68033006484c801a806b088c28a80b48037005400d40198032001c00dc00b036e212c00d4019801617bc003801104fe02c407b80ed01de0142002c00b093600d400a8019018a00140058177143a04ac4f381cc806b00140548019018a03bc0bb40198032005c0058035016602a201ac15d0a1d006600c800b2cba031401a82a500be02a48c18176806b002c00281330032597406280112a8e05da00cc0050266005c2878071003202a419f80350022070c1ac4035800a04cc00b850f00e20064054836f00bd006600a8123015e05da005c00b00760e240338019001600ec0df91d5006a02a2033c00b00760e240338011001600ec00c80f1024651a40024067803200ec0058123000a4e3400c803b001606fc03a8004807700ec03380df013a006402d83b1286a51a49c6843f01a9019e04e8355003200ec0d8800b23aa00d40b1403b80320274033803b0086029201dc01900ce027401d938d0316046c98490d5014e0cc490e81f705960bec1ef837f00ae022415385112999019e04e827700ce426419981d680cf027400c804300ce01a60da821680cf0274021803b00ce04dc9c793a526f21c4405a843f2912025a033c09d007604dc9c7937b26f2019c388858b087e1e54295806880cf04dc953804300320d5404f82d5015500ee03382770076027400c800f001600d407b869b0199019e033803b013a0064007800b006a03dc1ff947106a60f841bf840480cf00ec198804301ed00ee04e83550076019a04ec0d7002e00640e285e70499012e00b81c480770ec400c800f21fa042a00ec3d71091006600a801d001609740d1800b0096007400c803b015a027402f40ad801600740db804b0346006401d80bd00c60cc420195b1074603ac0f980ad0972064c0af80b906fd02b6025800b003a068c00c80bd00c6051cac880ac817b068c199803b82aa041c3a0803b01ea1de2056c7790d961b343f680eb0596196c4fc86c900221264222892125bd00660d1800b0096007400c8155020e1d043bc86cb0d9a1fb48fe80ea8033068c025801d079e0064424409d819e03c2025c01d001602a40b183330121007600e8015002e045200ec017003900ee3a087790d9647f41d0401d807e045c088800b0a1e0f5490e80448017005c04e9377003a11dc01d800b0406045201dc477007a08a4124401d813a4ddc056803b003a0cfc8dd80bd009603da05ed1bb067e02f4658804b03cd02f60258050815b02749bb80ad0016019c0638222815b4ddc04e801d015a50d40108175196102b611a80ad02f100ee04e9377008600ec05e822301ba02440d192d727a24a9caf681dd23a610042fa8131040102f601d80c3013900ee0219377013a019c0cc803b017902761d8801d005a150c9bb93ad02b1007600b801d022e027406f804302c603440d891d481a3007404e80df076203cc038813a813b007400b8117087e0274005816301b646ea04ec017003a0ec40d8802d143a02740ac401d887e005c00e800b01a2019c085803b01ee019c03681ef0cf9034600e80d1002e002c08a889d08ee) (ReplayFast.packedGroup 6 0x5141af800f04ee3dc499082df0d960c049a7803b036900160018029238e000400180290412015400880052c7a461c095821d001655ac00481cb0455002600b80088017000cb2885e700a21cfc3bb86cb12f5001600a802d0002015400583e1003a03b40c18051000a08449a7862303c2101200ec011000600a4104956b002e000c0148209005a0154008803d0066002404693c0800300b4000801b002603c400b80450666018a00dc0030052471a000c0350002007400d80c4803b00b4001820900560f3c00b801d007d00ae0018029255e10fc2cc963d005a0f5c00a8043002200bc01581df00b204042f3804e806b00b400880150086024400b8081007d000600a80430006082401680550c2a1e2c01b80a903c600d4311800100a500de30a802d002a010c0018029275e471c055403380ae11da017c8d30cdd004e0168011002600ba016c0150066010c0b18017022e00b4025805a805b005400180330086011c00a8003005a05642f88055027600cc1e785e10086058c00b8117269e1b2c8ea812b0582000428684a48067004400a80df0066001c0b180172022045a019c0170022005402a813b006e037c08b801104fe000c2ec801500b6015409d9443059655ac00a8003005a1c9c01493ff0bf600cca339134806f00540168159269e1b2c01b850d0a2a1c040aa4037802a016c06f80d7002a056401685f10c4608840bd8227269e1cfc3bd831f011e131427781a7101606e4410905508824dd42a3926b006e0cf41f4405f87ae05b202bc0032ad603b201dd0fd02d900e600a8043006600e401d93ff02d900ce00a802d00b649ac0b1401980660064013c0270005011e2f081510486166ca0589a5041e061a00cc0110066001c00c805700be000c0b6827f0bc211ac03082232ad64d3c6a4871f0e461b2c342804680c32ebc001405f80ae01b400c40598e7e1dec2f385fb0201015e00a8033000e000c06f80b100a24ebc41e80ec8033006400b803f0089006600b803305d6000c41e8033000e045400a811707ae000c0b380110bc20062026c0152b22021201bc27f0b661ddc2da871309321b2c324835d0d9207044db4033802e00cc00a8043007e00dc02d816300970cfc00a8003005a0d6c935808c806f00cc01f8015008601a4019803f21fa00cc01b80150086015405a816d05d6012c9a780ba8097000c374816d00960f841ef877509e601340438225080a015c264862300ca088a026c0030dd201840c48405043a461c029404b8e7e01841ff84010ef2087c11284f301c900de00a80330086004401b8017007e00e487e8081012100ee4f68400807300540218068806f00540218003005a016c0aa816324d6022c014815903fe494c001403380aa004400a8003006600dc01d8013005a016c0aa813b002e045c4bb827f00720d4c37694dc8027005c00a804b0246004c01e404b8022012c34d804c80970054074403b802a00cc06980de806f00cc02a8015002200dc06f83df07c2005c00a811b0282037c374806100060114096803b04f60a0c0258059080a0874108822501da26243c284c30a1a598a02cc14100c2015c264825b09d6401202bc06109ca12b2025c0150006019400280ed0422063c311403b802a000c02891c900720194a0080ed0976084485d4037806601540088003006e00840948017007a09fc01c835900d650042fd8343068212fc9e9848323a100de02a8011006e012c00b803a80970154019801502760f841ef8003009608748c381d88097004400a8003027a04ec202832f002e094c09f807d051e537401c4037806e10fc23580030b3e124a01bc6e900660184008803703ee4154a2084e501fa1094178815305960c5c6c0819f232620bc411804b1e0e0532025c4e508ea042428d8685269d00de0198011011e018400a90552882139421281c7039607f40868037050209e413f819b0096101406b404b862203fc0a74037a0aa510c1a9867301fe193c79c403380660154005c037002a000c020802d00b604ec39f93ff239e023c3bd81590bce01940058499098d01060088003008200849ff8017041200a4ab5803c808300440019133008205ac00b859b03f6059a020c01100061cfc9ff877b041200a42f3956b009500de00a800301be014408d84010e7e44cc10e877b01da179c8c24033802a004401780df00a21cfc3bd80170b060114af68062805f000c019817727fe00ba019c0150006487401693ff041200a4ab580d6805f0824014808280334ffc8e7802900dd005620b8041005e00640ca8015019200dc019804fa2fe05c2019c041005e006400a8195019200dc019801a806f0654111816d00674d3c05190d68033000c00a80170032167c0a48256802b0054017865b04c224bc36592ab2646564400187770ef206541e98209005208c4815949d1d15005602a80150006015c019895f006e01040d9801104fe0fec027851502ee05f402f8123269e473c1a983e704bd00de02081b3002209fc2868003018a04bc09283532c661bc4a6540338006257c02b804100aa00540198177018a03c40918133299e41542c5843f00ce125a019c01100ae010402a80330e3e005c00a83bd00060e4c0338071087e00dc03a813d00fa0164049859f0ed2560203ac4c30992126403a81d4806f00dc0924075801a4d3a033c3930022))) (q (ReplayFast.packedGroup 4 0x8c5af928f002e00743f482a904c60b1a011c0090e3a0f1200ec01100020024009871d1d620db400240198016008c00c801d01c240d2001c00307b1009e00180ca8043000c09a401d800605a2000d0a90001006e00194ee8033000c4c7401580065692009c765000100463eb8000801f16a4000400da2020002005c00307e100263b18000800f0e5c0004005800216a4a6b8f8f01ce25e2001d47b000300044af80028003000400585fb0a8e1cfc00b8015000a0024003802d003200449ff8ee50b6616d41ee83e1014204540f6835f0b120434006400b802e00140048007000200b4008805f00a205b40b380d92375002600b802d000a00241ee80630002004400585fb005a151c2da873f0032162408990d700120f841ee804d001b017413f92f923920d6402484230682074c0b2400b805a00241ef83e1000a00440008055000605fc09e80510042004c00b816704fe04b4035835306b2111c032832f0e220d040ca849d0b6500260028001005a4ffc0208050800b07fc0138001007200540218027005a00041eb805f0bf6537486b86cb09320034054897b00a60a54111400180024ddc00180050b3e055c12b4005802a0014021801b005a00fc004812521fa088a004c02d0036001401f80150086000c01482090b3e3d4412b856d0256) (q (ReplayFast.packedGroup 3 0x444bc400180121c7c0068769002600440008005020a002c00180150a3e498c05f965b0996124a00ac40d0c1a497c81880be80173d04039801b2d89000e00080110026008c00280170006596c24284fb206e5b14018801f2b720584370400380260efc0008011003a000c002849300161034306891f0dce05bc370801926b658ea005c00100220024002849314f21c7428f8eae8007004c006876b00121c84011902b001600540108e71004e2a84001402380121c740148023002a0084012402380520024390800d0ed60074008802307660ed41bd912d05861fa422a402980121c7400880010be60b1a011c01d002e) (ReplayFast.packedGroup 0 0xe003c000934501c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37679 : (runProg 6 (evenMask 217) (s37679,get4 s37679 0) p37679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h76 h84 h88 h91 h100 h107 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37679 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R Z7481 u116 116),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),Z4654,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5497 u91 91),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u63 Z2420 63),(R Z6498 u88 88),(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4115,(R (R Z7728 u88 88) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z883,Z5016,Z883,Z883⟩,⟨(R u100 Z1797 100),Z5636,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2614,(R (R Z6830 u68 68) u88 88),Z2614,Z2614⟩⟩,⟨⟨(R u71 Z362 71),(R Z4332 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5280 u107 107),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u71 Z2016 71),Z5818,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2927 u88 88) u116 116) u118 118),Z6976,(R (R (R Z2927 u88 88) u116 116) u118 118),(R (R (R Z2927 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z588 76),Z4462,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1362 u28 28) u155 155),Z5392,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨Z2204,Z6178,Z2204,Z2204⟩,⟨(R u126 Z3302 126),Z7266,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3670,(R Z7588 u28 28),(R u65 Z24 65)⟩,⟨Z762,Z4703,Z762,Z762⟩,⟨(R u1 Z1663 1),(R Z5542 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6562 u28 28) u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z289,Z4228,(R Z7763 u28 28),Z289⟩,⟨Z907,Z5039,Z907,Z907⟩,⟨Z1893,(R Z5723 u107 107),Z1893,Z1893⟩,⟨(R Z2660 u116 116),(R Z6873 u68 68),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4358 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R Z5316 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,Z5866,Z2058,Z2058⟩,⟨(R u121 Z2957 121),(R Z7020 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z628,(R Z4554 u107 107),Z628,Z628⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5422 u91 91) u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u76 Z2284 76),Z6258,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3351,Z7301,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,Z7629,(R u1 Z40 1)⟩,⟨(R u76 Z796 76),Z4946,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1718,Z5569,Z1718,Z1718⟩,⟨Z2503,(R Z6646 u116 116),Z2503,Z2503⟩⟩,⟨⟨(R u7 Z309 7),Z4272,(R Z7830 u116 116),(R u7 Z309 7)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u88 88),(R Z5209 u91 91),(R (R u84 (R Z1017 u68 68) 84) u88 88),(R (R u84 (R Z1017 u68 68) 84) u88 88)⟩,⟨Z1937,(R Z5756 u107 107),Z1937,Z1937⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6898,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z467 76),Z4396,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1244 57),Z5341,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,(R Z6014 u68 68),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7101,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z657,Z4583,Z657,Z657⟩,⟨(R u126 Z1535 126),(R Z5454 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2334,Z6334,Z2334,Z2334⟩,⟨Z3413,(R Z7350 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4079,Z7677,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z830 1),Z4971,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1753 100),Z5614,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6716 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4296,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u117 Z1058 117),Z5245,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1977,Z5786,Z1977,Z1977⟩,⟨Z2858,(R Z6930 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z491,(R Z4435 u107 107),Z491,Z491⟩,⟨Z1319,Z5371,Z1319,Z1319⟩,⟨Z2151,(R Z6094 u116 116),Z2151,Z2151⟩,⟨Z3120,Z7196,Z3120,Z3120⟩⟩,⟨⟨Z695,(R Z4615 u107 107),Z695,Z695⟩,⟨(R u63 Z1563 63),(R (R Z5474 u91 91) u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 Z2393 126),Z6414,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,Z7396,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3609,Z7495,(R u1 Z12 1)⟩,⟨(R u71 Z736 71),Z4664,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1635,Z5510,Z1635,Z1635⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6514 u88 88),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩⟩,⟨⟨Z263,(R Z4195 u91 91),(R Z7735 u28 28),Z263⟩,⟨(R u84 Z891 84),(R Z5022 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1849 100),Z5644,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2623,(R (R Z6842 u28 28) u68 68),Z2623,Z2623⟩⟩,⟨⟨Z387,(R Z4337 u91 91),Z387,Z387⟩,⟨(R (R Z1128 u88 88) u118 118),Z5286,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u71 Z2022 71),Z5826,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),(R Z6992 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z595 76),Z4516,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u84 Z1431 84),Z5398,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2215 u171 171),(R Z6194 u28 28),(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨(R u126 Z3306 126),Z7277,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,Z7598,(R u65 Z28 65)⟩,⟨Z774,(R Z4922 u91 91),Z774,Z774⟩,⟨(R u1 Z1675 1),Z5548,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2485,Z6586,Z2485,Z2485⟩⟩,⟨⟨Z293,Z4236,Z7776,Z293⟩,⟨Z915,Z5045,Z915,Z915⟩,⟨(R u117 Z1900 117),Z5733,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2664 u116 116),Z6886,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z436,(R Z4364 u91 91),Z436,Z436⟩,⟨(R u71 Z1174 71),(R Z5320 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2064,(R Z5966 u68 68),Z2064,Z2064⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7025 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z635,Z4559,Z635,Z635⟩,⟨Z1475,(R Z5426 u91 91),Z1475,Z1475⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6278,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3357,(R Z7332 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3914 u91 91),(R Z7637 u88 88),(R u1 Z44 1)⟩,⟨Z800,(R Z4952 u91 91),Z800,Z800⟩,⟨(R Z1734 u36 36),Z5579,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2507,(R Z6666 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z316 7),(R Z4279 u107 107),(R Z7838 u116 116),(R u7 Z316 7)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116),(R Z5215 u91 91),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u116 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5762,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6908,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z473,Z4404,Z473,Z473⟩,⟨(R u121 Z1268 121),Z5345,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2097 57),Z6030,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),Z7139,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4592 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1542 126),(R Z5458 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2344 u125 125),(R Z6358 u88 88),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3427,Z7364,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4087 u107 107),(R Z7697 u88 88),(R (R Z162 u12 12) u20 20)⟩,⟨(R u65 Z847 65),Z4977,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,(R Z5619 u107 107),Z1763,Z1763⟩,⟨Z2564,(R (R Z6754 u28 28) u68 68),Z2564,Z2564⟩⟩,⟨⟨(R u71 Z333 71),Z4304,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1070,Z5262,Z1070,Z1070⟩,⟨(R u7 Z1987 7),(R Z5793 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,Z6940,Z2878,Z2878⟩⟩,⟨⟨(R Z518 u12 12),Z4442,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1331,Z5376,Z1331,Z1331⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6122,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3202 126),Z7221,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z701,Z4627,Z701,Z701⟩,⟨Z1574,(R (R Z5479 u91 91) u107 107),Z1574,Z1574⟩,⟨Z2402,Z6430,Z2402,Z2402⟩,⟨Z3501,(R Z7438 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R Z7513 u88 88),(R u1 Z16 1)⟩,⟨(R u71 Z745 71),Z4668,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1651,Z5514,Z1651,Z1651⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6530 u88 88),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩⟩,⟨⟨Z268,Z4210,(R Z7742 u28 28),Z268⟩,⟨Z897,(R Z5027 u107 107),Z897,Z897⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),Z5710,(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,⟨(R Z2635 u179 179),(R Z6852 u68 68),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4343 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1137 7),Z5298,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2033,Z5838,Z2033,Z2033⟩,⟨(R u57 Z2947 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,Z4527,Z599,Z599⟩,⟨(R u76 Z1436 76),Z5405,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2248,Z6214,Z2248,Z2248⟩,⟨Z3319,(R Z7281 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,Z7604,(R u65 Z32 65)⟩,⟨(R Z783 u12 12),Z4935,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5556 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2489,Z6614,Z2489,Z2489⟩⟩,⟨⟨Z297,Z4247,Z7781,Z297⟩,⟨(R Z940 u20 20),Z5197,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1909 117),Z5740,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2677,(R Z6890 u88 88),Z2677,Z2677⟩⟩,⟨⟨Z450,Z4383,Z450,Z450⟩,⟨Z1197,(R Z5325 u91 91),Z1197,Z1197⟩,⟨Z2070,(R Z5982 u68 68),Z2070,Z2070⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7044,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z646,Z4563,Z646,Z646⟩,⟨Z1490,(R Z5433 u91 91),Z1490,Z1490⟩,⟨Z2313,Z6302,Z2313,Z2313⟩,⟨Z3375,Z7337,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4056,Z7654,(R u65 Z68 65)⟩,⟨Z808,(R Z4958 u91 91),Z808,Z808⟩,⟨(R u100 Z1740 100),Z5602,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2521 57),Z6686,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4286,(R Z7851 u116 116),(R u71 Z320 71)⟩,⟨Z1044,Z5222,Z1044,Z1044⟩,⟨Z1959,Z5769,Z1959,Z1959⟩,⟨(R u63 Z2833 63),Z6919,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u76 Z479 76),Z4415,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1280 121),Z5350,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z6054,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7160,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z683,(R Z4600 u107 107),Z683,Z683⟩,⟨Z1547,(R (R Z5464 u91 91) u107 107),Z1547,Z1547⟩,⟨(R u126 Z2377 126),Z6378,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,Z7378,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4095,(R Z7712 u88 88),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u65 Z854 65),Z4989,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1779,Z5625,Z1779,Z1779⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6764 u68 68),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z337 7),Z4308,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1082,(R Z5268 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z5799 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2897,Z6962,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z573 76),Z4447,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1339,(R Z5382 u107 107),Z1339,Z1339⟩,⟨Z2186,Z6138,Z2186,Z2186⟩,⟨(R u126 Z3209 126),(R Z7250 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z705,Z4639,Z705,Z705⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5485 u91 91),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u63 Z2407 63),Z6446,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3517,(R Z7447 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7540,(R u65 Z20 65)⟩,⟨(R u71 Z751 71),Z4687,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1656 u88 88),Z5519,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2461,(R Z6546 u28 28),Z2461,Z2461⟩⟩,⟨⟨Z285,(R Z4220 u107 107),(R Z7754 u28 28),Z285⟩,⟨(R u84 Z903 84),Z5033,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,(R Z5718 u107 107),Z1871,Z1871⟩,⟨Z2656,(R Z6866 u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z418 65),(R Z4347 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z5305,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u36 36),Z5845,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2952 121),Z7006,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z620,Z4543,Z620,Z620⟩,⟨Z1447,Z5415,Z1447,Z1447⟩,⟨(R u100 Z2279 100),Z6234,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3325,Z7289,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,Z7619,(R u1 Z36 1)⟩,⟨Z788,Z4942,Z788,Z788⟩,⟨(R u65 Z1703 65),Z5563,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2499,Z6630,Z2499,Z2499⟩⟩,⟨⟨(R u7 Z305 7),Z4259,(R Z7794 u116 116),(R u7 Z305 7)⟩,⟨(R u84 Z947 84),Z5201,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1924,Z5750,Z1924,Z1924⟩,⟨(R u117 Z2757 117),Z6894,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z460,(R Z4388 u107 107),Z460,Z460⟩,⟨(R Z1207 u20 20),Z5333,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u100 Z2074 100),(R Z5998 u68 68),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3021 57),Z7062,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z651,Z4571,Z651,Z651⟩,⟨(R Z1498 u125 125),(R Z5437 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6318,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3385,(R Z7341 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,(R Z4063 u91 91),Z7673,Z88⟩,⟨(R u1 Z823 1),(R Z4963 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1749 100),Z5609,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2542 121),(R Z6702 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4291,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1051,(R Z5238 u107 107),Z1051,Z1051⟩,⟨(R Z1973 u118 118),Z5776,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2848 u53 53),Z6923,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z483,Z4431,Z483,Z483⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5366,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2136,Z6074,Z2136,Z2136⟩,⟨Z3104,Z7179,Z3104,Z3104⟩⟩,⟨⟨Z690,(R Z4611 u107 107),Z690,Z690⟩,⟨Z1558,(R Z5468 u91 91),Z1558,Z1558⟩,⟨(R u126 Z2386 126),(R Z6394 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,Z7389,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4103,(R Z7722 u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨Z871,(R Z5012 u107 107),Z871,Z871⟩,⟨(R Z1790 u36 36),Z5630,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6800 u68 68),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4320 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5274,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2007 71),(R Z5805 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z6969 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z579 76),Z4452,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1358,(R Z5387 u107 107),Z1358,Z1358⟩,⟨Z2194,Z6158,Z2194,Z2194⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7258,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z714 7),Z4650,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5491 u91 91),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2412,Z6478,Z2412,Z2412⟩,⟨Z3524,Z7471,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,Z7482,(R u1 Z5 1)⟩,⟨(R u7 Z723 7),Z4655,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5500 u91 91),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2423,(R Z6502 u88 88),Z2423,Z2423⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4116,(R Z7729 u88 88),(R u71 (R u65 Z233 65) 71)⟩,⟨Z884,Z5018,Z884,Z884⟩,⟨(R Z1817 u107 107),Z5638,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2617,(R (R Z6833 u68 68) u88 88),Z2617,Z2617⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4334 u91 91) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5282 u107 107),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u71 Z2018 71),Z5820,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2928 u88 88) u118 118),(R Z6980 u116 116),(R (R Z2928 u88 88) u118 118),(R (R Z2928 u88 88) u118 118)⟩⟩,⟨⟨(R u76 Z591 76),Z4463,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5394,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2207,Z6182,Z2207,Z2207⟩,⟨(R u126 Z3303 126),Z7272,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,(R Z7590 u28 28),(R u65 Z25 65)⟩,⟨Z768,Z4704,Z768,Z768⟩,⟨(R u1 Z1666 1),Z5544,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6566 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z290,Z4231,(R (R Z7764 u28 28) u116 116),Z290⟩,⟨Z908,Z5040,Z908,Z908⟩,⟨(R Z1894 u53 53),Z5726,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2661 u116 116),(R Z6878 u68 68),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4359 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R Z5317 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2059,(R Z5954 u68 68),Z2059,Z2059⟩,⟨(R u121 Z2961 121),Z7021,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z629,(R Z4555 u107 107),Z629,Z629⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5423 u91 91),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u100 Z2285 100),Z6262,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3352,(R Z7310 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R Z7630 u116 116),(R u1 Z41 1)⟩,⟨(R u76 Z797 76),Z4947,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1720,Z5570,Z1720,Z1720⟩,⟨Z2504,Z6654,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z310 7),Z4274,Z7831,(R u7 Z310 7)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z5212 u91 91),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5758 u107 107),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6899 u116 116),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z469 76),Z4399,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1245 57),Z5342,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2086 57),(R Z6018 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z7112,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z663,Z4584,Z663,Z663⟩,⟨(R u126 Z1536 126),(R (R Z5455 u91 91) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2336,Z6338,Z2336,Z2336⟩,⟨Z3415,(R Z7353 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4083,(R Z7685 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z840 65),Z4972,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1754 100),Z5615,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6722 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4301,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u117 Z1062 117),Z5258,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1981 7),(R Z5789 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2863 117),Z6931,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z493,(R Z4436 u107 107),Z493,Z493⟩,⟨Z1320,(R Z5373 u107 107),Z1320,Z1320⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6102,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R Z3121 u116 116),Z7199,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z696,(R Z4616 u107 107),Z696,Z696⟩,⟨(R u63 Z1566 63),(R (R Z5475 u91 91) u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2394 126),Z6418,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3491,Z7405,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3610,(R Z7502 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z739 71),Z4665,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,Z5511,Z1638,Z1638⟩,⟨(R Z2449 u107 107),(R Z6518 u88 88),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z265,(R Z4196 u91 91),(R Z7737 u28 28),Z265⟩,⟨(R u84 Z892 84),(R Z5023 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1855 100),Z5645,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2626,(R (R Z6844 u28 28) u68 68),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z389 1),(R Z4339 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,Z5287,Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z5829,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),(R Z6993 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4520 u107 107),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u76 Z1432 76),Z5400,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2242,Z6198,Z2242,Z2242⟩,⟨(R Z3315 u127 127),Z7278,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,Z7599,(R u65 Z29 65)⟩,⟨(R Z779 u12 12),Z4929,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1689 65),Z5549,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2486,Z6590,Z2486,Z2486⟩⟩,⟨⟨Z294,Z4241,Z7778,Z294⟩,⟨Z917,Z5048,Z917,Z917⟩,⟨Z1902,Z5735,Z1902,Z1902⟩,⟨Z2667,Z6887,Z2667,Z2667⟩⟩,⟨⟨Z440,Z4371,Z440,Z440⟩,⟨(R u71 Z1175 71),(R Z5321 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2067 100),(R Z5970 u68 68),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7026,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z638,Z4560,Z638,Z638⟩,⟨Z1479,(R Z5428 u91 91),Z1479,Z1479⟩,⟨Z2295,(R Z6286 u116 116),Z2295,Z2295⟩,⟨Z3359,(R Z7333 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3966,(R Z7646 u28 28),(R u1 Z45 1)⟩,⟨(R u76 Z801 76),(R Z4953 u91 91),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1735 u36 36),Z5584,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2509 57),Z6670,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4280 u107 107),(R Z7844 u116 116),(R u7 Z317 7)⟩,⟨Z1023,(R Z5216 u91 91),Z1023,Z1023⟩,⟨Z1951,Z5765,Z1951,Z1951⟩,⟨Z2825,Z6911,Z2825,Z2825⟩⟩,⟨⟨Z476,Z4409,Z476,Z476⟩,⟨(R u121 Z1270 121),Z5346,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),Z6038,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7142,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4594 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1544 126),(R Z5459 u91 91),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2345 u125 125),Z6366,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3428,Z7365,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4088 u107 107),(R Z7699 u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨(R u65 Z849 65),Z4983,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5620 u107 107),Z1765,Z1765⟩,⟨Z2570,(R Z6757 u68 68),Z2570,Z2570⟩⟩,⟨⟨Z334,Z4305,Z334,Z334⟩,⟨Z1076,Z5263,Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5794 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2884,(R Z6949 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z519,Z4443,Z519,Z519⟩,⟨Z1336,Z5377,Z1336,Z1336⟩,⟨Z2177,(R Z6126 u88 88),Z2177,Z2177⟩,⟨(R u126 Z3203 126),Z7232,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z702,Z4628,Z702,Z702⟩,⟨Z1581,(R Z5481 u91 91),Z1581,Z1581⟩,⟨Z2403,Z6434,Z2403,Z2403⟩,⟨Z3503,(R Z7439 u88 88),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R Z7525 u28 28),(R u1 Z17 1)⟩,⟨(R u71 Z746 71),Z4676,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1653 u88 88),Z5515,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6534 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨Z269,Z4211,(R Z7749 u28 28),Z269⟩,⟨Z899,Z5029,Z899,Z899⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z5711,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨Z2651,(R Z6853 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z398 1),(R Z4344 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),Z5300,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2038,Z5840,Z2038,Z2038⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7001,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z609,Z4528,Z609,Z609⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5406,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2254,Z6218,Z2254,Z2254⟩,⟨Z3321,Z7282,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3795,Z7614,(R u65 Z33 65)⟩,⟨(R Z784 u12 12),(R Z4937 u91 91),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1698 65),(R Z5557 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2490,Z6618,Z2490,Z2490⟩⟩,⟨⟨Z298,Z4248,Z7782,Z298⟩,⟨(R Z942 u20 20),Z5198,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1911 117),Z5741,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6891 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z457,Z4384,Z457,Z457⟩,⟨Z1202,Z5327,Z1202,Z1202⟩,⟨Z2071,(R (R Z5986 u68 68) u88 88),Z2071,Z2071⟩,⟨Z3018,Z7047,Z3018,Z3018⟩⟩,⟨⟨Z647,Z4564,Z647,Z647⟩,⟨(R Z1495 u125 125),(R (R Z5434 u91 91) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6306 u88 88),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3378,Z7338,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4059,Z7657,(R u65 Z69 65)⟩,⟨Z811,(R Z4959 u91 91),Z811,Z811⟩,⟨(R u100 Z1741 100),Z5605,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2535 121),Z6690,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4287,(R Z7852 u116 116),(R u71 Z321 71)⟩,⟨(R Z1046 u53 53),(R Z5226 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1963,Z5771,Z1963,Z1963⟩,⟨(R u63 Z2834 63),Z6920,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u76 Z480 76),Z4416,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1282 u91 91),Z5363,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2126 121),(R Z6058 u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7161 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z686,(R Z4602 u107 107),Z686,Z686⟩,⟨Z1553,(R Z5465 u91 91),Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z6382,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,Z7383,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z194,Z4096,(R Z7718 u88 88),Z194⟩,⟨(R u65 Z856 65),Z5006,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1782,Z5626,Z1782,Z1782⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6773 u68 68),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4315 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1088,Z5269,Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z5800 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z6964,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z575 76),Z4448,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1340,(R Z5383 u107 107),Z1340,Z1340⟩,⟨Z2187,Z6142,Z2187,Z2187⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7251 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4640,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5486 u91 91),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2408,(R Z6450 u88 88),Z2408,Z2408⟩,⟨Z3519,Z7455,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,Z7546,(R u65 Z21 65)⟩,⟨Z754,Z4688,Z754,Z754⟩,⟨(R Z1657 u88 88),Z5536,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2463,(R Z6550 u28 28),Z2463,Z2463⟩⟩,⟨⟨Z286,Z4223,(R Z7755 u28 28),Z286⟩,⟨(R u84 Z904 84),Z5034,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1872,(R Z5719 u107 107),Z1872,Z1872⟩,⟨Z2657,(R Z6869 u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z421 65),(R Z4348 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),Z5310,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u36 36),Z5850,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2953 121),(R Z7007 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z621,Z4544,Z621,Z621⟩,⟨Z1459,(R Z5418 u91 91),Z1459,Z1459⟩,⟨(R u76 Z2281 76),Z6246,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3326,(R Z7290 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,Z7620,(R u1 Z37 1)⟩,⟨(R u76 Z790 76),(R Z4943 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1704 65),Z5564,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2500,Z6634,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z306 7),Z4260,(R Z7796 u116 116),(R u7 Z306 7)⟩,⟨(R u84 Z950 84),Z5202,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1925,(R Z5753 u107 107),Z1925,Z1925⟩,⟨(R u117 Z2758 117),Z6895,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z461 u12 12),Z4391,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1235,Z5334,Z1235,Z1235⟩,⟨(R u100 Z2075 100),(R Z6002 u68 68),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z3022 57),Z7070,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z652,Z4579,Z652,Z652⟩,⟨(R Z1499 u125 125),(R Z5438 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2321 u61 61) u173 173),Z6322,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3386,(R (R Z7343 u28 28) u88 88),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4064 u91 91),Z7674,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z825 1),(R Z4964 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1750 100),Z5610,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6710 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4292,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u117 Z1053 117),Z5240,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1974 u118 118),Z5777,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2852 117),Z6924,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z484,Z4432,Z484,Z484⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5367,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2138,Z6078,Z2138,Z2138⟩,⟨Z3116,Z7182,Z3116,Z3116⟩⟩,⟨⟨Z691,(R Z4612 u107 107),Z691,Z691⟩,⟨Z1559,(R Z5470 u91 91),Z1559,Z1559⟩,⟨(R u126 Z2388 126),Z6398,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,(R Z7390 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4111,(R Z7723 u88 88),(R u7 (R u1 Z207 1) 7)⟩,⟨Z873,Z5013,Z873,Z873⟩,⟨Z1791,Z5632,Z1791,Z1791⟩,⟨(R Z2611 u118 118),(R Z6812 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4328 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5275,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2010 71),(R Z5809 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2912,Z6970,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z582 76),Z4458,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1359,(R Z5388 u107 107),Z1359,Z1359⟩,⟨Z2196,(R Z6162 u116 116),Z2196,Z2196⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7259,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z716 7),Z4651,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z5492 u91 91),Z1606,Z1606⟩,⟨(R u63 Z2413 63),Z6482,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3525,Z7474,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,Z7483,(R u1 Z6 1)⟩,⟨(R u7 Z725 7),Z4661,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5501 u91 91),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2429,(R Z6506 u88 88),Z2429,Z2429⟩⟩,⟨⟨Z247,Z4191,(R (R Z7730 u88 88) u116 116),Z247⟩,⟨(R Z885 u20 20),Z5019,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1845 100),Z5640,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2619,(R (R Z6839 u28 28) u68 68),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4335 u91 91) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5283 u107 107),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u71 Z2019 71),Z5821,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2930 u88 88) u116 116) u118 118),(R Z6983 u88 88),(R (R (R Z2930 u88 88) u116 116) u118 118),(R (R (R Z2930 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4464,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5395,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2210 u171 171),Z6186,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨(R u126 Z3304 126),Z7273,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,(R Z7591 u28 28),(R u65 Z26 65)⟩,⟨Z772,Z4721,Z772,Z772⟩,⟨(R u1 Z1672 1),Z5545,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6570,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z291,Z4232,(R (R Z7766 u28 28) u116 116),Z291⟩,⟨Z909,Z5042,Z909,Z909⟩,⟨(R Z1897 u53 53),Z5730,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2662 u116 116),Z6884,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4362 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R (R Z5318 u91 91) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2061 100),(R Z5958 u68 68),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2962 121),Z7023,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z631,(R Z4556 u107 107),Z631,Z631⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5424 u91 91),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6266,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3353,Z7314,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,Z7631,(R u1 Z42 1)⟩,⟨Z798,Z4949,Z798,Z798⟩,⟨Z1729,Z5575,Z1729,Z1729⟩,⟨Z2505,Z6658,Z2505,Z2505⟩⟩,⟨⟨(R u7 Z314 7),Z4276,Z7833,(R u7 Z314 7)⟩,⟨(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116),(R (R Z5213 u91 91) u107 107),(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1019 u68 68) 84) u88 88) u116 116)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5759 u107 107),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6900,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z470 76),Z4400,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1248 57),(R Z5343 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R (R Z6022 u68 68) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z7122 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4590 u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1539 126),(R Z5456 u91 91),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2339,(R Z6342 u116 116),Z2339,Z2339⟩,⟨Z3422,(R Z7356 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4084,(R (R Z7691 u28 28) u88 88),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z843 65),Z4974,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,(R Z5617 u107 107),Z1755,Z1755⟩,⟨Z2560,(R Z6725 u68 68),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z331 71),Z4302,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u117 Z1064 117),(R Z5259 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1984 7),(R Z5790 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2864 117),Z6934,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z514 u12 12),Z4439,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1322,Z5374,Z1322,Z1322⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6114,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R Z3123 u116 116),Z7209,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z699,Z4623,Z699,Z699⟩,⟨(R u63 Z1569 63),(R (R Z5476 u91 91) u107 107),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2396,Z6422,Z2396,Z2396⟩,⟨Z3498,Z7417,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,Z7503,(R u1 Z14 1)⟩,⟨(R u71 Z740 71),Z4666,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1639,(R Z5512 u107 107),Z1639,Z1639⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6522 u88 88),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩⟩,⟨⟨Z266,Z4199,(R Z7738 u28 28),Z266⟩,⟨(R u84 Z894 84),(R Z5024 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5650,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2632,(R Z6849 u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u1 Z392 1),(R Z4340 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),Z5290,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z5830,Z2030,Z2030⟩,⟨(R u57 Z2945 57),(R Z6995 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4523,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5401,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2243,Z6202,Z2243,Z2243⟩,⟨Z3317,Z7279,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7601,(R u65 Z30 65)⟩,⟨(R Z780 u12 12),Z4930,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5552 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,(R Z6594 u116 116),Z2487,Z2487⟩⟩,⟨⟨Z295,Z4243,Z7779,Z295⟩,⟨Z935,Z5049,Z935,Z935⟩,⟨(R u117 Z1903 117),Z5736,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2668,Z6888,Z2668,Z2668⟩⟩,⟨⟨Z446,Z4379,Z446,Z446⟩,⟨Z1191,(R Z5322 u91 91),Z1191,Z1191⟩,⟨(R u100 Z2068 100),(R Z5974 u68 68),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7035,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z641,Z4561,Z641,Z641⟩,⟨Z1484,(R Z5429 u91 91),Z1484,Z1484⟩,⟨Z2308,Z6294,Z2308,Z2308⟩,⟨Z3372,Z7334,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3967,(R (R Z7650 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R u76 Z802 76),(R Z4956 u91 91),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1736 u36 36),(R Z5599 u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2515 57),Z6674,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4284,Z7845,(R u71 Z318 71)⟩,⟨Z1025,(R Z5219 u91 91),Z1025,Z1025⟩,⟨Z1954,Z5766,Z1954,Z1954⟩,⟨(R u63 Z2830 63),Z6912,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u76 Z477 76),Z4411,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1271 121),Z5347,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),Z6042,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z7146,Z3071,Z3071⟩⟩,⟨⟨Z679,(R Z4595 u107 107),Z679,Z679⟩,⟨(R u126 Z1545 126),(R Z5461 u91 91),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2346 u125 125),Z6370,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3430,Z7367,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4091,(R Z7701 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R u65 Z851 65),Z4984,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1776,(R Z5622 u107 107),Z1776,Z1776⟩,⟨Z2576,(R Z6758 u68 68),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z335 7),Z4306,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,Z5265,Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z5796 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2885,Z6950,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z520 76),Z4444,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1337,Z5379,Z1337,Z1337⟩,⟨Z2183,(R Z6130 u28 28),Z2183,Z2183⟩,⟨(R u126 Z3205 126),(R Z7242 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z703,Z4631,Z703,Z703⟩,⟨Z1582,(R Z5482 u91 91),Z1582,Z1582⟩,⟨(R u63 Z2404 63),Z6438,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3505,(R (R Z7442 u88 88) u116 116),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R (R Z7529 u28 28) u116 116),(R u1 Z18 1)⟩,⟨(R u71 Z748 71),Z4684,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1654 u88 88),Z5516,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2454,(R Z6538 u28 28),Z2454,Z2454⟩⟩,⟨⟨Z270,Z4212,(R Z7750 u28 28),Z270⟩,⟨(R u84 Z901 84),Z5030,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u116 116),Z5714,(R (R u100 (R Z1869 u68 68) 100) u116 116),(R (R u100 (R Z1869 u68 68) 100) u116 116)⟩,⟨Z2652,(R Z6863 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z401 1),(R Z4345 u91 91),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1141 7),Z5301,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,Z5841,Z2044,Z2044⟩,⟨(R u121 Z2949 121),Z7002,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z615,Z4532,Z615,Z615⟩,⟨(R u84 Z1438 84),Z5409,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6222,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3322,Z7287,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,Z7615,(R u65 Z34 65)⟩,⟨(R u76 Z785 76),Z4938,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1700 65),Z5560,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,(R Z6622 u116 116),Z2495,Z2495⟩⟩,⟨⟨(R u7 Z302 7),(R Z4254 u91 91),Z7791,(R u7 Z302 7)⟩,⟨Z943,(R Z5199 u107 107),Z943,Z943⟩,⟨(R u117 Z1914 117),Z5744,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6892,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z458,(R Z4386 u107 107),Z458,Z458⟩,⟨(R Z1203 u20 20),Z5329,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2072,(R (R Z5990 u28 28) u68 68),Z2072,Z2072⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7048,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z649,Z4567,Z649,Z649⟩,⟨(R Z1496 u125 125),(R Z5435 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6310 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3382,Z7339,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4060,Z7661,(R u65 Z70 65)⟩,⟨(R u1 Z814 1),(R Z4960 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5606,Z1743,Z1743⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6694 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4288,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1047 u53 53),Z5228,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1965,Z5772,Z1965,Z1965⟩,⟨(R u63 Z2842 63),(R Z6921 u88 88),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u76 Z481 76),Z4427,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1288,(R Z5364 u107 107),Z1288,Z1288⟩,⟨(R u121 Z2128 121),(R Z6062 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7162,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z687,(R Z4603 u107 107),Z687,Z687⟩,⟨Z1554,(R Z5466 u91 91),Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z6386,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,Z7384,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4099,(R Z7720 u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨Z859,Z5009,Z859,Z859⟩,⟨(R Z1787 u36 36),Z5627,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6776 u68 68),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4316 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5270,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1997 7),(R Z5802 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6965,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z576 76),Z4450,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1353,(R Z5384 u107 107),Z1353,Z1353⟩,⟨Z2188,Z6146,Z2188,Z2188⟩,⟨(R u63 Z3231 63),(R Z7253 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z710 7),Z4643,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1603 u127 127),(R Z5488 u91 91),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u63 Z2409 63),(R Z6454 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3521,Z7458,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,Z7572,(R u65 Z22 65)⟩,⟨Z758,Z4699,Z758,Z758⟩,⟨(R Z1658 u88 88),Z5539,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2472,(R Z6554 u28 28),Z2472,Z2472⟩⟩,⟨⟨Z287,Z4224,(R (R Z7757 u28 28) u116 116),Z287⟩,⟨(R u84 Z905 84),Z5036,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1873,(R Z5720 u107 107),Z1873,Z1873⟩,⟨Z2658,(R Z6870 u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z422 65),(R Z4351 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R Z5313 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2056 u36 36),Z5855,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2955 121),Z7016,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z625,Z4547,Z625,Z625⟩,⟨Z1461,(R Z5420 u91 91),Z1461,Z1461⟩,⟨(R u100 Z2282 100),(R Z6250 u88 88),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3327,Z7295,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R Z7621 u116 116),(R u1 Z38 1)⟩,⟨(R u76 Z791 76),Z4944,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1706,Z5566,Z1706,Z1706⟩,⟨Z2501,Z6638,Z2501,Z2501⟩⟩,⟨⟨(R u7 Z307 7),Z4263,(R Z7828 u116 116),(R u7 Z307 7)⟩,⟨(R Z969 u91 91),Z5206,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1928,(R Z5754 u107 107),Z1928,Z1928⟩,⟨(R u117 Z2761 117),Z6896,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z462 u12 12),Z4392,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1239 57),Z5337,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2076,(R Z6006 u68 68),Z2076,Z2076⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7076,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z653,Z4580,Z653,Z653⟩,⟨(R u126 Z1530 126),(R Z5440 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2330,Z6326,Z2330,Z2330⟩,⟨Z3388,(R Z7347 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4067,Z7675,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z827 1),Z4966,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1751 100),Z5611,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2547 121),(R Z6713 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4293,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1054,Z5242,Z1054,Z1054⟩,⟨(R Z1975 u118 118),Z5780,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2854 117),Z6926,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z485,(R Z4433 u107 107),Z485,Z485⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5368,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2140,Z6082,Z2140,Z2140⟩,⟨(R Z3118 u116 116),Z7183,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z692,(R Z4613 u107 107),Z692,Z692⟩,⟨(R u63 Z1560 63),(R Z5471 u91 91),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2390 126),Z6402,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,Z7391,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4113,(R Z7724 u88 88),(R u71 (R u65 Z221 65) 71)⟩,⟨Z881,Z5014,Z881,Z881⟩,⟨(R u100 Z1792 100),Z5633,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6820 u68 68),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4330 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1108,(R Z5278 u107 107),Z1108,Z1108⟩,⟨(R u71 Z2012 71),(R Z5814 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2925 u116 116) u118 118),Z6973,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z584 76),Z4459,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1360,Z5390,Z1360,Z1360⟩,⟨Z2198,Z6166,Z2198,Z2198⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7261,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z719 7),Z4652,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,(R Z5494 u91 91),Z1614,Z1614⟩,⟨(R u63 Z2415 63),(R Z6486 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3545,Z7475,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3551,(R Z7488 u116 116),(R u1 Z7 1)⟩,⟨(R u71 Z733 71),Z4663,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1633,(R Z5506 u91 91),Z1633,Z1633⟩,⟨Z2431,(R Z6510 u88 88),Z2431,Z2431⟩⟩,⟨⟨Z262,Z4192,(R Z7734 u28 28),Z262⟩,⟨(R Z887 u20 20),(R Z5021 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1846 100),Z5641,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2620,(R (R Z6841 u28 28) u68 68),Z2620,Z2620⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R (R Z4336 u91 91) u107 107),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨(R Z1127 u118 118),Z5285,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2021 71),Z5825,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),(R Z6986 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4515,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R (R Z1366 u28 28) u155 155),Z5397,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R Z2212 u171 171),(R Z6190 u88 88),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨(R u126 Z3305 126),(R Z7276 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3694,(R Z7594 u28 28),(R u65 Z27 65)⟩,⟨Z773,Z4723,Z773,Z773⟩,⟨(R u1 Z1674 1),Z5546,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2482,Z6574,Z2482,Z2482⟩⟩,⟨⟨Z292,Z4235,(R Z7767 u28 28),Z292⟩,⟨Z910,Z5044,Z910,Z910⟩,⟨Z1899,Z5732,Z1899,Z1899⟩,⟨(R Z2663 u116 116),Z6885,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4363 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R Z5319 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2062 100),(R Z5962 u68 68),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z2963 121),Z7024,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z632,Z4557,Z632,Z632⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5425 u91 91),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u76 Z2287 76),Z6270,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3355,Z7326,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R Z7634 u88 88),(R u1 Z43 1)⟩,⟨Z799,Z4950,Z799,Z799⟩,⟨Z1731,Z5578,Z1731,Z1731⟩,⟨Z2506,Z6662,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z315 7),(R Z4278 u107 107),(R Z7835 u116 116),(R u7 Z315 7)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116),(R Z5214 u91 91),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5761,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6901,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z472,Z4403,Z472,Z472⟩,⟨(R u57 Z1250 57),Z5344,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2095 57),(R Z6026 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R Z7131 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4591 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1541 126),(R Z5457 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2342 u125 125),Z6354,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3425,(R Z7359 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4086 u107 107),(R (R (R Z7695 u28 28) u88 88) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z845 65),Z4976,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,(R Z5618 u107 107),Z1756,Z1756⟩,⟨Z2563,(R Z6742 u68 68),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z332 71),Z4303,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u117 Z1067 117),Z5261,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1986 7),(R Z5791 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2876 u127 127),Z6938,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4440,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1328,Z5375,Z1328,Z1328⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6118,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3200 126),Z7220,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z700,Z4624,Z700,Z700⟩,⟨(R u63 Z1572 63),(R (R Z5478 u91 91) u107 107),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2401,Z6426,Z2401,Z2401⟩,⟨Z3500,Z7428,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,Z7506,(R u1 Z15 1)⟩,⟨(R u71 Z742 71),Z4667,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1642,Z5513,Z1642,Z1642⟩,⟨(R Z2451 u127 127),(R (R Z6526 u88 88) u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z267,Z4204,(R (R Z7739 u28 28) u116 116),Z267⟩,⟨Z895,(R Z5026 u107 107),Z895,Z895⟩,⟨(R u100 (R Z1866 u68 68) 100),(R Z5708 u107 107),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨(R Z2634 u179 179),(R Z6850 u68 68),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4342 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1135 7),Z5296,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2032,Z5835,Z2032,Z2032⟩,⟨(R u57 Z2946 57),(R Z6997 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4524,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u84 Z1435 84),Z5403,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2245,Z6206,Z2245,Z2245⟩,⟨Z3318,Z7280,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R Z7603 u116 116),(R u65 Z31 65)⟩,⟨Z782,Z4934,Z782,Z782⟩,⟨(R u65 Z1694 65),(R Z5553 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2488,Z6602,Z2488,Z2488⟩⟩,⟨⟨Z296,Z4245,(R Z7780 u116 116),Z296⟩,⟨(R Z938 u20 20),Z5054,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1905 117),Z5738,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2671,Z6889,Z2671,Z2671⟩⟩,⟨⟨Z447,Z4382,Z447,Z447⟩,⟨Z1196,(R Z5324 u91 91),Z1196,Z1196⟩,⟨(R u100 Z2069 100),(R Z5978 u68 68),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7036 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z644,Z4562,Z644,Z644⟩,⟨Z1487,(R Z5432 u91 91),Z1487,Z1487⟩,⟨Z2310,Z6298,Z2310,Z2310⟩,⟨Z3373,Z7335,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4055,Z7652,(R u65 Z67 65)⟩,⟨(R u76 Z803 76),(R (R Z4957 u91 91) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u100 Z1739 100),Z5601,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2516 57),(R Z6682 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4285,(R Z7846 u116 116),(R u71 Z319 71)⟩,⟨Z1028,(R Z5220 u91 91),Z1028,Z1028⟩,⟨Z1957,Z5768,Z1957,Z1957⟩,⟨Z2831,Z6916,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z478 76),Z4412,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1279 121),Z5349,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z6046,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3079,Z7158,Z3079,Z3079⟩⟩,⟨⟨Z680,(R Z4596 u107 107),Z680,Z680⟩,⟨(R u126 Z1546 126),(R Z5462 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2347 u125 125),Z6374,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3441,Z7371,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4092,(R Z7706 u88 88),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u65 Z853 65),Z4988,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1777,(R Z5623 u107 107),Z1777,Z1777⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6761 u68 68),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z336 7),Z4307,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1079,Z5266,Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5797 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,Z6959,Z2888,Z2888⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4446,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1338,Z5380,Z1338,Z1338⟩,⟨Z2185,Z6134,Z2185,Z2185⟩,⟨(R u126 Z3206 126),(R Z7248 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z704,Z4632,Z704,Z704⟩,⟨(R Z1600 u91 91),(R Z5483 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2406,(R Z6442 u116 116),Z2406,Z2406⟩,⟨Z3506,(R Z7443 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,Z7533,(R u65 Z19 65)⟩,⟨(R u71 Z749 71),Z4685,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1655,Z5518,Z1655,Z1655⟩,⟨Z2459,(R Z6542 u28 28),Z2459,Z2459⟩⟩,⟨⟨Z271,Z4216,(R Z7751 u28 28),Z271⟩,⟨(R u84 Z902 84),Z5031,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u116 116),Z5715,(R (R u100 (R Z1870 u68 68) 100) u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116)⟩,⟨Z2655,(R Z6864 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z415 65),(R Z4346 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z5304,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2045,Z5844,Z2045,Z2045⟩,⟨(R u121 Z2951 121),Z7003,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z618,Z4535,Z618,Z618⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5410,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6226 u116 116),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3323,(R Z7288 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z7618,Z35⟩,⟨Z787,Z4939,Z787,Z787⟩,⟨(R u65 Z1701 65),Z5561,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2498,Z6626,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z304 7),(R Z4255 u91 91),(R Z7792 u116 116),(R u7 Z304 7)⟩,⟨(R u84 Z944 84),Z5200,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1919,Z5745,Z1919,Z1919⟩,⟨(R (R Z2691 u20 20) u36 36),Z6893,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z459,(R Z4387 u107 107),Z459,Z459⟩,⟨(R Z1205 u20 20),Z5332,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2073 100),(R Z5994 u68 68),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z3020 57),Z7056,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z650,Z4568,Z650,Z650⟩,⟨(R Z1497 u125 125),(R Z5436 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6314,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3384,Z7340,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4062 u91 91),Z7667,(R u65 Z71 65)⟩,⟨(R u1 Z817 1),(R Z4961 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R Z5608 u107 107),Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z6698,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4290,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1049 u53 53),Z5233,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1971 u118 118),Z5774,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u63 Z2843 63),(R Z6922 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u76 Z482 76),Z4430,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z5365,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R Z2131 u107 107),Z6070,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7176,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z689,(R Z4610 u107 107),Z689,Z689⟩,⟨(R u63 Z1557 63),(R Z5467 u91 91),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2384 126),Z6390,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3447,(R Z7386 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4100,(R (R Z7721 u88 88) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z864,Z5010,Z864,Z864⟩,⟨(R Z1788 u36 36),Z5629,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6787 u68 68),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4319 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5271,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z1998 u167 167),(R Z5804 u107 107),(R Z1998 u167 167),(R Z1998 u167 167)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6968,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z578 76),Z4451,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1355,(R Z5385 u107 107),Z1355,Z1355⟩,⟨Z2193,Z6150,Z2193,Z2193⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7254 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z713 7),Z4644,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5489 u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u63 Z2411 63),Z6458,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3522,Z7462,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R Z7582 u88 88),(R u65 Z23 65)⟩,⟨Z761,Z4700,Z761,Z761⟩,⟨Z1659,Z5540,Z1659,Z1659⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6558 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z288,Z4227,(R Z7758 u28 28),Z288⟩,⟨(R u84 Z906 84),Z5037,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1876,(R Z5722 u107 107),Z1876,Z1876⟩,⟨Z2659,(R Z6871 u68 68),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z424 65),(R Z4352 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),(R Z5314 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2057 100),Z5860,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2956 121),Z7019,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z626,Z4548,Z626,Z626⟩,⟨Z1464,(R Z5421 u91 91),Z1464,Z1464⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6254 u28 28),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3328,Z7299,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,Z7627,(R u1 Z39 1)⟩,⟨(R u76 Z795 76),Z4945,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1712,Z5567,Z1712,Z1712⟩,⟨Z2502,Z6642,Z2502,Z2502⟩⟩,⟨⟨(R u7 Z308 7),Z4264,Z7829,(R u7 Z308 7)⟩,⟨(R u84 Z998 84),(R Z5208 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1931,(R Z5755 u107 107),Z1931,Z1931⟩,⟨(R u117 Z2764 117),Z6897,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z464 u12 12),Z4394,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1242 57),Z5338,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2080,(R Z6010 u68 68),Z2080,Z2080⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7089,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z654,Z4582,Z654,Z654⟩,⟨(R u126 Z1533 126),(R Z5441 u91 91),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2332,Z6330,Z2332,Z2332⟩,⟨Z3390,(R Z7348 u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4071,(R Z7676 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z828 1),(R Z4970 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1752 100),Z5612,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2548 121),(R Z6715 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4295,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u117 Z1056 117),Z5244,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1976 u118 118),Z5781,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u117 Z2855 117),Z6929,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z486,(R Z4434 u107 107),Z486,Z486⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5370,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2145,Z6086,Z2145,Z2145⟩,⟨(R Z3119 u116 116),Z7185,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z693,(R Z4614 u107 107),Z693,Z693⟩,⟨(R u63 Z1562 63),(R (R Z5473 u91 91) u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u126 Z2391 126),(R Z6406 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,(R Z7395 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4114,(R Z7727 u88 88),(R u71 (R u65 Z231 65) 71)⟩,⟨Z882,Z5015,Z882,Z882⟩,⟨(R u100 Z1794 100),Z5635,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2613,(R Z6823 u68 68),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z344 7),(R Z4331 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1119,(R Z5279 u107 107),Z1119,Z1119⟩,⟨(R u71 Z2013 71),Z5817,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2926 u88 88) u116 116) u118 118),Z6975,(R (R (R Z2926 u88 88) u116 116) u118 118),(R (R (R Z2926 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z585 76),Z4461,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1361,Z5391,Z1361,Z1361⟩,⟨Z2202,Z6174,Z2202,Z2202⟩,⟨(R u126 Z3301 126),Z7262,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4653,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5496 u91 91),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u63 Z2418 63),(R (R Z6494 u28 28) u88 88),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3546,Z7476,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37679 ok37679)
