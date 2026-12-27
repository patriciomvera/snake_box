import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s24031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117009265149542484) (lf 57349) (lf 57349)) (node (lf 1515687) (lf 1116992771199778870) (lf 1515687) (lf 1515687)) (node (lf 119311039013001) (lf 7231889380094826070054) (lf 119311039013001) (lf 119311039013001)) (lf 16040911055)) (node (node (lf 1269899) (lf 12214599734) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 8634031101774372962380) (lf 16040583343) (lf 16040583343)) (lf 1712209) (lf 17249001711)) (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 9150666049822886068324) (lf 16711688377) (lf 16711688377)) (lf 16644776148) (lf 3326247)) (node (node (lf 10805829787) (lf 8855256909476329340980) (lf 10805829787) (lf 10805829787)) (node (lf 46734412161093) (lf 7674611223571009454092) (lf 46734412161093) (lf 46734412161093)) (lf 16577847527) (lf 16643981323))) (node (node (node (lf 1138823) (lf 136348502524000) (lf 1138823) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 1116994970223116346) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509461699) (lf 7010555475006696325162) (lf 129206509461699) (lf 129206509461699)) (lf 16174948529)) (node (node (lf 112710479093893) (lf 128655746220096) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460881) (lf 1080980466318360660) (lf 12953460881) (lf 12953460881)) (lf 941365585509941392) (lf 2105585)) (node (node (lf 14295670917) (lf 9150620974244193681436) (lf 14295670917) (lf 14295670917)) (node (lf 35738356244535) (lf 828750301493461000) (lf 35738356244535) (lf 35738356244535)) (lf 120410617757850) (lf 3227975)) (node (node (lf 10625756950164884652048) (lf 954862082821095476) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111747289221) (lf 6494019608349008805910) (lf 117111747289221) (lf 117111747289221)) (lf 16711983305) (lf 1116987274648551468))) (node (node (node (lf 9463472261) (lf 109961632350236) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1116998268757917760) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 7969903263730184568880) (lf 114912724082829) (lf 114912724082829)) (lf 1859763)) (node (node (lf 1433739) (lf 13690994764) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 9150666041026793046100) (lf 12550824083) (lf 12550824083)) (lf 48384216547396) (lf 3195149)) (node (node (lf 50031738740763) (lf 7527172396562072010796) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 909828288926007304) (lf 12819292319) (lf 12819292319)) (lf 53332220182560) (lf 3162463)) (node (node (lf 11476983971) (lf 9150611980239078457396) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 891813891624452122) (lf 127007486173379) (lf 127007486173379)) (lf 131407546245291) (lf 918836583665713163))) (node (node (node (lf 1237127) (lf 125355869110316) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 954873078608461896) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 936859785516154954) (lf 5302214727) (lf 5302214727)) (lf 2023655)) (node (node (lf 5435957257) (lf 15704342614) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322647) (lf 9150612001129799385178) (lf 135802505322647) (lf 135802505322647)) (lf 1777753) (lf 3195163)) (node (node (lf 18143888236557) (lf 1116987273641639980) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 7453160222693544607756) (lf 1597507) (lf 1597507)) (lf 1876069) (lf 11543863340)) (node (node (lf 15369412773) (lf 918834385984782390) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852041) (lf 828753601907441700) (lf 48933703852041) (lf 48933703852041)) (lf 15906676941) (lf 954875280517398604)))) (node (node (node (node (lf 548869) (lf 126450683002891) (lf 548869) (lf 548869)) (node (lf 12416491657) (lf 1026920777310273590) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 882806693175001126) (lf 1663051) (lf 1663051)) (lf 7584202832)) (node (node (lf 24740957921293) (lf 136351656640566) (lf 24740957921293) (lf 24740957921293)) (node (lf 62126769446957) (lf 1080976068271849548) (lf 62126769446957) (lf 62126769446957)) (lf 62128917192781) (lf 17248936127)) (node (node (lf 1728659) (lf 136355548954736) (lf 1728659) (lf 1728659)) (node (lf 34088820293674) (lf 1103500665089097736) (lf 34088820293674) (lf 34088820293674)) (lf 1794139) (lf 3178801)) (node (node (lf 10671579287) (lf 864790090944610356) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 7969786150348663422988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15503777959) (lf 1116978478823964700))) (node (node (node (lf 1204363) (lf 1080989262411497483) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 7822338327135587500096) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 936849888971980842) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 974899)) (node (node (lf 7526974222789667537028) (lf 116561655005256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 8855419056655101018196) (lf 3691421747) (lf 3691421747)) (lf 1080978823225868432) (lf 17248952513)) (node (node (lf 116560313335940) (lf 810742497369554988) (lf 116560313335940) (lf 116560313335940)) (node (lf 106115691405495) (lf 7969714090555602108424) (lf 106115691405495) (lf 106115691405495)) (lf 105784551419033653416149022) (lf 3162443)) (node (node (lf 106113677893777) (lf 9150539922645040398388) (lf 106113677893777) (lf 106113677893777)) (node (lf 7822338331541218279556) (lf 7453367393773962166294) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2040049) (lf 918833285130780683))) (node (node (node (lf 1155205) (lf 126454307012636) (lf 1155205) (lf 1155205)) (node (lf 24741830492172) (lf 1053947873035288640) (lf 24741830492172) (lf 24741830492172)) (node (lf 114912724033677) (lf 891817192172601406) (lf 114912724033677) (lf 114912724033677)) (lf 2007269)) (node (node (lf 1695879) (lf 14227783764) (lf 1695879) (lf 1695879)) (node (lf 434226) (lf 125351037239382) (lf 434226) (lf 434226)) (lf 5906276420) (lf 3326221)) (node (node (lf 85232590957989897410068490) (lf 900814489917128748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362584112) (lf 1071957875511640072) (lf 4362584112) (lf 4362584112)) (lf 6778806339) (lf 3342687)) (node (node (lf 15235113123) (lf 7527136373262611120182) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278150) (lf 828753601639006240) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1071986469458690250) (lf 900825483422728203))) (node (node (node (lf 1188959098322862084) (lf 105565196386356) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3154468903) (lf 1035937872303800392) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 999913478834339920) (lf 7449731143) (lf 7449731143)) (lf 8121139288)) (node (node (lf 9731940489) (lf 125358956118106) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 9150666044325327929434) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332287348809) (lf 3178785)) (node (node (lf 10537361549) (lf 1053936877919010860) (lf 10537361549) (lf 10537361549)) (node (lf 13356277955) (lf 6272586616372495335436) (lf 13356277955) (lf 13356277955)) (lf 6778552356) (lf 12886040640)) (node (node (lf 8412526040113556504708) (lf 954863182332723254) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 7969786163542802956324) (lf 110514274869385) (lf 110514274869385)) (lf 1957999) (lf 1053954470104891403)))) (node (node (node (node (lf 548883) (lf 1053962168901124186) (lf 548883) (lf 548883)) (node (lf 1450121) (lf 8486529194683838267446) (lf 1450121) (lf 1450121)) (node (lf 99739700883462732043010058) (lf 972878685722574886) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175194349)) (node (node (lf 80999653353768227677749252) (lf 131953878499386) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124835161333678096) (lf 1117004865827766348) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 101553901350691461298487312) (lf 16577716415)) (node (node (lf 12013756563) (lf 9150422815860589019164) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 134703463465030) (lf 105015911276699) (lf 105015911276699)) (lf 51683154018330) (lf 3309873)) (node (node (lf 14966579351) (lf 7822320306140008218676) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 972878683977744396) (lf 117111747289283) (lf 117111747289283)) (lf 1892581) (lf 981879285827190828))) (node (node (node (lf 1597587) (lf 1117019159478976523) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 954868680561950784) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 882806693846089776) (lf 44535388921925) (lf 44535388921925)) (lf 64877763379250)) (node (node (lf 385055) (lf 125357748158536) (lf 385055) (lf 385055)) (node (lf 12282405043) (lf 1053958868151566420) (lf 12282405043) (lf 12282405043)) (lf 6107619411) (lf 3350935)) (node (node (lf 10256632915856606773254) (lf 7527091331768779194412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691372703) (lf 828753600028393480) (lf 106115691372703) (lf 106115691372703)) (lf 122610177917086) (lf 3211601)) (node (node (lf 105563922071696) (lf 981883681256456244) (lf 105563922071696) (lf 105563922071696)) (node (lf 8412670172896167501956) (lf 7674755344256643710998) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1925227) (lf 1053941278180196404))) (node (node (node (lf 1613957) (lf 98967589650476) (lf 1613957) (lf 1613957)) (node (lf 130304007577741) (lf 8855464081656258527296) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 972885284000301124) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121147495)) (node (node (lf 7600842271574581133446) (lf 126458065109076) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148170917) (lf 1053967664244621398) (lf 12148170917) (lf 12148170917)) (lf 14564368581) (lf 3260687)) (node (node (lf 120409073885339) (lf 8043735273822407524396) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691323553) (lf 7969876220142187741192) (lf 106115691323553) (lf 106115691323553)) (lf 15369789635) (lf 3252619)) (node (node (lf 10773132750418740527108) (lf 864791190456238134) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964805) (lf 972878685319921696) (lf 48933166964805) (lf 48933166964805)) (lf 1071985919098699946) (lf 1026926274868150283))) (node (node (node (lf 13490069641) (lf 12080382004) (lf 13490069641) (lf 13490069641)) (node (lf 11879702699) (lf 1026930672914923592) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 7969885260326791331908) (lf 14966989007) (lf 14966989007)) (lf 16712130777)) (node (node (lf 10805715081) (lf 15301640288) (lf 10805715081) (lf 10805715081)) (node (lf 12416639157) (lf 1053968763756265568) (lf 12416639157) (lf 12416639157)) (lf 66526963769429) (lf 3326241)) (node (node (lf 2214846491) (lf 9150611975841031946284) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 828752500785184780) (lf 13624729795) (lf 13624729795)) (lf 15906676901) (lf 1106006)) (node (node (lf 12282290339) (lf 8486457137089800208438) (lf 12282290339) (lf 12282290339)) (node (lf 119310502125705) (lf 936849888569327652) (lf 119310502125705) (lf 119310502125705)) (lf 132507192090855) (lf 116557561380948)))) (node (node (node (node (lf 1138821) (lf 125353654517856) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 9150666024534118629430) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410282221763) (lf 7674737338654227218470) (lf 120410282221763) (lf 120410282221763)) (lf 132507191877809)) (node (node (lf 95118293082253) (lf 12885606464) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460909) (lf 981901273039814740) (lf 12953460909) (lf 12953460909)) (lf 132505178579145) (lf 140753998954686)) (node (node (lf 14295670931) (lf 9150539909450900865052) (lf 14295670931) (lf 14295670931)) (node (lf 104466155454618) (lf 828739306377019400) (lf 104466155454618) (lf 104466155454618)) (lf 122610245001371) (lf 3227973)) (node (node (lf 35736342749213) (lf 9150485879449511854132) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840344261) (lf 7969885229540465754124) (lf 125907840344261) (lf 125907840344261)) (lf 1892553) (lf 1026915279751708683))) (node (node (node (lf 2483101701) (lf 1117024658043895920) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 8855392024062220468288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 43985633099844) (lf 972878686393663536) (lf 43985633099844) (lf 43985633099844)) (lf 2023651)) (node (node (lf 1302673) (lf 136352864600136) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 8855473099850629562452) (lf 12550856883) (lf 12550856883)) (lf 14698569923) (lf 3260681)) (node (node (lf 100066162565254) (lf 9150404810258172526636) (lf 100066162565254) (lf 100066162565254)) (node (lf 12819325111) (lf 828759097586614280) (lf 12819325111) (lf 12819325111)) (lf 53332287299617) (lf 3342673)) (node (node (lf 2886000675) (lf 1053941275965521972) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 828752501724708890) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 60480320782378) (lf 100064886964278))) (node (node (node (lf 188423) (lf 116559775957036) (lf 188423) (lf 188423)) (node (lf 1062946280693907596) (lf 9150666030031676768320) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465227) (lf 936857586492899398) (lf 5436465227) (lf 5436465227)) (lf 7986798647)) (node (node (lf 3288473613) (lf 14630469718) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1117021358502264918) (lf 34638307581975) (lf 34638307581975)) (lf 48934106488855) (lf 3227927)) (node (node (lf 8043492070650799079562) (lf 9150539918246993887276) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231119024) (lf 5682272791614206427148) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15504007331) (lf 9060401163)) (node (node (lf 125906229436579) (lf 900819986804178998) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964745) (lf 7674737335355692335136) (lf 48933166964745) (lf 48933166964745)) (lf 15906726061) (lf 109960223260744))) (node (node (node (lf 221195) (lf 109963377180726) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 9150639012831959007304) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 7969930299621600002122) (lf 16040714443) (lf 16040714443)) (lf 9445854497302812229816)) (node (node (lf 14027071633) (lf 16643981408) (lf 14027071633) (lf 14027071633)) (node (lf 16711622839) (lf 1117024657037197408) (lf 16711622839) (lf 16711622839)) (lf 12691900403601495457864) (lf 3162407)) (node (node (lf 2080595991) (lf 7822239241346715402292) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 828753600296828940) (lf 15235375299) (lf 15235375299)) (lf 61029808136231) (lf 1138784)) (node (node (lf 8486322024707295297670) (lf 1026920777310191670) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270277) (lf 7969885242734605287460) (lf 14564270277) (lf 14564270277)) (lf 16175194319) (lf 1026937272601968724))))) (node (node (node (node (node (lf 90117) (lf 119856096297046) (lf 90117) (lf 90117)) (node (lf 1368201) (lf 981884780768084022) (lf 1368201) (lf 1368201)) (node (lf 14027399305) (lf 828759099599880230) (lf 14027399305) (lf 14027399305)) (lf 8855513644349823500462)) (node (node (lf 1400971) (lf 125356540198966) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 8855392030659290234956) (lf 1450033) (lf 1450033)) (lf 62128917192783) (lf 17249001695)) (node (node (lf 1237139) (lf 136354877866086) (lf 1237139) (lf 1237139)) (node (lf 1116998273120780468) (lf 9150666050922397696102) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 136354006204616) (lf 3162411)) (node (node (lf 10805829783) (lf 9150404814656219037748) (lf 10805829783) (lf 10805829783)) (node (lf 55530505183301) (lf 7969759128750899150860) (lf 55530505183301) (lf 55530505183301)) (lf 16040911047) (lf 16644137080))) (node (node (node (lf 1204359) (lf 136348770959456) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 9150611983537613340730) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 7969786166841337839658) (lf 129207314800843) (lf 129207314800843)) (lf 9445818464107209818288)) (node (node (lf 112711552835717) (lf 131954281152576) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174817457) (lf 1117009263874195540) (lf 16174817457) (lf 16174817457)) (lf 8855378520966094717072) (lf 2105537)) (node (node (lf 98966516678788) (lf 9150638988642703196188) (lf 98966516678788) (lf 98966516678788)) (node (lf 35738356244527) (lf 7231844327605877866504) (lf 35738356244527) (lf 35738356244527)) (lf 999919527894007962) (lf 3260743)) (node (node (lf 87046201075363972919820304) (lf 8043735278220454035508) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840311429) (lf 828755799991205910) (lf 125907840311429) (lf 125907840311429)) (lf 2040037) (lf 1116987274916986924))) (node (node (node (lf 1122437) (lf 116558702215196) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 981890278326222912) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 7969930285327948841008) (lf 130305886871749) (lf 130305886871749)) (lf 1728691)) (node (node (lf 1695883) (lf 125358016593996) (lf 1695883) (lf 1695883)) (node (lf 6863008549520194945170) (lf 119853210615894) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5906276434) (lf 3244301)) (node (node (lf 50031738707987) (lf 7822320301741961707564) (lf 50031738707987) (lf 50031738707987)) (node (lf 7084410014100092207262) (lf 936849886690279432) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1859683) (lf 3244383)) (node (node (lf 12013854883) (lf 9150639001836842729524) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 936849887898239002) (lf 927851487757353094) (lf 927851487757353094)) (lf 131407411962059) (lf 1026922976333217803))) (node (node (node (lf 1368199) (lf 126455380754476) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 8634031099575349706824) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 972888582535184458) (lf 6375989323) (lf 6375989323)) (lf 2023607)) (node (node (lf 3288604689) (lf 16107044950) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 9150621008329054142554) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332287348821) (lf 3244315)) (node (node (lf 2147721242) (lf 981879283209945132) (lf 2147721242) (lf 2147721242)) (node (lf 4765294659) (lf 7674521151578461880332) (lf 4765294659) (lf 4765294659)) (lf 6778798148) (lf 12080734260)) (node (node (lf 125906229502117) (lf 8486421108292781178934) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 828755800930730020) (lf 114912455614661) (lf 114912455614661)) (lf 15906676909) (lf 112159514869836)))) (node (node (node (node (lf 548871) (lf 128652189450326) (lf 548871) (lf 548871)) (node (lf 1515685) (lf 1053942375477149750) (lf 1515685) (lf 1515685)) (node (lf 50033081294923) (lf 891813892429758502) (lf 50033081294923) (lf 50033081294923)) (lf 7584202800)) (node (node (lf 42334217707533) (lf 109963645616186) (lf 42334217707533) (lf 42334217707533)) (node (lf 11215908654132681342992) (lf 9150566957436944203852) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 62128917192777) (lf 17248805055)) (node (node (lf 10403111059) (lf 8412490002516081475612) (lf 10403111059) (lf 10403111059)) (node (lf 34088820293658) (lf 134702523777060) (lf 34088820293658) (lf 34088820293658)) (lf 52232909840411) (lf 3211569)) (node (node (lf 12819095707) (lf 8412580087702768582708) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 882806691430170636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9076870067985174806694) (lf 810742494416699403))) (node (node (node (lf 1335435) (lf 1117018061242564708) (lf 1335435) (lf 1335435)) (node (lf 102816082649251) (lf 9150503900445091135552) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058124478226456714) (lf 972878685991010346) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 811091)) (node (node (lf 7527046280383705464964) (lf 13422477384) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 9150566961834990714964) (lf 3959857203) (lf 3959857203)) (lf 1728595) (lf 3187075)) (node (node (lf 954862087519223940) (lf 8412526040109193527340) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 106115691405487) (lf 8781370829800298774536) (lf 106115691405487) (lf 106115691405487)) (lf 12913153249393756454942) (lf 3195211)) (node (node (lf 88521290514576) (lf 98962489655348) (lf 88521290514576) (lf 88521290514576)) (node (lf 8412634141899923931268) (lf 7674728322658879438870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1974473) (lf 98962489376779))) (node (node (node (lf 11074117765) (lf 128653330300956) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 1116998268757999680) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 891820490707484740) (lf 130305886822541) (lf 130305886822541)) (lf 2007253)) (node (node (lf 1433759) (lf 119860995244116) (lf 1433759) (lf 1433759)) (node (lf 3557179428) (lf 128649974775894) (lf 3557179428) (lf 3557179428)) (lf 119311307530437) (lf 3162383)) (node (node (lf 102815008792731) (lf 918828888426643500) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362584096) (lf 7969849198544423469064) (lf 4362584096) (lf 4362584096)) (lf 7181492323) (lf 3162479)) (node (node (lf 8338730055520019054755) (lf 7822284278442500816950) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 7674593220167616217120) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1071986469458690218) (lf 918839882200645643))) (node (node (node (lf 9740205138888510980100) (lf 109963242962996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 1053952271081717832) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 999917876880851032) (lf 7449862223) (lf 7449862223)) (lf 991350)) (node (node (lf 10805715085) (lf 126458467762266) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 1035953265466703968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 66526963769431) (lf 3211553)) (node (node (lf 10805813389) (lf 1080958476085887020) (lf 10805813389) (lf 10805813389)) (node (lf 13624713411) (lf 6493947545257412608012) (lf 13624713411) (lf 13624713411)) (lf 15906676963) (lf 13422878792)) (node (node (lf 1368103) (lf 8043735279319965663286) (lf 1368103) (lf 1368103)) (node (lf 119311039013063) (lf 882806693040783396) (lf 119311039013063) (lf 119311039013063)) (lf 62129856929895) (lf 1080976068271767563)))) (node (node (node (node (lf 548899) (lf 1117012563415990362) (lf 548899) (lf 548899)) (node (lf 1515657) (lf 9150611981338590085174) (lf 1515657) (lf 1515657)) (node (lf 99740291179273090748661770) (lf 999900283486847014) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507192107185)) (node (node (lf 81000833945388945089052676) (lf 136351925076026) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 9150611993433217990732) (lf 11879702701) (lf 11879702701)) (lf 101553901350691461298454544) (lf 16040845503)) (node (node (lf 14161240211) (lf 9150449837458353291292) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 134704671424600) (lf 105015911211163) (lf 105015911211163)) (lf 50033282596890) (lf 3350935)) (node (node (lf 14966841503) (lf 900818887292551220) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 999900281742016524) (lf 125907840311491) (lf 125907840311491)) (lf 16712081639) (lf 94567060471852))) (node (node (node (lf 1597603) (lf 1117019160754192486) (lf 1597603) (lf 1597603)) (node (lf 8633859947400709554314) (lf 8412670166292385923136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 891813893100847152) (lf 44535388921869) (lf 44535388921869)) (lf 2023669)) (node (node (lf 81605370723245044590002182) (lf 126457259802696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550840499) (lf 1080980466318442580) (lf 12550840499) (lf 12550840499)) (lf 14698586323) (lf 3178761)) (node (node (lf 10256777031044682629126) (lf 7822239236948668891180) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575607) (lf 7305658325498614562824) (lf 12953575607) (lf 12953575607)) (lf 53332690018385) (lf 3244369)) (node (node (lf 1335331) (lf 8855419039062914973748) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 7969930271034297679894) (lf 1630279) (lf 1630279)) (lf 61030076604459) (lf 1080962874132037643))) (node (node (node (lf 13221798021) (lf 105564659515436) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 9150611986836148224064) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697804) (lf 999906881764573252) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8121147479)) (node (node (lf 1187857) (lf 128657088397396) (lf 1187857) (lf 1187857)) (node (lf 12416622757) (lf 1080989262411497558) (lf 12416622757) (lf 12416622757)) (lf 1098997070630109380) (lf 3293455)) (node (node (lf 120409073901723) (lf 954857685445673004) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288670369) (lf 7674737322161552801800) (lf 106115288670369) (lf 106115288670369)) (lf 15369789603) (lf 3187075)) (node (node (lf 10773348923200854310916) (lf 8633941017687197483062) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 7305793446681575456800) (lf 40136939708425) (lf 40136939708425)) (lf 16175177963) (lf 918844284475113544))) (node (node (node (lf 900799099506311300) (lf 131953475846196) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819243183) (lf 1053952271081799752) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 7969930296323065118788) (lf 16040730831) (lf 16040730831)) (lf 17249018073)) (node (node (lf 11879456905) (lf 15435874400) (lf 11879456905) (lf 11879456905)) (node (lf 136901614297269) (lf 1117019159478976608) (lf 136901614297269) (lf 136901614297269)) (lf 66526426865737) (lf 3195173)) (node (node (lf 2214846487) (lf 9150638997438796218412) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 7010501415318493364236) (lf 14161600707) (lf 14161600707)) (lf 15369543845) (lf 1138774)) (node (node (lf 15503515811) (lf 8855392018564662329398) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 972878685588357156) (lf 13490512009) (lf 13490512009)) (lf 16175194347) (lf 981901276328181844)))) (node (node (node (node (lf 1204357) (lf 126450683084811) (lf 1204357) (lf 1204357)) (node (lf 32438613270563) (lf 9150449853951027707962) (lf 32438613270563) (lf 32438613270563)) (node (lf 129206375243971) (lf 7969885243834116915238) (lf 129206375243971) (lf 129206375243971)) (lf 16175177937)) (node (node (lf 112710479126669) (lf 12885688384) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686289) (lf 116554675699796) (lf 11879686289) (lf 11879686289)) (lf 114912724066449) (lf 140753462083774)) (node (node (lf 12147990661) (lf 1116978477548617756) (lf 12147990661) (lf 12147990661)) (node (lf 104466155389082) (lf 7305586267904576503816) (lf 104466155389082) (lf 104466155389082)) (lf 122060489244874) (lf 3342661)) (node (node (lf 53330676293663) (lf 7822338320538517733428) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377215173) (lf 7969930265536739541004) (lf 125908377215173) (lf 125908377215173)) (lf 16712081637) (lf 1053936877918584843))) (node (node (node (lf 4630585349) (lf 1117024658312331376) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 9150539929242110165056) (lf 1417261) (lf 1417261)) (node (lf 43985633099788) (lf 7305793455477668479024) (lf 43985633099788) (lf 43985633099788)) (lf 2023635)) (node (node (lf 1433745) (lf 116561923440716) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 9150621005030519259220) (lf 12282388643) (lf 12282388643)) (lf 14698569875) (lf 3293449)) (node (node (lf 819742003734659206) (lf 9150422824656682041388) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819325103) (lf 7969786148149640167432) (lf 12819325103) (lf 12819325103)) (lf 53332622901328) (lf 3178841)) (node (node (lf 11476967587) (lf 1080962874132398132) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 828753601236353050) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 58830449360938) (lf 981884783385329718))) (node (node (node (lf 319495) (lf 11543429164) (lf 319495) (lf 319495)) (node (lf 1062944631225090188) (lf 7822338331533634011208) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465223) (lf 972886383511928902) (lf 5436465223) (lf 5436465223)) (lf 7986667575)) (node (node (lf 5435957261) (lf 786518) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 1117024657037197398) (lf 105015777091735) (lf 105015777091735)) (lf 47834326425623) (lf 3277079)) (node (node (lf 8043618172539944263818) (lf 981879282807259180) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1153027620231119008) (lf 6272568601973985820684) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 15772442819) (lf 9060483083)) (node (node (lf 12148121765) (lf 8043681236124437119030) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852101) (lf 7969885240535582031904) (lf 48933703852101) (lf 48933703852101)) (lf 16175177957) (lf 109957605818379))) (node (node (node (lf 352267) (lf 116560447045686) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 9150666034429723279432) (lf 16040452267) (lf 16040452267)) (lf 14966972615) (lf 2105589)) (node (node (lf 14027202705) (lf 126459138850916) (lf 14027202705) (lf 14027202705)) (node (lf 12953526453) (lf 8855473108646722584676) (lf 12953526453) (lf 12953526453)) (lf 136903762026697) (lf 3211559)) (node (node (lf 6375596059) (lf 819754093999734836) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 828755799320117260) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 531485236082262086) (lf 15436144742)) (node (node (lf 11879637157) (lf 1035927976699150390) (lf 11879637157) (lf 11879637157)) (node (lf 119310502109321) (lf 7969930278730879074340) (lf 119310502109321) (lf 119310502109321)) (lf 16175194287) (lf 1035944469373550603))))) (node (node (node (node (node (lf 155653) (lf 9060483158) (lf 155653) (lf 155653)) (node (lf 11879620745) (lf 8855419040162426601526) (lf 11879620745) (lf 11879620745)) (node (lf 14564270217) (lf 7969786164642314584102) (lf 14564270217) (lf 14564270217)) (lf 1974385)) (node (node (lf 1663115) (lf 126456051843126) (lf 1663115) (lf 1663115)) (node (lf 35737416622125) (lf 9150539935839179931724) (lf 35737416622125) (lf 35737416622125)) (lf 53331750395977) (lf 17249001663)) (node (node (lf 1269907) (lf 131957099724906) (lf 1269907) (lf 1269907)) (node (lf 1531963) (lf 9150666053121420951658) (lf 1531963) (lf 1531963)) (lf 16644776136) (lf 3195179)) (node (node (lf 12819112095) (lf 7379562419573154644020) (lf 12819112095) (lf 12819112095)) (node (lf 55531042054213) (lf 828759097855049740) (lf 55531042054213) (lf 55531042054213)) (lf 16040911015) (lf 954848892238331932))) (node (node (node (lf 1335431) (lf 1035953265466703883) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 9150666026733141884986) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314768067) (lf 891813892698193962) (lf 129207314768067) (lf 129207314768067)) (lf 974947)) (node (node (lf 112711552966797) (lf 136352327729216) (lf 112711552966797) (lf 112711552966797)) (node (lf 8855301943827497320592) (lf 981901273442500692) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1080978823360118928) (lf 17249018097)) (node (node (lf 116558702723204) (lf 9150666010240467468316) (lf 116558702723204) (lf 116558702723204)) (node (lf 34638576148527) (lf 7305631303900850290696) (lf 34638576148527) (lf 34638576148527)) (lf 1826911) (lf 3293511)) (node (node (lf 10625756967207516225552) (lf 954862083492184116) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377182341) (lf 7969786155846221561878) (lf 125908377182341) (lf 125908377182341)) (lf 1876169) (lf 819754097556504628))) (node (node (node (lf 11074084997) (lf 10469687324) (lf 11074084997) (lf 11074084997)) (node (lf 26391299309604) (lf 9150566950839874437184) (lf 26391299309604) (lf 26391299309604)) (node (lf 112713566560397) (lf 8191327243009885143088) (lf 112713566560397) (lf 112713566560397)) (lf 1108019663920054450)) (node (node (lf 1302663) (lf 131955086458956) (lf 1302663) (lf 1302663)) (node (lf 1482805) (lf 1026940568519524438) (lf 1482805) (lf 1482805)) (lf 48384216547396) (lf 3260685)) (node (node (lf 85232590831888008332066826) (lf 900814489246040108) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 972878683709308936) (lf 1581121) (lf 1581121)) (lf 6913040483) (lf 3277151)) (node (node (lf 15235080355) (lf 9150666023434607001652) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 972878684917268506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407411962027) (lf 1053944576715079738))) (node (node (node (lf 1630343) (lf 131952938975276) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 9150539933640156676168) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 999910180299456586) (lf 7449731147) (lf 7449731147)) (lf 16577781943)) (node (node (lf 5436088337) (lf 16643981398) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 8855491117547673960538) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 48934106603593) (lf 3277083)) (node (node (lf 2147721228) (lf 9150566939844758159404) (lf 2147721228) (lf 2147721228)) (node (lf 5033730115) (lf 6051225687487578062860) (lf 5033730115) (lf 5033730115)) (lf 6778798116) (lf 12214951990)) (node (node (lf 125905692565637) (lf 8855355989767643299894) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125765) (lf 7969759141945038684196) (lf 119310502125765) (lf 119310502125765)) (lf 15906480301) (lf 1026932871938015243)))) (node (node (node (node (lf 155659) (lf 136348502523990) (lf 155659) (lf 155659)) (node (lf 1351817) (lf 1080963973644025910) (lf 1351817) (lf 1351817)) (node (lf 50032947060803) (lf 909828290939273254) (lf 50032947060803) (lf 50032947060803)) (lf 62129789599792)) (node (node (lf 42334217674757) (lf 12482953274) (lf 42334217674757) (lf 42334217674757)) (node (lf 11216124826914795126800) (lf 1026932871938179148) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 101553310987325458780586000) (lf 16577847519)) (node (node (lf 12013723795) (lf 9150359765465805717532) (lf 12013723795) (lf 12013723795)) (node (lf 32438948806682) (lf 134702523793446) (lf 32438948806682) (lf 32438948806682)) (lf 51683154083914) (lf 3244337)) (node (node (lf 14966579355) (lf 8633941016587685855284) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 909828289194442764) (lf 112713432342723) (lf 112713432342723)) (lf 16175128805) (lf 918828887084204043))) (node (node (node (lf 1597579) (lf 1053968763756265483) (lf 1597579) (lf 1597579)) (node (lf 129204361715875) (lf 954868679890862144) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058124478159274122) (lf 7305793452179133595690) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 811059)) (node (node (lf 7527046286980976582794) (lf 119860189937736) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3557187603) (lf 1026937269984690260) (lf 3557187603) (lf 3557187603)) (lf 5839167571) (lf 3195139)) (node (node (lf 116560313417860) (lf 8633886968994110799916) (lf 116560313417860) (lf 116560313417860)) (node (lf 106115691405471) (lf 828752500516749320) (lf 106115691405471) (lf 106115691405471)) (lf 14967070927) (lf 3244363)) (node (node (lf 105563922088092) (lf 1080962874132316212) (lf 105563922088092) (lf 105563922088092)) (node (lf 8412670170696942895236) (lf 7674737329858134196246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2040009) (lf 1026919677798285323))) (node (node (node (lf 13221601413) (lf 131951865233436) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 8486529200181396406336) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027697860) (lf 909834889216999492) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2007221)) (node (node (lf 1695903) (lf 14227865684) (lf 1695903) (lf 1695903)) (node (lf 434212) (lf 131948912312406) (lf 434212) (lf 434212)) (lf 14564368595) (lf 3211535)) (node (node (lf 120407194837147) (lf 8855355984270085161004) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362469408) (lf 7305793433487435923464) (lf 4362469408) (lf 4362469408)) (lf 15504023779) (lf 3285391)) (node (node (lf 1351717) (lf 864791189785149494) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 882806692772347936) (lf 1646665) (lf 1646665)) (lf 1071986469458493610) (lf 981890281211904064))) (node (node (node (lf 9740205138888510980100) (lf 116560312827956) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 1117002666804428872) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1071975470918910040) (lf 14027448523) (lf 14027448523)) (lf 8121139288)) (node (node (lf 11879456909) (lf 131956025983066) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 1080989262411497568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 66526426882121) (lf 3244321)) (node (node (lf 87971467575436) (lf 1116987273641721900) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161584323) (lf 828747003226963980) (lf 14161584323) (lf 14161584323)) (lf 15369789637) (lf 13691314252)) (node (node (lf 10846928735012479320070) (lf 954863183003811894) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027399367) (lf 891813892295540772) (lf 14027399367) (lf 14027399367)) (lf 62129856897071) (lf 1117004867103031372)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117012563684425818) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828759099600830600) (lf 8855491097756464660534) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 113813212455107) (lf 1071957877524906022) (lf 113813212455107) (lf 113813212455107)) (lf 16175194321)) (node (node (lf 81000834017446539126980612) (lf 109964048269376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 9150639015030982262860) (lf 106114751783085) (lf 106114751783085)) (lf 114912858317001) (lf 140753999085790)) (node (node (lf 12147990675) (lf 900805693153017884) (lf 12147990675) (lf 12147990675)) (node (lf 102816351084699) (lf 1103500669115629636) (lf 102816351084699) (lf 102816351084699)) (lf 122610245066955) (lf 3178821)) (node (node (lf 8191210140627843104918) (lf 900818887963639860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182403) (lf 7674728317161321299980) (lf 125908377182403) (lf 125908377182403)) (lf 1974503) (lf 94564442800139))) (node (node (node (lf 7158066364012550996100) (lf 1080992560946429963) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695816810634) (lf 8486457142587358347328) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 42336231399437) (lf 909828291610361904) (lf 42336231399437) (lf 42336231399437)) (lf 2007267)) (node (node (lf 1187979) (lf 128656283091016) (lf 1187979) (lf 1187979)) (node (lf 12148170915) (lf 1117009263874277460) (lf 12148170915) (lf 12148170915)) (lf 14295916739) (lf 3211529)) (node (node (lf 86871553228934) (lf 819749695953223724) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953575599) (lf 7969741112153366380552) (lf 12953575599) (lf 12953575599)) (lf 53332690018337) (lf 3260753)) (node (node (lf 2617548835) (lf 9150566944242804670516) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 6272631660065350516762) (lf 56630151028807) (lf 56630151028807)) (lf 60480320979018) (lf 1116991672963498036))) (node (node (node (lf 1105927) (lf 109962706092076) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 9150620994035402981440) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062962225558880396) (lf 1071964475802632260) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121147447)) (node (node (lf 1140957193) (lf 131955623329876) (lf 1140957193) (lf 1140957193)) (node (lf 1098979476296319140) (lf 1117018059967332438) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 52232775721031) (lf 3326223)) (node (node (lf 120409073868947) (lf 8486457131592242069548) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197630113) (lf 7969885227341442498568) (lf 141300197630113) (lf 141300197630113)) (lf 15772475619) (lf 3219847)) (node (node (lf 12148056227) (lf 7527172402059630149686) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852103) (lf 7674728328156437577760) (lf 48933703852103) (lf 48933703852103)) (lf 15906726117) (lf 954873081494143048))) (node (node (node (lf 1138699) (lf 136351522422836) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 1117002666804510792) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 7969930297422576746566) (lf 13893198023) (lf 13893198023)) (lf 17249018041)) (node (node (lf 14026940553) (lf 15704342624) (lf 14026940553) (lf 14026940553)) (node (lf 12953526455) (lf 1080992560946430048) (lf 12953526455) (lf 12953526455)) (lf 66526963769417) (lf 3227941)) (node (node (lf 4228128799) (lf 7379517383576880857140) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 7969732107153134878732) (lf 15235342531) (lf 15235342531)) (lf 9003074083391570215076) (lf 14630871130)) (node (node (lf 12282355879) (lf 9150539923744552026166) (lf 12282355879) (lf 12282355879)) (node (lf 14027399365) (lf 7969876235535350530084) (lf 14027399365) (lf 14027399365)) (lf 132507192090831) (lf 116557293027412)))) (node (node (node (node (lf 1335429) (lf 128649974775819) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 900822185827434554) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 7969930279830390702118) (lf 129207314784459) (lf 129207314784459)) (lf 16175177905)) (node (node (lf 112711552868493) (lf 125357211287616) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 1026937269984608340) (lf 16174686381) (lf 16174686381)) (lf 132505178579089) (lf 135255903944894)) (node (node (lf 14295474309) (lf 1116978477548699676) (lf 14295474309) (lf 14295474309)) (node (lf 102816283967642) (lf 7969669054559328321544) (lf 102816283967642) (lf 102816283967642)) (lf 122060489244826) (lf 3162439)) (node (node (lf 53330676293661) (lf 918833286473154612) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853765) (lf 828752501456273430) (lf 117111478853765) (lf 117111478853765)) (lf 16175112393) (lf 1080958476085461003))) (node (node (node (lf 2483134469) (lf 94568469331996) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 981890277923536960) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 7969876242132420296752) (lf 114912724082885) (lf 114912724082885)) (lf 2023603)) (node (node (lf 1695889) (lf 13690912844) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 8855491114249139077204) (lf 12282388627) (lf 12282388627)) (lf 981901281160872082) (lf 3326217)) (node (node (lf 1269787) (lf 7822284272944942678060) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 882806691161735176) (lf 12819325087) (lf 12819325087)) (lf 53332622901280) (lf 3277145)) (node (node (lf 12013838499) (lf 1116991671688233012) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 828755800259641370) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407546245347) (lf 981884783653765174))) (node (node (node (lf 581639) (lf 119858310889516) (lf 581639) (lf 581639)) (node (lf 1062946280693858444) (lf 918844281589432392) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376005711) (lf 999907981276201030) (lf 6376005711) (lf 6376005711)) (lf 2040055)) (node (node (lf 2214731785) (lf 15301640278) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 1053962166686449754) (lf 105015642841255) (lf 105015642841255)) (lf 52232641372183) (lf 3326231)) (node (node (lf 8043618172539877081226) (lf 94564443144236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027620231053472) (lf 828744804203675660) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 15772442787) (lf 136348770959367)) (node (node (lf 15369347237) (lf 900819987475267638) (lf 15369347237) (lf 15369347237)) (node (lf 44535120437257) (lf 8781541979780278698016) (lf 44535120437257) (lf 44535120437257)) (lf 16175177933) (lf 1117002667811340360))) (node (node (node (lf 614411) (lf 12214517814) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 8043735291414593568844) (lf 12819226791) (lf 12819226791)) (lf 16040714439) (lf 2105581)) (node (node (lf 7674638256168252833928) (lf 131956697071716) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136902151184565) (lf 9150621013826612281444) (lf 136902151184565) (lf 136902151184565)) (lf 136354006204616) (lf 3227943)) (node (node (lf 6375596055) (lf 8043600170231632674868) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 7010528436916257636364) (lf 1613893) (lf 1613893)) (lf 16040911075) (lf 16107233392)) (node (node (lf 1368229) (lf 1053942375477067830) (lf 1368229) (lf 1368229)) (node (lf 13490495625) (lf 6494019617145101828134) (lf 13490495625) (lf 13490495625)) (lf 16040943847) (lf 1053958870366240852))))) (node (node (node (node (node (lf 286725) (lf 125353654517846) (lf 286725) (lf 286725)) (node (lf 1450149) (lf 9150566945342316298294) (lf 1450149) (lf 1450149)) (node (lf 7969930299079227113608) (lf 855785095410728998) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129856716849)) (node (node (lf 1155085) (lf 131953610063926) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 112156629188684) (lf 62126769446959) (lf 62126769446959)) (lf 62127843418185) (lf 17248936159)) (node (node (lf 1466515) (lf 136355146301546) (lf 1466515) (lf 1466515)) (node (lf 34638576050203) (lf 134702523547656) (lf 34638576050203) (lf 34638576050203)) (lf 136354006204616) (lf 3309867)) (node (node (lf 14966595743) (lf 7822284277342989189172) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 7010555458514021908492) (lf 55531042086981) (lf 55531042086981)) (lf 16577781959) (lf 1053928084040663068))) (node (node (node (lf 1597575) (lf 1053967664244621323) (lf 1597575) (lf 1597575)) (node (lf 129204227498147) (lf 7822320312737077985344) (lf 129204227498147) (lf 129204227498147)) (node (lf 8043708269824413548682) (lf 909828291207708714) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 974931)) (node (node (lf 6346382602072256233604) (lf 112163608428616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 8412697198885266473044) (lf 1466419) (lf 1466419)) (lf 1080978823360086160) (lf 17249018049)) (node (node (lf 116560313417874) (lf 7379508371979579588652) (lf 116560313417874) (lf 116560313417874)) (node (lf 34638576148511) (lf 7674566185375712411656) (lf 34638576148511) (lf 34638576148511)) (lf 53332690034775) (lf 3342663)) (node (node (lf 106113677910173) (lf 8855392017465150701620) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670172896167502018) (lf 972878684648833046) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16712081609) (lf 900818890849321012))) (node (node (node (lf 13221568645) (lf 125354795368476) (lf 13221568645) (lf 13221568645)) (node (lf 26391299309580) (lf 1026926274868412480) (lf 26391299309580) (lf 26391299309580)) (node (lf 130306155323589) (lf 8781623053369664536624) (lf 130306155323589) (lf 130306155323589)) (lf 2040053)) (node (node (lf 1433735) (lf 136353133035596) (lf 1433735) (lf 1433735)) (node (lf 3557179428) (lf 1117012562409111638) (lf 3557179428) (lf 3557179428)) (lf 5704925252) (lf 3293453)) (node (node (lf 85232590957989897477251082) (lf 8043681230626878980140) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356162593) (lf 999900281473581064) (lf 35738356162593) (lf 35738356162593)) (lf 7181475939) (lf 3318163)) (node (node (lf 12013887651) (lf 8412553067204515938358) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 999900282681540634) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 131407411765419) (lf 1116994971498381370))) (node (node (node (lf 1122313) (lf 136350985551916) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 1026930672914841672) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 972891881070067792) (lf 6375989319) (lf 6375989319)) (lf 2039929)) (node (node (lf 5436219409) (lf 14630518874) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 9150639022727563657306) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 66526426882133) (lf 3326235)) (node (node (lf 10805813403) (lf 1026915279752134700) (lf 10805813403) (lf 10805813403)) (node (lf 5033746499) (lf 6125012663782550487052) (lf 5033746499) (lf 5033746499)) (lf 55531914428452) (lf 12483387450)) (node (node (lf 125906229436549) (lf 9150503894947532996662) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 7010555471708161441828) (lf 13490512069) (lf 13490512069)) (lf 8855504637150434525356) (lf 1035940071326973963)))) (node (node (node (node (lf 548875) (lf 119855827910746) (lf 548875) (lf 548875)) (node (lf 1515697) (lf 1116992771199860790) (lf 1515697) (lf 1515697)) (node (lf 58829979623499) (lf 936849888703545382) (lf 58829979623499) (lf 58829979623499)) (lf 7583957040)) (node (node (lf 42334217805837) (lf 12483035194) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494649641645491191824) (lf 1053954470105055308) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 101553901283135817486237712) (lf 16577847487)) (node (node (lf 14161207443) (lf 9150404801462079504412) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276715) (lf 134703329247300) (lf 105015911276715) (lf 105015911276715)) (lf 51683154083866) (lf 3260721)) (node (node (lf 12819095703) (lf 7527172400960118521908) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853827) (lf 936849886958714892) (lf 117111478853827) (lf 117111478853827)) (lf 15504023753) (lf 918828891312324652))) (node (node (node (lf 1335443) (lf 1080990361923141643) (lf 1335443) (lf 1335443)) (node (lf 129205167022243) (lf 8043735284817523802176) (lf 129205167022243) (lf 129205167022243)) (node (lf 1679437) (lf 8781532978078582079530) (lf 1679437) (lf 1679437)) (lf 679987)) (node (node (lf 7527046286980775231620) (lf 13422559304) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 1035944469373648980) (lf 3959873587) (lf 3959873587)) (lf 6107603027) (lf 3318163)) (node (node (lf 47832447049751) (lf 6863008545114027376684) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575611) (lf 7969732104954111623176) (lf 12953575611) (lf 12953575611)) (lf 14967070879) (lf 3178833)) (node (node (lf 105563922088080) (lf 1116991671688151092) (lf 105563922088080) (lf 105563922088080)) (node (lf 8412670172895966150788) (lf 7969885235038023893014) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1117024664420122824) (lf 1053941275965161483))) (node (node (node (lf 1351813) (lf 136349911810076) (lf 1351813) (lf 1351813)) (node (lf 97318390243469) (lf 8634103152771341254720) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 936856486981271620) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023543)) (node (node (lf 1695919) (lf 125358553464916) (lf 1695919) (lf 1695919)) (node (lf 12416622771) (lf 136347495694422) (lf 12416622771) (lf 12416622771)) (lf 14295916741) (lf 3244303)) (node (node (lf 102814874558611) (lf 954857684774584364) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389089) (lf 7674728314962298044424) (lf 106115691389089) (lf 106115691389089)) (lf 15772459235) (lf 3309935)) (node (node (lf 55528894341157) (lf 8043645207327418089526) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 891813892027105312) (lf 44535120453701) (lf 44535120453701)) (lf 1062978719843958954) (lf 105562176749632))) (node (node (node (lf 1188989885118226438) (lf 12080300084) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 7449468967) (lf 9150566955237920948296) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 7674737355146901635140) (lf 14027448519) (lf 14027448519)) (lf 991320)) (node (node (lf 14026940557) (lf 136354072559706) (lf 14026940557) (lf 14026940557)) (node (lf 106115288719541) (lf 1117018059967332448) (lf 106115288719541) (lf 106115288719541)) (lf 53332287332425) (lf 3277089)) (node (node (lf 1302559) (lf 8486529189186280128556) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 7010456379322219577356) (lf 15235326147) (lf 15235326147)) (lf 15906676933) (lf 14228217940)) (node (node (lf 10847144907794593103878) (lf 8412670160794827784246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564270279) (lf 909828290805055524) (lf 14564270279) (lf 14564270279)) (lf 13503521126143666798638) (lf 116557292945492)))) (node (node (node (node (lf 1106053) (lf 125351037239307) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 9150639002936354357302) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 7969876236634862157862) (lf 120410416455883) (lf 120410416455883)) (lf 141303419363505)) (node (node (lf 81000834017453136398098442) (lf 116561118134336) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12953460911) (lf 9150666036628746534988) (lf 12953460911) (lf 12953460911)) (lf 132505178595533) (lf 140753999085758)) (node (node (lf 14295474323) (lf 9150485866255372320796) (lf 14295474323) (lf 14295474323)) (node (lf 104466155454634) (lf 1103500669249847366) (lf 104466155454634) (lf 104466155454634)) (lf 122610245066907) (lf 3195205)) (node (node (lf 1318945) (lf 8855337974269622157364) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 7969876222341210996748) (lf 117111747322053) (lf 117111747322053)) (lf 2040039) (lf 94567328907308))) (node (node (node (lf 872488965) (lf 1117021359777448042) (lf 872488965) (lf 872488965)) (node (lf 8633913990596238000266) (lf 8634031095177303195712) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388872717) (lf 936849889374634032) (lf 44535388872717) (lf 44535388872717)) (lf 2007219)) (node (node (lf 1187975) (lf 131954818023496) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 9150611997831264501844) (lf 12148170899) (lf 12148170899)) (lf 14295916691) (lf 3227913)) (node (node (lf 100065692762246) (lf 819749696624312364) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953575583) (lf 828755799051681800) (lf 12953575583) (lf 12953575583)) (lf 53332689952801) (lf 3293521)) (node (node (lf 2885984291) (lf 1026919677798645812) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 6493992588950267789338) (lf 56630687899719) (lf 56630687899719)) (lf 60480320978986) (lf 954863185889493046))) (node (node (node (lf 73735) (lf 112161729380396) (lf 73735) (lf 73735)) (node (lf 1062946280693907620) (lf 9150639008433912496192) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062963875027648652) (lf 909835988728627270) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 7986798679)) (node (node (lf 2214731789) (lf 136353669906516) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 1117019159478976598) (lf 1499191) (lf 1499191)) (lf 52232775720983) (lf 3162391)) (node (node (lf 6862900449933387776138) (lf 8634031084182186917932) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 869299194036617376) (lf 7969930263337716285448) (lf 869299194036617376) (lf 869299194036617376)) (lf 15504007363) (lf 1105931)) (node (node (lf 125905692565667) (lf 7822320307239519846454) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 8781532972581023940640) (lf 44535120453641) (lf 44535120453641)) (lf 15906726093) (lf 109960223178824))) (node (node (node (lf 106507) (lf 105565330604086) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 9150611991234194735176) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 8781623065464292442182) (lf 14966972619) (lf 14966972619)) (lf 16711884985)) (node (node (lf 11879587985) (lf 16107044960) (lf 11879587985) (lf 11879587985)) (node (lf 136902151184567) (lf 1117021358502264928) (lf 136902151184567) (lf 136902151184567)) (lf 12691792317210438565960) (lf 3309861)) (node (node (lf 6375612447) (lf 7527091336166825705524) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 6272640659568023879692) (lf 14161633475) (lf 14161633475)) (lf 1892455) (lf 1106016)) (node (node (lf 15503646887) (lf 100062001283126) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 7674737337554715590692) (lf 114912455598217) (lf 114912455598217)) (lf 16175194343) (lf 116557561462868)))) (node (node (node (node (lf 1597573) (lf 131950455947360) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 9150539925943575281722) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416439491) (lf 828759099868315690) (lf 120410416439491) (lf 120410416439491)) (lf 17248952529)) (node (node (lf 95118293049477) (lf 126456722931776) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751766673) (lf 1053958868151484500) (lf 106114751766673) (lf 106114751766673)) (lf 1080978823360118984) (lf 2105593)) (node (node (lf 14295670941) (lf 9150611967044938924060) (lf 14295670941) (lf 14295670941)) (node (lf 1564735) (lf 828747002958528520) (lf 1564735) (lf 1564735)) (lf 122060489179290) (lf 3211591)) (node (node (lf 10625612834976808796176) (lf 9150503893848021368884) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377247941) (lf 828753600967917590) (lf 125908377247941) (lf 125908377247941)) (lf 1974501) (lf 1080958477897957420))) (node (node (node (lf 4630618117) (lf 98966515908636) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 105559559422016) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323595) (lf 7969885249331675054128) (lf 130306155323595) (lf 130306155323595)) (lf 1859795)) (node (node (lf 1302667) (lf 119860458373196) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 9150639019429028773972) (lf 12550824099) (lf 12550824099)) (lf 1744981) (lf 3178765)) (node (node (lf 50031738724379) (lf 9150449846254446313516) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 891813890416492552) (lf 12819292335) (lf 12819292335)) (lf 53332622835744) (lf 3342681)) (node (node (lf 15235063971) (lf 8855464075059188760628) (lf 15235063971) (lf 15235063971)) (node (lf 113812943986883) (lf 882806692369694746) (lf 113812943986883) (lf 113812943986883)) (lf 131407546245323) (lf 100064887046198))) (node (node (node (lf 1122439) (lf 11543511084) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 8412634141893413404744) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 1071965575314260038) (lf 7449747535) (lf 7449747535)) (lf 16712130743)) (node (node (lf 3288473609) (lf 15435874390) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 1117012562409160794) (lf 105015642841239) (lf 105015642841239)) (lf 4353854988144777773126) (lf 3162395)) (node (node (lf 1286173) (lf 1080958476085805100) (lf 1286173) (lf 1286173)) (node (lf 1153027619828400288) (lf 7231799293808627335180) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 8634112179769926238370) (lf 10470121500)) (node (node (lf 12148056197) (lf 7822338321638029361206) (lf 12148056197) (lf 12148056197)) (node (lf 48933166948361) (lf 7969930276531855818784) (lf 48933166948361) (lf 48933166948361)) (lf 16175177901) (lf 1117002668079775816))) (node (node (node (lf 1155211) (lf 119858981978166) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 954875277631717452) (lf 16040452263) (lf 16040452263)) (lf 16040845519) (lf 17181868268)) (node (node (lf 1204243) (lf 136354743648356) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 9150639028225121796196) (lf 16711622837) (lf 16711622837)) (lf 14564360392) (lf 3309863)) (node (node (lf 6375858207) (lf 819754094670823476) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150531) (lf 7453250294686092181516) (lf 55530505150531) (lf 55530505150531)) (lf 15504007367) (lf 16644104312)) (node (node (lf 1450151) (lf 1080963973643943990) (lf 1450151) (lf 1450151)) (node (lf 14564335817) (lf 828755801064947750) (lf 14564335817) (lf 14564335817)) (lf 16040943823) (lf 1117009264881107028))))))
set_option maxRecDepth 524288 in
private def p24031 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39c6b946b188c21ac2355c05d0d55346e0b98d1a9a7b03846b2475588ba35423a9c0771a8d1d460b98d5c8e9f116c6af474d80ee3582035c05700d507b602d81ec812b01dc04a422180f608820a2c0790289052603c8148877701741dd409180ee0242209c07d08250ee602e83b8877b01741de414780f2051a099c0590265104603e8410812701dc049409780ee025a3a5c48908711bd63a886f48e931d4c69e47478ea61d2a394c7530e511c4e38987488e7f1c4c39f47398e261ce238dc7130e351d163a3874e8def1d1c37b473d8e9a1d1238bc74d0e791bbe3a686ee802b1d5400a46f38eaa1c5a356c7550de50056356801480d3037402b806884d3016c1344131820201640984cdb8106336a66bc08319ad33660418cd89b1f03e46524427810a109a057c07f015d02ae03f80aa8853021421441f980c607e211cc083047108c604182308467020c1194235810608d264ac083192908de0418236878b01941e2413b80c204ea039c05f00e502a603f80a8814f01fc05340ad80fe02b209ac061026915d6324857489a7192c26942d58c9a0b5233cc6470cf1323e0408c8e82b302040ac41578102055a1e3c065078d0f2603283c8996719346594caf86e232ba641c063190535262f0867e80d335240344d8d8ab600d209bc061026d362e0308103026d04e603081389b13179412b4d878bca11326c2c05700d1360e30a84a6879701941e54d81879a35fe33b85048dff176412c46df8ea61b7a0dcc26301b206e411f86fe9afb01dc06c8243007a02426bdc031075d325e0c180d08da3020c64b43f7808e0fda0f7c05b03dd02ce36880b29af303ec6bbc47101a135d668e80949ae70f5c6b8c607091d35be1a3819e9adb1c7435946b180ae01f435886d484d309a40dc471f8e3e1cae3aa872a9ad7020c13880d0885702142154d6981ee06aa6b3c13f0ebd1b6605986d9026510b6042842c9acb0f742464d638cb618c26b0c03701291b5622c805706ce1b526afc0570dab0f5c1dd46cb8daa02ca036c0b30d961d4c359806c9abb015c0994ca18a6e328269ec6cb01651bfe0488d3d0dfd356e26883a89aab015c6aa4d598d6e1c326abc0dd00df015c0374d55807201a26a9c0571a11354629b84929a2b02cc68a81a49a2f00540598d170d591c1e3a387069a9f040c6a54d4d819e129a6a5c061032204d238cc7510e311c9e38987269a3b347405946cd8d9a02ca650c0b3092632843654d499a56067a6a3c05701aa02440358d458d6e1b0a6a1c4b10a4e143a10fc07b043d350639c87130d9134fe3838d3d8e8e1b1a692c07f01da093c69246af8d5e1ce2369c6d3016534ee15582c89a730aac18641fb83f60b9269bc20f06b934d610383589a670d7c683c0eb1a0d34c6155830a8df303a437c4d2f85560b1a381c7530e0534b60c980d08dfb1d4437e4d2b8dda1ade3a886b69a5303e40d74d27808632e2360c7550d811c26384828c9a4b012c05347058eaa1c12691c17102c202cc0498d1d8d961d4c35f472581b2090c14646f980fe010405346b18e4e1abe05986b10da91aae37c86ff0d561abc35987251a391b3e36780b29a3b347403647218ea21c8216dc18f00c20b6c09c4d2181220a2c385c6c10eaa1c2a68fc08508da034236cc6d90ea21b3a388c6af0e21347600483ba9a0f01fc0b58d068daf1d4c36b4d1b80b200e406e8d0980d202cc68486b28dcb1d34372413182f204c268cc7530df11b863aa86e08e3b1d4c38e4d178eaa1b3268acd090dd1056e040815a9a271b5c3a986b29a1b020c6864d118d5e1bfa687c5470b69343613c823482bb02040ae41b9837207b20aec10b02b9342e145870981661c24684c7530d95341e02480a69a0b13843344d0389021132680c1e1198533fe040815c99fb194433541c58c960e5c26941c3838607143224cfb891614ea67cc09b08ad33de328866899eb04fc0b14cf385060d22336c4eb0cd933c625684c299df197c32386a705ee19e2676c1bf006933ae0ce834a98ef13a41db8c7699d31a9c32383010cf1339e32e869699cb04443224ce381f20d7a670c31906360afc1194cdf8c8a337601780310abd336e0e4827b0465336613c823099af09dc1194cd58bc20e7c22644a98bae1074226449f893e02f42544cd389ca334625684c0999f006c01883a8999b2e5c1218c3c99970c6418e8083037609e41194cc988f632a2663c32f063132761b88c9c998b021423a83710859330e32682fb05a9330605c80bd0a6132fe23d81910a6132f6351867e997702f406681aa878701941e14cb980be03c40394cb78e461b6e3a686da996b0f142bfc57f0b0e1912659c2b305a932c606180c9006906fe0de81bf0c8932be0328475078532b608484bc995711c4654c1870a611d063a987408363040c09241ad836202e40d64ca78c8e197433c4ca588e2129a651c48d0e3a32863a9872e993f197433085ae993b021423a84269937061c0d541e7810a0dac0f343f780be03d41fb807283cf10f4236842683b3079c0ec80349933103c2864c9784f608d264ac1c10461324e2f2867e9923103c2894c8f82260562646cc8d1566139c5664c8d89d613c45504c8b8caa19b2644c4b5096e00d2643c2890c1d321615783210611320e0e0827703f132062938c7f8962143263ec289048931ee243848b1521) (ReplayFast.packedGroup 6 0x32023afc75f023e34ec3b143278eca3a7c3b7430b8ffa37143fc40898f4a02243db8eb50f7a04fc6a187b881131e940448c8b09d61fc2044c2af1d6a0224185813f191613ac40140899d6a1954044813f064d022675a865501120c9e336880281130c7c75a8ea1060e1d843d280890186030405f808500fe020c01580811a8614c435186990c7219842e781f90bae2d6404787e281130224157865502be0c9c75a87cd10221e1c6a1880a8f9b0abc06180bf043a151c184830d0b6e0c7c09f85e90f9a14fe298869a864f021404087fd043a151c1868631027e12ac29087f281131954042807f00ea020c040866909d602244058dc5100d0226157821d06122ef45d18b7b184e0c9c192808902c23a3c22c84630a7d1e962788c8b09e219a432987b8860f0c043c183070ece1e943b04b5b8c960e5c33f86a9094d1e9614c807f010609540e682fb0cd6195469787a48f631954335435385520b22183c7671d420bec5b383071a761e92183c2fb176a0d4c1a7830700fe020c3d88b6504022dac1218b5b05b22dda5b5cba105b22ff25b2c07f010630841218b7c8f630bec6978762860f08ec042807f0032020c015821d16ca0c1c5c387b116e52d9610e823b010a0064041802b16d62d943d8c1e91b8a34bc3d84b6785f6103601480190245102e205840d1a2d2d665ac8b6705b22dba5c3c241047a2e1a5b5c07f0102090411e8b6a96e72dcc11f8be68f0f3aa43c3483189e220c275ac08501023aca5dbc547043a103c2dd4bb580fe02040b64b6580fe020c0408b65176a08fc5db4eb389661482758c4b119213abe35186989d5b15f43224eab8bbe0962754c13f10213a9e2a385649d4b193433f4ea3894e114a3e6c3210d461f326a2c03700d635143a64ea1805202fc09d4e9f89e2322a74ec4f11d3712bc2614e998be6188a184c21d06113a5e0e381c90c8919ee33d82bf1d2b19140e4831c9d2701ec13086d29d2303ec2524e8f82021b62746c1b503a13a2e0c5831302ad3a260c280d09d0f03dc0c380d09d0b31441ee8c669d0711f41e44e81837608c2139c18504e60d441a14e7f808a01ca73ec4af0a1d159e2a385669cf739c40688081063939e614483489c17382c1dc43bd88b60f5c70583bc9cef142c2084e75809e04a22d9c5b31a7d39ce2d984129ce3020c13c80d09cdf175c2e54e6d822233fa36cc0590db139ae0298034836f09840db823d044139a6385828c9ccf181c1484e658312042c09d4e4f88ea393a731c25101da02aa730c32905720c5a72fc4ad09c6130a72ec5450ac9396e14c835e9cb3076c16a4e578d4e19fa096c10502ad049e096801b024d395625981c49ca712cc2694e518ba619fa727c37107893936352867e9c9701dc03d83b1839e09221d3c3a7003e0ec2724c2891c8f122c3074e4581de02aa721c6410ae93906159831c9c7f0e7c2ba4e3d84520c7271dc5250a3938e620e851a9c6f054428e4e35854e0b22719c6a905460d7a718c6a90cfd20c6261881b8c4e19a2404c5530aa200d23f3c7e70d3e20c440486530cda206a717c4b30a351f9e3f3881a9c5b139c3344e2b83c20b523fdc2290b951f9e3f3867f0c96191c3fd8831101238a62788e1b8ca619a2417c64b0cfd20b611483168fcf1f9c70d882e904b06ec11947e79c4e1f9c2eb85e1105a38944124e2780fa01dc70f4e2580fa01ec70c4e238c9e19a2710c29906b1387e244843a9c3b1a4418c4e1b80fa01ec2ed85d3104a20b470cc5470b75385e25785129c2b01f423287489c2701fc07580d087cb0da41f283c29aef061c07c8d769c2315542e44e0f80760f4c706c3bb1c1735b40354c3b9c1630fc1ef8c3a9c170f4c1ec8c3c9c1309d430c84730c05381e2f284549c0b145c6474dcd812237340d04e03820a06040b381569b8b17546e24e0182ae056c089851a849f093c0b581ac9bff063c09a4d8d8aba36326fec5090a61093e1a98d0702d60124128824f1ba6192c1aa4dfb819606ba6fcc27305490dd61ba83730c8937de6ca83a886ab0d5433f4df588de0f126f9c2b105a90fc61f880729be305840cf4def88ba1d226f6c03707ba10dc6f5c06b1bd335140494de78c4212926f2c5d70b9d378e2ff86949bc3174c2f985cc992f018464b4dbf81aa36fa6efc5dd0cfd37760c983429bb717746ecc6a10cfd375e19680d09bab09cc0c98d789ba70494096810705a9374629c848c9b9f0d8c1dc4dcd8d821baa6e5cd950759372623d83ca9b8f11ec1e44dc58a9e173a6e1c3691b8311ec1e14d3f848234fa6dfc0371b0936f62378db09b7710dc0494db988de0f0a6dbc539034136d623784a09b67187c30d867e9b630da41e14daf805e07a26d6c11503aa00d26d5c68b0cfd1d163a285ee9b4336841a14da986d20f2a6d3c18f027136960df81e89b471adc0354d9181be0f846c84da185021a526cfc363077536761a781ae9b37033c1a14d998e5e12326cbc5d70cfd35760488d5d0d8511260778449015534fe01e81b7012234fc1104d9586de0db43224d9382f61d226c8c60708be123a653c69f194d35d615482c69ae7098c690c0d9007a090c6904d6581f2128221cc487087135860c18d5f820604d26aec6b71b090bae257838109810b8e171863d05d5348603b8d20837301dc0dc4d5180ee35d2691c0d71a4532d60328cb49a8f)) (q (ReplayFast.packedGroup 6 0x13743ac820b0da62cbc68881b503da0b645a580c5016e367458a475b80ca017c0308b5316aa2c6c29984d7100901565af806500c201543ad83e117722eb23adc0650ef6018463a8c3f175e1174131820b16fa2e545ed85370eb6346a02ac06300c20f641eb8c1d17660154621401796120f3406480b700ca129c5b38017162e36ca00bc3cd16ce032405b84a707a6005c6d9405588ce01540be84dd0eb2037c13187490db21acc0028d8496cf0f345b34b09879a2d9c1e6805f16122d6a5e3c20f16be0f3406480b70c42129a5dcc4d70ee12d7e0328b5f17720f645dec3d718cd2ee662d8bab87c2316258ac06100be2ca45ab8b1d0a6e13744024017802e2c525afc06500be2cfc5a283d51685005e01380170c9619241d6402389a2008c2688b5e9077198c41d4ba197a60f5c5ea4b998c9235225cac0c5016e01940d581af02be05ac1a28d73173118a631482c88ef701940318c1b0ef630625becbf907c22fda3b6c76d0eed003639187210db61b3c00681328047008c00b8ea50251203603c8d228edb1db41da880d0a7520e662c877d87a6313a3b6cb7d07c220e424583cd076a01942828b170efa1db46ec4b878ade19fa5c0c41d0b912df61da8b7d101b13d4274880c96fb019441c805f16aa0f345be4b718bca029422b483989160ed41ea8b710cde20e25b8c6a1079e0f5c1ea83cd00be2dc45a88b7d876a14125bbc36708212dce25784c096e3009c00b83cd16e2167c1d64b71879a2dc44174569839e15a25b8c027002e17742b783aa96df2d8c59f4b6d8026001c7064b6b85521e7a599c03b00d60e2e1c586f30d691db63bb8b33090a17743b64b6387ae0f746254b5f804e005c2b783ac876b0ed43b585a916671ddc245877c8ed716b43b5482386c6383a3bdc06500c6017c1ea83e116651d5e6ac828c876b208c5b18b5f0192031405b806500c6018402f81af0b5a083c10585970b52129c5b38b571766307463a8bfb17be310c3b582630eae1dec1da8d1a96cf1ddc3b584e90ee12d96379838896c70c045afc823194d2d6e05b80c916b336cc2534b49865e0d7241dc06300c20ce415c82ec9047138441148338bc6078c415ce4305a9208e29d87768d571ae439183d70772002403541ef8d5607ba408c63f0c86072a405c1890269201e1b183d10771200e0da880184de07ba3fec4d302511fe624687f79b461cca3f9c04101d201ca3f8c459086210441c487190e590f1665883c48fc711f41e247e1819a02f40d747d5888a1f361b584268f7f198c34b47bd84ce036436747b98a2e33fa369c05902fa1b4a3dac3790c891e9628c8c9c874b0e943bcc04f0ae91dd623c85c306f210a23b9c13505d91d9e09f850e8bef17dc3b2c6610d291d7e32f82f90cf11d761c284998a8e158a228c66306663aba205c3830ac50c9e0b6804901550c2e20e8454860f15142b1421b8bd6152c2da42198bca029412c4143803635ea0a0cc5516920f4c62f408d966230241e98c0a811701d403f8083053202260ed825480eb1d9c3b282af01120c1c042808306161e8c2288eb5102a12643f68075064e20da03ac08906160c1c3b282af08a212643f68eb5102a1e8c3ae808500fe01d400c8083005602046e2882b0ebe1e2408f87b503d2073c5dc8b7117de2f8c0a08143011a022c10c821b08151d7e3f6807f0102023c09f8b6c8933030c05a808500fe126441b85d708aa2d6c22944998f46087475a88150c960c24186831f0d4604fc3c4867f06b2047c2f082830f6a20ac0e7824488a3022418587a30eca0abc18388010ee61de424c875f106e0874184831f0d461e7c41986610d2e17a42db85471056178441d8823018602d4228858f094d1146042807f010611443ba839909161f7a3cfc6590a9618c23afc0850106175c2e785430aaa18c432c8832893302241858773010a01fc2ee84530bba12643af4779810a020425584af0a4220523afc7a301820214041802b0c2a173441b821d0ebe1f7c40080c3005a006404185950b3e20cc1e2882b075a0e146178c2d0af230023b9c08906160c1c06180b50ee61de42d584a48f2f090c5bd4779860e022418587a30ee6208c3bc85ab10751de63f68801010a00b400c808309121dd441b8dc510560ebc1c38c4e8eeb087461447738fda200441180c3016a00b400c87a50fbd0c2e18587728c37121c30445bd810a020428f456b8ad62d8c2188b5e8ad710cc21a8baa86170c2c18386a7018602fc32e86790eea14c434a87b70c8e021403f8029005613ec33f861b099a134408f8611089e0b0c32285bd0ad6179a3bac6a70cf216b475a84fe8617030c05f830b0a620c1c3cb87750a4e1de23cbc081178e359c3ba478f8916182230dc0c3016a360a185c6a7060e02140408eb50cba19e4270851f0a4a186c18587970f1e1e7c3c2c4890a750c2e35386790c36030c05a808500fe00b400c80830b5a12841d487b90f0a1fdc3f087d5011e12145c08b95043a0e0c18547b99cbe1de230dc08500fe186c1ff83f9089d186e06180b5010a01fc01680190f720eb422784550c36129a3dcc0c3016a021403f85e10b363a8a3cfc5a90f3d1ede2d684fe8f4b12841d484850702313a044c0890f621efa3c3c6531c591dbe5b6824117711d8e1c385628ebf16540fc4327843a103c613408981121d7c1934761881e) (q (ReplayFast.packedGroup 6 0x3bde5038ec312c93bd62ac86449de72c2418b4ef1863a0c6413c82329ddf134c27086289ddb06741a64eeb8c820c5a682cd0509a53ba625984d306d63b9e02883aa8c5318a43344ee586fa159a56cc5df15b13b8e27084d29dbb3b741194ee1895e12b45634edf870e2dca76ec55318413b6e1c084ef16e53b66273895c9daf139c5614ed5853a08623d6c7a90f8211e43d64cf3863e33ca769c2a306b13a4e74981510a3a18fc3218ccb0aea0e8c0944ed18cca0ba2767c1cf05993b360cb834c9d9706744384ec98cba1a52763c1cf058d3b160e78ea69d87073c6ba47b586ee1ed2760c4ab09853afe31d851c9d7b0a0c12b4ebb86a6283a75cc0ef01513ade2a387629d5f0de42af4ea9863e0d22750c46d08f2188a749c4bb02aa1472747c63d198d3a36043825c96bf0ce43318698898f2d7c2634e85833a12142a04e67895a395e1c384c097cf0dac5f34e4d8bd2343a4becc8b12f91f6600b87d884b3028c12c4e4b89da19a2721c3ff16e138b62c585ae9c4f11b42534e25833a23c2707c19d1a2d3836339867e9c0b10b4236845695b3192c6ec484b833a212a53cca7915ee13a456c4ded820a048a6e6c4eb191536ee27a8c8a9b5b1a7c5e34da387322dc26cec7b11415361624d80d09aff009c6bf4afd8b2a2bf26c1c37d09313606018801f025135fe064842c9abb0ce46ae4d7b835e05b26b3c6a30d293576331869c8a27144c2dd4d478cc2162a691c4e7159534862c78a7a954332045504d1b81f2129a68bc5270a793446314866a99cf15143bd4cdb827a0c6266bc19d02c9325633b8b20991b12bc3bd4c778d42188a62ac19d0a79312e7428b44985f191c7264c2d8c8e395a613c37d098d19b6329866c984306ec2ba4c1b991a2be260cc29904b93006063803497fb139c6454bf7874607942ba4bef915e139446d4be783ba15d25eac19d17a7122c2a04277833a058a0e0c1c104ee08e25e3c65d0d312ee60ce8a58975f13bc27884e314d92eb627784e311552e562f58c7696fb235c5b6c4eb11912d9e14d825c96bf18bc1644b5b89de13c44cc4b4b89e221d259ac19d0a811fe607087f8961f035c6e6483583be36b20dcc05b03711aae07086aa8fe30d943f847bd80ee1ef2414c383060d209e0738e66903b03740d043bd81c20ef240bc45f1a8d1ac607086b090031764400475b807a1d6a405c0db1b751fae06d8dec8eab03943aa4753806e1d4a3f4c459161d1f9e0c686f48fcb060c09a47d18216202a3a6c0d50e991f2e3518b348f870acc18b4113831a044a2fbc6a10bed1ebe0c68e048f3b171466d478b8d3e339a21dc27719290c363c687af0155092618685d308761754414878b0bb21e740e7807700f609243ce47c1885610a401983771c6e08da3d7c01d003e08cc06784288f5b19f434a869b0c760c4c28e45138c56144a3d5c1510a3d1ea60a887958a3a190c18e478d817602f4119803308510c3621d878b00ee01ec18688350f1a176c1d88826861b1e2c21d879506191e6e23f827b01a11e5603e807b0b2a1f9c2a585ba861b0c343ca842f0bce01f403d85bb0a961ea23ccc47b07c91e562f185df1c4a20a23c6c8350bbe1e6a21dc78b08760c34713807700f620742ec85d50f2a0ec440b45b982a22c5a21dc30d087638942dc8e27102d16e62f18e270f2910ee03e807b0b7201f403b807b048e181c21d430d8cfa01f403b807b061a17542f185db0bc21fa43f5878d0b72086c2dd85e90fce18b43308697048e0c7c14487cb06121eaa186c7ad0cfa01dc03d87e50bca17742eb87991052209c12382890fa201e403e807b0b72086c2dd85e90fce18b43308697061a0cbc3e147ad9c961ebc2ec85e50f591ebe3c685d70f5d1ece15c82e48f5f38943cd47ad9c4a1fa23d5c32f0f811e2e3c587ac8f5316443f3478b80fa01dc21d8b4b0f661e2c3d484890f551e2e3c58b4b0f66181c03e807b0bae16e43d747ad8f5217842eb87ac8f171e2c3d98b4b8ba6176c3d6c7af1c4a1eb23c5c78b0f5e2d2c3f38e250b221eb25a5c78b0f5e01f410d478b80ee01ec2ec82470f152cd619987be83df037c0f74b2385660c62583c47904f6171c30141ef96da07ba3dcc037160d044e08987b8963b010c0d84b178966147258ac18d02592c462ac8034961f0d9421884108fc7160c3f14b098382335a583c0d51ab920e62eb855b08361722400c22904ad1fd602383fd00e51fbe40087f509d61fba400c4f109ce20123bdc2a90c611dde3bb84e30ee11db62bc88008deb14640ac461f8c3e129a10fc21f0e0e3a4a16cc4bd0c8907b60be84dd0265031612181b504c6348406283450d861bd437e8e8d03da0b1416b8302818b090c048406989c219ba032c69f0cfd008e0b98068802f0f3400b8d7f019202dc1e68023094e0b6402f8b071b65008e16c802300ca017c0628b3f167a0f3c5a1475996462c9c1e78b2485b31d6400b83cd1afe0b641e6806516222d6a3acc75907ba0b6400b83cd00ca35fc62c475b848602523acc2d90046005c0328d8118950b661eb83d30046005c1e68d7f079a019441c8b0f16b503166c0801680c706d40f64061843a3212011c01709a2005c1e680230ce6141a02ac055167e0f7c625405587b20f4459e40178eda018c030805f178e005c5af80550eb6119c5b38b3b16ae2c7459a80e704c6) (ReplayFast.packedGroup 6 0x2afc542840f1e22144c7874d7f895e324267ccedd0466007401983a886533984584866306512dae2a6822b0cdd17e619c86a116be1efc2fc853096b7154c2a88f28958f195432889f08143178400f80a1074638124caca0f15e61de45b58af68faf19042a98ef08ef32b7c2578ab489e713cc4cc89bd09de26a2279c4f316b613d44c844f3932a13cc4d2467b93da13cc4ee40c791f222e427788d6816f2e642f0854d016e0544063868b06320c6c32186410582020c290867b07461de2063c5e11d2502de5cc85e10a9a02dc1be839307320e8c1158dd90d461f743eb82bf1e5233e432786630d0a0c6409e8169158e031c26489a2958f08ac56384530902132416482a913e6272c64389328fbb01fc04280b501863a8a3ebc22b002e1f5c70d87dc9347268c6a189a0958f08ac2048d7f1c96385c3348cd1158d392e3348ef89aff08ac72586691afd392e54d8ab51c96298277ccaab1a862a8a6bfce1715bd33e601784bd1e492df615f831684572df41154c659e763ca25d7c60f15651dce040802b1de1032607c8cf8818f26ac70d89bc816f16946ec85e10a9a02dc6c080c6816f02dc06440c797321784702877300fe028431e8685018e0c5a3b9c5e11c0a1dcc03f80a11e4a3ca2532caa309d229925becbaf16f92e1e6a188e4919723246a188ca84573c845f78ab4819303246bf84a70899031e76e80c704563ca23b9c63f0c8612f42ba814f199515362a687730c922e1a2a6c11f0ee60e7c1cd8f271bb20df42a68c651de63d3c7a88ef898cb26c44ce89b9137631944ca4f4f9e9e13d427489ae9e9f266427589929e9319741978f370f1611fc29880bf1e311dce2d18772885710ac796c47708f23b223b9c11f0a9a1dcc0a88f111e9e3d4443a47739e5a1dcc2a68f4f1e923be43b9854d1ea325ec3344f4f9e5e21d277cc9c3136a3be44cf4f4d8a963d2e2f585b69e93274c4de497b8caa194c4bd4f478a0a134a7a2c86b1e8713a44374f3b818e08ca797c871139b13ac437454d8a9a2734793c4b30b7205442968f270a4127362a68649170e27342a6839f07363bcc79d8f2e9e830c6418d8083057d3cbe77986291e5d3cfe040808306353cf623f8ca8970f1a7c5c34f3b9e5e3cc627584f511553cbe164862f05523cc24e6c54d073e0e6c1be8dd9139a3bcc6ce8f2113a53cae05a80bf035e2ed2794c2bf006a3c8e0a78ef09de73c440a78ef29e4322bc27688da9de73c44779814b02693c6e292853c9ddf30043354d9d9e462b7a15fc2bf058200d24e9cc010cd127367908af68a9b3cec2d1854d139a3bba43fc31b0632020c31e8f2e8a9b27342a687731b3a3cf40c9832f0a6202f416481af05520c9c09e887e939b15345cc869f0d163cf4795454d9bb219244e68117023a274c32e8dad1d923c9419d854d1dfd274e4e989cd1ddf1dcc7778d9c9d1f3a3c79b4eef9dde0b2278bc32f06b53bbe31782a91dde3cc24e9c9cd09a62e6434f8f16939b168c4e649cf91c2103c45e487f90fa350c43f49cd9e5212ac3b98d9d139a0d4c79849cd8ee618ec79b8f291b3a273c4e684eb1131273e6ec866f09d6238c470885b117a3c6c46c49cd9916273c4e489cd0ec2274a798ca071402279c50b85271931381670284549843115407784a68ee7192415c83390cc63c4418b814b1e6208cc74b877318413cc619c82b9062e033c13d85311ab9367679d8d9d022e352c7798f3f0a4a0d4c7984f19831a3c62798ca0b1406278464c84b113ed36766ce8f310c921e746ec8f411b5a3aea7a0c31f065e0d4c7a0454d8aa2153465886029e7f36745cc869f1d753cc631d86431e7e3cc434e4f3f8c763cdc18f8dd91b3a168c79f4f41941a24dc73c89d09e7f2be44b68e79149536766ce8f3b89663ad42dc81510a5a148408b811d0cf610a40198e351de13cbe351832f19c20c6c13d86969803194c32a89f68cf705445cc84190d061a2c33d8c0119c136766ce8eee9de70ae419c86631de60bb26cecf2f1bb21dcc79d8f3d065e367279ec6430c760c5c18c818d0a62033c23f8edd0cfa1a5a79dc6430c7e17845cc8e3f0d16332c18b818d1dba3cce06785308ee712dc321863b06723c4418b818d16121dca797cf2f1ddd1e7615c8d5d0672198c18b879d0c893cbe6ec8f2f0c763cdc79c8d9d9b3a0d4c7994f398c86357419c8f31862e09ec7984f378d460cbc34c4f35940632444f04c218c8618fc5af83390cfa308418b4f33940628344f089371e362742798c6430c761a6418b867d1db93c865398f2115953cbe3338f2d9e523cae78b84d29e53178431f86431c7e332c794816908a93ca632185e10c7e38fc66584b5085a11b40b484569bb319242ed8dd89e4f0e7c1b584289e4b192415f85530c893c8e57c8a9114ea3196207843897273194629843517253c863298e4a9e3f17ac3044f1d8bb630ba78dc2891dde0d242558643063e336c648432986520ae43b94513827a085c2894f198196064c6704f178b4a141278ac65f05720c5c18c8b090296053c3b94f13827a3c4615c833906313c3e15c8339062d3c360478cd69e1717a43054eed85123bb2784c2890c193c1e144860a9503255c51b8a811e0b0a24244860e9e07073c72e4f0189122cd277fce350c893b2634f8ec89dfb194c3354efb82ce0562673c4b10cb6339a77cc761135d)))) (q (q (ReplayFast.packedGroup 6 0xe645f7802702a20acc66587d7061a17842ba837d17322c8c345851d09561312186c0c7061a16945f7430d804e05443eb864905662c8c18e887f048e1a4427942478a3e1f04186878d019a35ea063c5f91062009c0a887d70a9a19241598b23063e031c19482470ae22eb427185a111c915c62b8859d1cbe25822cec3490512397c56d45718cba13ce7608644848f009c0a8887f048e138c44c4247804e0544063854d05660ca441889c9048d0bae0a887ad0a3d091e0a8887f145625dc52c40c7804e05441598ccb196620c43eb854d173217842ba867506fa0e6406384c8804f15341238b991bb21a8c1758027156228dc4ab8abd0512183c24585a514c5009e175824717321a7c0138add10622b9a175c2eb09e613d62a688cc85d713cc1238b990d3e0bac15987730bc202842a6857109ea1ffc5ad81e10aea0e6453244f58a9a13d43f784f3048e2e6434f82eb05661dcc050854d16b607842f08575073222a22b8cb990d3e19bc46b44f3848e2e6434f82eb004e13cc56f8ed7048e2e6434f82eb05661dcc050880f16b616742f085710f3916762568ac28ae3091c5cc869f03c20baa279c2b30ee62e6434f85e1014213cc3c8896516b613c40f0879d095a256a279cb990d3e13cc409883b1d3e1eea279cdd917321a7c2b8883115d20a24643860b091617ac2798a6e8ae30acc3b980a116b62e6435185e10eee07843ce84ad1479009e1238b990d3e0bac1598773014215c4013879312da2d6c76c84af0bc21e82013c24717321a7c17582b30ee61a8c6ec80a10b3a0094013881f0f9e319414489e68b3b091c5cc869f05d60acc3b986a31bb21784050854d16b63a6c42b859d199615cc09e8e17081211342408c871835215e42b8a4a8f4307843cec9990ae915c62b8824717321a7c3ce88310f411e761238b990d3e0bac159877301422d6c2f081e10b3915c625782470ae2130c3bbcb990d461a7c27184f1148115c61238b990d3e0bac15987731bb217840508e9b0ae216743bb8b5a8ae313c427782b3199604f42b88e7c8b3b12bc61385748ae314cc64389e0848f3764123453f865e1f0c29f82328653176c2ce8932848f17e41598d01065215c42a6879d15ba2ac454789db0caa091c505479d865215344a885a50f39254619488e70652230419488f71136217c14489c490af139c51f432985663404194453f819e09ec29f43298ae2153442b832910622a02194c54d15ca2af42788c8b0652285242bc5710a9a281442b883112a229f47828a2e90af28142a68857117615342078a191e0a216250cc21b0b2228d2502c5710a9a286455484f119163bcc5024a198a9a215c541840f1541215e41885718a9a215c50c887f0ae204f47254a1990ae0acc2a689c9143128c623f853094332be44b68a4b0512392c09e8ea91645215e1598d0110ad14fe351853e90af215c4eb8a8b12ca2ba47828a4493e7043c09b49e58512279242bc2b31a02215a4f8c0cd0949215e42b854d13ae235a4f3cea90f85279678483490bd20c7c3c5485793ca219c42b8edb0b4221524f2c9e513ae231c78288a493cb0acc2a689e513922b024f2c9d7152e3b6c4f0c5a514f5277e2048d0293b7348c33449c586920c7c4e28d7e93af0acc4e4c2ff1c55271609e8b22933f332c16a45718d4e0acc17e82d50ae23a92464c4e91191265616285f88b6b149418f8dac8a23103c64885110c5614942da85e91d9125f6207821a92f317ac7834931803a00bc094467b86723c522fcc5a3016f153405b82eb0b3e24c42fc899f135226f44e28489169626522fcc54d05d6054405b859f126225f4788897909e217e44bb867a93330df4262497992f237344d049818cfa0d7a4bec54d1262144c4d249778912265243fc32f10fd24c605b82eb02a215342cf893112ee3c444eb897d130212244ca84e306a628024cac1510a8214ec0cb852502da1e54186851e93030d4c4f3497d960a2a5c50c8adb0552138c256879f09822c0c1c08d2092ef24c417581511e223aea4bac477085124ce18e831904f233e2498c54d0b4a08ac314481b8702334a3ceca6112a629fc5188ab3090e0a245d7460d890e321a2fccc8b130117de292853a8b1b17a434a45138f0e26aa279c58f15c50bae2d282ea86531924788813d16e60df473e85251e721e72123c969095e3c44787813d0296053c2fc82171c2e143c1948af50a4a29241448d5d048e17a4219860c85d702dc2c6854d09e6144c4cf899913520bac4da45138b1a02dc2a6851309e617dc4be867b05d6322c4ba467b991625da2fbc58d0a9a144c2798c8b12f1163628980b70a9a24cc2fb858d0cf629bc54584ef0702132233dc54d04563a6a2c6c4f10b1a3a7464584f113b60e0440d84c08b1b13c4645893113aa33dc4f186610b1a27942458c870a76277c4e445f78cf62a4453a877915be2bdc4ca83811932367429285f68cf727841a9867a93bf149479b49338a9a280c49989d786a627d2499c9df126613d43d889d69267322c4eb8933090a33dc29d89f10a4a19842c68f3713e6321c4e549df93be36ec52d4a03956a1ec44f649e1991627844ee82eb14052d7e788814b029e0ca2289c0b716d615342898f111e1e04f47258b5f0a4a39f45458a6f090a13bc29d4b5f96be357433e827b19f1392e548877915be324457b45139556) (q (ReplayFast.packedGroup 6 0x26bc6a189b4848f00945af887f02a204f428982470762268a289c02510fe052c0a882c7865e0acc3e1853f0376330a123c87f016e0b1c5514025804a091c05b82eb0a9a144c779878712ba3b0c4fb4513804a091c05b82eb0a2615322cecc8b12fd153605b8af7159e26f42a68ef3141d153625684ab8a8e20ea175cab51dfa2a6a123c2471062091c01280b705d612ac2a684e31d9e25822a6c0b709563bcc74d8ef68957397c4d742eb816e009412382eb02a23c4425584e309eb28047618960895700943e742eb82a23c444c189af1386196c25685470c620a9c17543b18762073c42c43b18cde13ac6ba89e8848f02dc01282470cde13ac4d08a9f1d8a253a175c15107623bc400e8128848f2a8c4ac89a9039e091c163c13d02a20b1a123cf111aea27d2012c025048e0bac77989d3076b139c46d42eb804a02dc47c4247919a0096012864d016e091c3508ddf05d620c447788c711ca138c76f42eb804a02dc77988d716da0bac09e8c8b07690bae5b682b30c9a388c1754247848e009405b84ab106204f45c388ee898b350c50344ab816e2c8c18f8831114a242416dce7910cd091e012824705b62c8a1dac9eb1a8627a216dc13d11950b1e6a18aaa848f0c7c44b88591cf22352012c2b30c9a02dc013815116460c747888ef1067a00941da84ab05b613d4123868b0cfe179c2d585950456153416384c48a9b2ad467e8aae89eb0c7c3d08e71013605b40cb8a0309ea0d2c4e844f591f22ff446d42db876a12ac05b81511e220b6c2d5822b09ea130c43d44f58986322c46b42db816e0acc0a8831d1646193401382db0bce36ac12342db876a12ac0a88f1105663bc4012831d16460cf43d08e71013605b407c82db10f6130c278888885b70b6c4698e9f120d0b6e0a882b3063a085c16d43b582a22c8c159864d0b421a4471b42db9c3210246c1844e858f0e1c1c28a5c818f11c429840b78a9a19ec06380b7004e282416d8aad023e0b1a16dc0b7004e031c16d8a8d0c8e2b2434f867f0bce169c40d8a7085b702dc01380c7148e259c2fc8aed05120b6c40c8ea90d3e19d478c8bc6858f0d4c4db40c7816e0b1c06389b912d2073c72e859715e1031e1da84f5018d0ed601383b50bf216721dac2c7016e29244b487f115e90b1e16d8f49058d0ec60178f22858f0ec416d814b0cea0c7c09e867b016e0ed43ce87730f76073c6ba82c70c5e3cd23ddc9b10a2226723cec5471252258c49b83bd12b91dce2fc87731cf2283476189ba8ee7151c4e88a43147e0ef44c443b5823e0ed233ac69f178e1f0429843b58c8e1a7c33f80270cea02dc2a382db0cf61fbc1da879d0bf21dca3cec85112511dce05b8ec513121fc44dd43b58f3a26921d8c2db016e0ed408f83b1054e0b2443843b186320cf418e821706761dcc08f85970b521eec05e81af02da021c43883b110bd0ed6323867b0cba0b6c2a380b705d60a9c15983b50f3a0b1c0e7885192c624dc4ae84af10751e764a98ec313d90ed64d8897f135626942578d6285b70544323802705b612cc2dc8eb50a42149434f865d076a047433f85a1057e106433a42db85b60b140a88e350f390b6e05b82db10e120ee1548d62903f13bc67d48139a862a72407c4e31ccd1ffe24485408faf073416a45f98bba30ba2d0ce951de102de2a685ad0b421a7c323867f0bba19ec01380b70fae17e443288fd039e35d47628a148bf31fc43ff848b0c1217a476485f90bed1ffe3f888548faf02dc013889d1d9e214a316c2c70c5a159205bc5a10d3e191c33f85dd016e21cc43487f110a102de08f80b68bf313a442d40b7816e16b42d0869f0c8e19fc2ee80270fde1f5c43687ff137e265c2fc89b28fff1fc449689270eba24aa3f8c2891cf20c7c785878a8fdf16b434f865d05fe13fc33c47d7930a26344c5875d130d1eb62a385b6816f168432e864702a202dc25985b91d6a148408e852508320ed415f811f0f5902de0a885ad05b63d1405b47cf82a202da16dc2b302a20b6a3e0c69f0f1611fc5e347bb99c20cf429886031d911eb6778831d003a00bc74b84b302511e8629684170a3d02de3ce82c1016e065c3218f1b1c6d1e764988ef08f2711dc298479188f21ed4216478d892a36123bbc33b0f1609ec3e1468982a23aca33ac5a90bcd17e6277838516e51686013859d8d3e191c2d485718bce19fa2a6c87f09eb05447a443bd855212c46b142eb9de20c7401782ea86530dd41e542eb806612f474b42db99960bfc65940c785660bf44cf40b782da01240944027818e13d40638027132a153416d80b71e3a269c324869f13422e6433f82eb0a4a0ca427485a113210ca63c2899a85b70b6c063854d0b4a0c3646488a885b70acc013815119962c8c65982db063a2c247788033018e1f5c2a6887f1bb2275c280830d1732178434586890aea16941098591041e147c1e3843d065231146028b3b17d230fc6238ba5188615e401c84dd07790c3601381510566332c659887f13ae15342808dd916460c7413c8ef10066009408d8773018e1424123852d0d260c342d282130b22083c21483a9079215c4194c329146e255c1448abc86530ca446a8289129e25545ca89428ae32cec61e8c41188600ec61d87f0865328e45168a35172a289a186ce451aee05b2063c5f9018e009c0a887d70566332c18685e10aea) (ReplayFast.packedGroup 6 0x1a8c49586988e1f1bbc38746e18dc205124f5c02f024527a601683aa93cf00dc04849e1820204ca4edc65b02452766080814493af3a5c11849d388ee14643e649d183160c4c70049cd8a1214aa4e4c4770f992716284815893873a5c66c49c184ca34521f1c3e31b7926fe01b806a937b195432989d89377136445549b98932241a4dbc08f10cd26be00d89ae936b06340ab49b3832204e24d8c07b00f22da24d7c031075526a60198031058636524d3c0e51b6d268e021812888eb11d41b883ca908b22640ce884493430f546e8499f86d625d23b8c5d50ee126763f9821493371074290499986561f0c6b583588eaf037c3ab806a891f1164247499780a607a21bcc63f0a3a14841bc8974932b11dc21349918bae30b22facea10bea17224c6c49d1a59262e0f0898985de37ca4c2c0e708ba342a3d6c5470f5a15924c1c0530f9d07be13181ee92ff039c6b8497b82d20562036c05700d9201e233880692ef116c26c8806903b11841b383b8846b0f7c21a8dea839308d411881c90b911f6629a817710391dfe08587e68ee3153c2e5476b8be6172a00bc7710efe005c3b5477f8fb219b43bf432386460d223fdc5550ff525a631e863b02a2387471b4967881217224b1c5c70851137e09f8d42895b12b426f480581ba067c695806a8fb31f6440248218c8218e417447d98fb2208432987d90cd620823ecc5ad0fb11efe35087be8f5b1eb40e6821704ad256e3fd82291dd51fee2ec87fa904f099c41349578d463c5a2f8c5d30be125460528e06929f17945fb49398bc238fa3adc0d90eb50c2e2eb830a8ea31a7c49c40c581aa0312006c05900191aae1ee803b00d5001635583d70db61d4400880051c1501160228cec852b0a7c14a80d09287014466781249273197434a8281178d24de0218072926b0a0c307493380a20ea2498c359125b09d4743492b866e0cd406849298b9610ec2c5492798722fcc5c88d731821238603f808508a9234e63584dd18b5232e07480aa9193062c0b6487b822e00d2436c0bb1bf521a60b681051ce9215e0288128829f00d40a78f40907705b408a883a90a308f41a445f18be2172a41dc08100691e5e60f879717c520c66158c39047e2e423e7c0850f9d206e40d8c23171209045f4481b903608f41218b8290372dd411f8be4903309c411a481384e208c2405c03f10151fbe0c58cfe8f9f0dac01a47bb86ee109a3dcc2e91bfe0b923cfc9750a41076608a81d88f3b3cc4790479585d2043e08786448f0f045401a477b856a0adc01a477985761de2224c04d08911de615e80348ee711c4250467b814a114a186cbad0619196e08381090c8918c615e82e48c5f30d42198b848b771214317459d8a9e176411485cb0b3a05443ca8693063516762dd859c8c5f0e042778c728b77176411480a503ba096a2d0c68f0c891676114854f0bb2173c2e5847917ce109a195c32b1bad139627288d28b1b10fc33f45678c86134a272c8e109ca22d2289c2170a2514fe12187b88a2710242dd44f588621fe2262c369078d12ae17d8e32848f091c16a43b19a821242163cccd17e902de180835e804f17ac16340258762009401388f0804b0ec405b8027004a2bfc25584eb15a112ae01283b1004e2b4401380b70762009470d8afe804b009401383b10cda2372012c027076202dc27a8025004e0ec405b84ab1c6a2702012c3b1016e009c4b884ab004a2b844e08ad50962350c2628cda804b009c1d880b71382009471a853e87630ec415382b30b42144c4dc8ec712d1144e2d083b10c86009428984e109a60df4317856710bd144e2c683b10566168428982b90b39159e0e785668b43144c1d882b9054e18bc76385a109d6216a317c3b105720acc289897b1e5e19a4289c5130b1b38d41d8451387620acc28943b1876216347798eee8bf3155c58845a782a20c622c6c3b10b4e13ac2c68ecf10b5169e33783b08b43386c64589348b1b0ec42c684ab1399163677983b109563d422a6c6a91da50ef6292858c87633bcc05b84ab0762144c2a685471d4e073c49c83bd12c115364b98ec3142d144e05b887487633bcc05b84ab0a9a144c0a883b08a27009405b85131ded153601280b7136a14fe0a885138632192c25985b90d221682255c11f0049091e0ea81df006900960128027048e12ac55687871591091e2558027004a144c278854d048e1e1c568424789e214fc19c86631e223c3c09e82170f0e19a43128627048e2b1229fc4f10a7d15360a88f110a7f322c70d89f88a27144c55387b113de3c4409e88128a2705447888a9d1b9a27ba255c025016e009c2558ab689eb21fc09e815115c2350c56a44c594a60c7c19c8a131cf20aa4580879f15f912ae01380b715de397c56a42478a1e091c2db43b19dee26d2163cea70c1608f43d642478a4a17a434e421f84c2087a012c2c7004a21fc0a8824716be144c1d88c0109562b2c4d589f71586151c64644ab804a2d7c123887f02a20b1c2898787076302dc57b8acf137a1de42558a0e858f009443f8151048e2d7c05b8ab1156a2a6c55289ed0a8e300425885130ef62692123c02516be21fc0a58151048e0ec427882c7098a38a427a8c8b13f913d66458ec5126913162788b5f1ea10ec6123802516be21fc0a8813d016e144c1d884f5095a13142a38d4315cd131641d84c48763))) (q (ReplayFast.packedGroup 6 0x5e44f041b5847e279a020c1b50eda346435987010e4e15e42348b7518a207ac5c88041079a0eec00486f707fa2d120f5c1b50eda3464359803d0dee2d140098211187101060da876d0e021c9c2bc8b7518a21bf4386826f039a07ac5a98c63088a200c61c821501ce181c146804096a706d43b687010e4e15e436a87f316892d3e026836b088a0eaa401c579100634643598b5300121bdc5a74b538af2200c38087270e9e2d3e1088b44969b09ec2e38824958b03647348090855b0ab456283d907aa0f445a742ad855a2d341ef83db16a52d3663783e116990ab61568c7096df2dbc62c47638d4e1d8a425c84b1141277e29d89df0a19351664980249a5b3cb430143bd891618241de853a9a570bd449a4d0985422d560d4835e926b1a8c68442598bca0c5412c82be8d5b24d41af46198bca20ba156cb5518e907462f084190726115200ac4730c31004e0da805b048600f403b86fb00261ab400a82ad03a1348e20e867d0b9e173431f86870a3510ee2fe8e110ba2176421d4bef8cc61ee2186c30d17de2332690c4d119ed2a7e54f83749a2b08bc0e54d0b842a09f613e81f885e70bcc6f9476385fa0b5431e86788a8b15143b141fb866607ea684c92d0d31340e197892d1e6d2dce2ea8b7294331a8c50c4cfb978e18fc4cd4cf987fe127a002c45b0009185e0b981a08c27185c309867e8953138c2af8cdd003a048a025c54f178e17845b9830b0376012c12584a8925b1a8c1ad8359125a1a5a5cac46517292ea62b58ba899ef01446c083ac99c30dd41e14cdb803a00bc0924cd3823604542fc4ccd80a2372a056c0eb01591cee233853509aa0ee439d84f69987198434c4ca19b421a6264cc46d084d1f661ef87d91a562c6a231c4631ced325e06680b91bcd324602b82631a11323610e8f4c991717646164c6585fe3962623c5df105d311608281589883012475c4c3b81d630d602480a893570dd41e34993932626aa3eac5cf04b611e43ea4b818bae2e02613c033046208dc13d88389597177c5654c238bb208a412d4c1f8be61a5a60dc1db14012db62f2825c83f70ac44c482ef03f60d623c9c65311b1138e018801f02450ed61da88f911ae138c47244f1831a1e4a1dac4f1076a2332278c4f116d92d5656283dd16a930162aa854f0b5d1c2603b8261047e1c22600c0fb19492ff62f1857497ef1aa47524be78bd21dc25f2c5d90452173a5f1c0350aba08bc5e3c41d1bc912a605380bb01de12a41194baf8cfa113422a80ef014d2e960c081051df519ee2f2867a85030a04744497b820a25ea5c1c0e317050fc602183f0973303946f74b9586ca39ca5c4c04d0f9d2e1e2eb8e10970b0fac56ac5831d050a3611d828c8def0f5c56a41d3836a00e456a81d30dee1aea5c1c2670d9d2dfe22d817307aa13645bf800f0db12dfe1ea817309b200325bac45b079e367a5b9c54f0ae92da60ba8b68959f0da45674b6b8bb209725b4c34703492d7e2e389f496b71474216468d8d1a19125a5c6950c72172257ac17715e92c6e06e806a801b00341dc4b15879e373a30cc619094d2c4674b823896130fac4f74b0381c201b223ec47d0795063e0c7813a960303dc64b4aff88b20d942094afd85021f8c23e802d01a1043e086810e95eb11746504af182ea09943a44aed80f609ac3674ae78b0611d2572c3ed1b712b7e6ca8e6a95bb042c09a4ad581c201aa51bc477146d2b462c08eac959f0f9c3f14acb8bba0c9a562cac516a20f5c6394ac5879e0f4c5ab4ac388b614e41ea8492957b03546a2412b809204aa247c431091d1fde07083e10fee124a0a9c15316451b6636c800d002300441dc4ab3863a062c18b48e18222055a41dc0f5126d1f162f0883a811f0874042807f010602040478b7f16d2103c09f87c490770e7c47040219d6a008403f802d005200640158125107604a2558c52508a11bfe03f80830dfd022e551808a955301fc0418eaa954f030c05f8eb50a611f762f087dd07322382060c0c1017e01d41a14aa582c20682551c08301023902550ce4f1bea114a54fc03300620b0a54ec5df185d2a6e3308ef4952300c425c89b58a4226d428d4a8f806a05547a04a8b810602146e24a8384522004540c25b01da02a253ec55303ae24e253dc1db04ad0ab615682c894eb23e424488c6935b03c473f4993935a122c4c942919ab20a4239dc71d0e7528fe51f88f294df35b440e4a6584220d7a38ac71d0e29298e0fc82148d5703843554a5b88661fe2524c875039e23fa2a6c2fb0a99290e17e87c09263061c0c08e8e8f830cbc3e08dad0f161a8c49889568f87095c67987c286930c846428349042e3af251fc59711f228fc33542ed86720ae478887d105d928fe32988da8f5b0a0c3d64a3d85ba191251bc3770a2a10b2517c65b006928b6325879585ca0ba40c78795026928ae35183331c4128661978358942f148458a851a942b037c6aa4a13809202ba506c5fd0f95282e07881aa94130e7c269492d88fe24b23d5c41d0f55281e02b805900ba2c6a502c5370345232e02b80df04c202ca2f8cec91baa1e2a020c0411195152602884d286ff15542f840138486004c00486fb0d821ab43ad81d30a920dfc2b14a03820a042428e4a0185e237ca1c5c03b06ca10d41c589fd81aa01aa4fcc60308fe1a624fac27b047127be23783c893db) (q (ReplayFast.packedGroup 6 0x3d1c4f48253193e384a129c66d06f1093664f8aa9049a12cc70583790a0a0bd4709424d9552047408b8e0b06f21a8c3e5863f169209341298b7f0c52044e0b687ef02261a62314c6a3035218a434c8f3d0d2d18a6351892b0c5211ee23d86930b5e07cc6a346299aee1a52129c7df0c521e9a126caa9023a0de432586a30cfe01fc37e825304a209345bf835f040220423e5caa91c160de44a085051c2611443e5847f195214c40c6816c92832aa403f89411e8d277671787ee9283382c1bc8aa90c96027c1d5866d135117063f7816c86f3225445b8e0115521a7c3258e19154a20bc1bc85e70b8222c4705886b13ba27944a08ec313a90de65548e191c02047c1bc45119dd21a221bcc64b0d3e2a9443588a70d3e20bc2ec864b154a197428888ad02a212cc1bc8efe8a231764288813d1e220d4c43c45118a2229ac2888d4314e5279624489e510a934b676487511a5a38ba70cce0b111634ec4354e138c96134c08e89a90755382e08f8aa89c032d246fd4dff83e62042368c6d11a1a1a7261dc63f0c8630ea3e0c3010f8128c619786a31e6e28c434b4dfb8cde22e26fac32f05f6360c50c895702a60a840d54d83865e2c8c17d8ba512ad005e00b8d828f37005c3cd4d7f802e35fa5d8c01717612ea600b8ba8980b005c6024579802e15e23e0c0170f8124d600b893484b3005c12c45f9802e17e2669c01719a52bf600b8afc9a3f005c68f4b89802e2e2256fc01715bd260e00b89828503005c1404a8f802e2a3a404c017101127b600b89ec8be3005c2f849fd802e27f25bec01716f924ae00b892a9333005c4cc414f802e053a43dc01710f51f3e00b87ce83b3005c0ec432b802e0caa3bdc0170ef51de600b87788f1b005c3c642bf802e0afa6bcc0171d0d34ae00b8e7a9913005c7094835802e20d2616c0171af1034600b80d0806b005c01a4b7f802e3222558c5dd1d492aa645488af1cbe22aa53bc1511e21170619c8f0f0b821e2a1c3c387114d0b9e78887d105cd29c61148d2293eb062c0ab84bb16fd263627f8dee8cdb198c695463594e229dc3368a668c671794616462395621d9a2fac6a1192618cc14e8b6d043206ec2fa8279847227d413c86968beb005c3508c93053a2aa410c86350c6617742f9876d0bea088c311898d0d2937ce2ee86a11d4924a62aa892897c722c44c8885517c63a9c45a4de19d8621526eac69f0c8e324a695c017066634aa5aac5d71d49270e3518c9283f7198c0fd47ad8bca029412d460b8f5a182a0e4c2790392378c4e147019bc237543804295802e24d419b8d7f052a2d52177c0170cc60bba6f1c63b0f7614546f14def8cba33a26f5c2ff194d379e2aa85fd0ba1019632380649bbf08a47758be493a32744189899a93a3175c20e86930b991eae71c87ab0c7e27424eeca7113ba3b0c4a449d1883a2f1c4e8851e9bb31974259864b1d9236b458b8e2f0b8635543224be390d6073c4584155802e0eac4cd815517c5375e6c6864485830b0415981229b1b005c6c647fb8bfa1fea3d4c11b0f51091e00b82469bab156c4ca4be7842e2f9a6e8c5fd0ec91ea600b87a91c6e08945d4412b802e01fc09580351912373e1c884d282b70c4c0ad4787802e046c3c3410f821e04d26e6c4ff194d36f61b183889b771a8c1af4db78a4a17a46b34da19ca200926cfc3d317b136761598a2e9b27180c34a4851864221446424b6d814a2db2689cd1303d536162ef8ea49b07190c5d4822f0639340e322831513ad30161978f3f1a05162e3308c050bfa1d946e0858a88f311dc23c8d669aff24ac49a4d7b83fa38b26bbc6010b5d35d62e485cf04f6275a6b9c2790c6d35c62048c809adb0ce43b6474d88661d3236ccd670685003e1b483e9017a0f0a006c6d9001e003228ac51508ee1eea6a0c459086612346a08094976319145d4c4bb097200d25b0cc6d0c0e30e22b5c56b17522d8421b8bb09ad7117c30384929ac703dc1a882a49abb1414774496388f2258a3cdc0830f35356603c8d929aab062c18888e083df0f5c0f74d45817203342534a2f865e0c5a02fc05f008628ba68cc55b084a1742676c0f1030a06aa66fc4b30976049265bc4d9181531c605d80cb035531be65b81ea98c701ec13086ce98b303ec2534b498f3a22e2020cc6d17e6319c62d804118211c7e4f3871f103924b63518b4885df114419982ef12591dc61148770987733842c54725941218fc49c4535863e33aa257c4af027e39f4261853519e91c2e3ad870b0e49307e23984a693d300644f44bb988f2109a3c9c7930cd51c3e071828b0e1e06925bfc8e119be055a5bbc3ff08992d4e0ff81c104a909b6136826b17fd212e42588f4909b23dc451819d10992c5657c8bb912492bfe09e8e3a8c6f18f431b86431621063e086818e9587192c6ef43bb82e20eea21dc55508752a966cb8d448fb300ec3ec4a9181ca2dfa521c0e5158528ae20c8a9093fb2a8c52148cb80f6232a037c0df00dd06be0c381ae92ff117c4bf45f58ba617d24f3c46116ed27862188afe802b03ec00a49b18d52311a403c45b1629200e2f28ea48edb1a8460f42f585ea28aa3b5c03713f91c3626a88068e03174c3b546fd82d630ea200c4011075062603b89b082bb06240ae404580be0112278c51909e115e60278cec8777035c552428d8246049c0288e5283d7) (ReplayFast.packedGroup 6 0x16fa3d4c8471c4a22721b9c3c706e6134a11ac0d5046916f62de87a881cf039c6b541b581aa06d2424c0e510a9062e0728848800b0374002415b8316056a0d7c0f9035d249e1878d72831f0b7c0c747d58faa172a062c03701891c2606c8708922f037c64849159546266211ac03f046922ee0718af0912b05dc5cc488b9e7e2a3a43cc5d91505139e273890290ab116c4d0484982ee2812420cf3f16f907660ec87008a271eb42898950860301446e9408985f604841808299108202220e0c63b187502a61078b6c813b179404e8b6681130a6417d81db023e04840448b53038202a4075898114f5096e2f281db1cb20ad44248dd3014608e612e823904b521263d68b6d04730a4c11c484183b636240e080888c6f127c62540899cb2076c10a87f300e6022405d86368b1715ac21480cd025a162a41ac051075d1f7e1c2838311751446330851089db164427645118bf21442276c66109da0ac417881f70fbd2046253844e8fdf19843efc2e506820ba23e5c79d0cdd13b62cc80b70cde13b43d8887c8f830acc3268ccc86770cec695465585f6190c25b84b5048d194e33586530caa21f2112c1f304491e9e2fc850e8ecb11c42398764844b08940e5479b88e211cc36c479192ae28644988d688c4f189c33446518c6a19a2313c6270caa194456389e31cae284231ac6510c691db60c5812c873b0e741c7877a8bb7176c3248e308ea320d4380c2d502361dea368c04f00691a6e7728e528c6b194c32a89fa8c670e54317c2b5085518a62f08ea48c4b17fc21346238cb604922fdc33f0bf61efa300c1e1140116fe2a88553085516d67488ce309491276424819d11e5125e24e849701a1139e46884e711bd162e58b84770ad512a625489da8ad712cc50b42e99abe0ba2288cb7f0c89143e32584b30c8910ae090842a88f7026c068445188de3382225c21d185510ae08c803486f3047443d42e786720b9a1aec10305d10d460828124865f106c5d7430996c2319a180c2b305f6396217bc4250b910b0e052816c855f3a5c11b41898d4217cc2e981890ed902de05b85a91c010a562988ca08393311c3258da08313072438040b7916e0bdc05b886b05520b2443540b785ee2aa40c482950cba1a8c05b864b13fa0bf465384e106020cbc15783511d6a24d418f82c30a4a22bc3c288a71006365c42a830911690d4645588ad09be22ba197c295031227f444542c3896619743258ec91bb22c5c16189f485ef2aa40c482950cba21e417b833308a22a9c49a42ef88a22a9c17742958c6a0624554832f117219bc33584e10c4a189c32786550ca6158c1be8e53115a0d4450e8f370a4a0a54789850e86a3188c43c434f93f21a5a14ac9bd0cd5062655480b71c021a7c14a8ca711620d3c32582f90312324c1a88e53135e0a321a8ce01052a22c41a788ad194e0be42cb886b10f222ac67388b2869f0a546f58e00865f02dc48b8efd122904fe09f8eb08537280c1464295912a0a6c14a4301816e2102161cd5515a10a6e05b884109c222bc0ce853d0b6a0d2a14ac4e11bf509360c98f330685069e149829b01a1052e32586450f22132c22640b786f202dc55486a30c962a945548379016e09340d3892d0c961a8c33f8511023a398c0b6814b193e28c20d3c32f0d4606a40d381671d1e331c18d863d0f361a5a126c379016e0cbc79f87c10a09044e5ae8b9d04822e8a05bcaa9016e0de4089811f0c662f8a0c4c86b1bc221e205bc379022619746748aa906f2044c0c48bb5023a045c32e86a30c9619fc26680b702da0b0c1af835b066a1fbc12684f10d2614b414a85e713ae0a7e6c685d0849b19743518ec9049a18a414f85bf0bcd0b0e1bc8301022502de5548113031204741bc864b0d4619fc73180b683132aa408f81130cba0de40d3818919de329c709834f096619d20c4c18906f2127c089865d15521bf40d4811f09a22a9c18089351afe0ccc79681bf13aa0d4c4c741bf88f606fc2198431171506fe6268437171906261bc849f02262aa43518d611a4e1bf470181a70352047c08b864b0cfe3b246d6834f06a2329c26884cd15fa281c0c485e70bfe162a0c4caa9162e11443a8865d068a192c11d8c8b162210ac12a8189039a06fc161864503fa150c1ae856b172605f4225847b971e318421a8c4e889718bc4c2826304c22ffa1aec56514bd093632e86a30c963b244f68f2d0bfe18043148cdd19c9044e1bc8aa90c961a8c33f824d1386175c08b844b06ba18ec25984cf022618ec0d4847b146e363c227447b8d46114434c869500ea35dc495435d993e2aa43258379049a0474225847b02da2ed408b86a30cfe3d1c1c88443006a070c314818d19fe14b41e1869b0d2e0d7413a82a101a11a6e34985af0bf2351a314c9dd0d3111ee64f847a8b170ccc060892a88f72aa43258379049a047408f89c31b4a380c22581170d4619fc2eb834502be14145a48f470722110c290847b1952033c658847f03861a5c1a78d63124d11ee0cb86a30da21a6419a8d63103625144a38d171291112e5548379049a047432586a3138601fc683809b089618ec31f8b7f0b1611ec69b893488f70de423d892a8b171a8c34a8d7713d9112e32586a30cfe112c7a342538c061a6a126caa906f2093432586a30cfe179c12984b3096a378c2d7843b0b15094e5548505023e))))) (q (q (q (ReplayFast.packedGroup 6 0x22c22581d508560da418080b6888f094c05684d1194d0c0624f84470bb90bbe18088f7090e2302129c0ad04a60bbc16a86431e8d0bbe12980ad03c207bc04586551e8d094e04485970b462644129898905aa32cc3b18641056a33e44c78c8b10262604657897084a702b404489910b46165c0ed81df03aa081c177807516fe094c2698cf919760f244c044e58b9a2cc2174c1f705d101d65518074846f08cc11b80bb0196033c48a432b9a4a34ca0f7c5af03fa0ba2044c089015a07bc4c482d5196618f415a807508560cac272836b0ad62fdc35486110c3a0d7c1ac8c71197632a40c286d889cb07bc16a832b09ca190c26980ac89cb193428285930b3636cc4328980865702b40f782d5056a02244c48cb300ea10ac19586330722179c3518ea48957259449d896d12c2137c486432b83de0cac2b380ac843b127c45a843f08de0dea0f7c0ad03de12ac2a684e50d5208742828291158632ec6b281e1016e06140d580b503aa10ac1b485dc89cb02b40f784ab0a9a06140d580b50caa3d1c10ec5a903df07bc10e892883df078405b84ed03dd0a461488b4881130224056432b8a0a087633380ad068a08742724301890a122c46242918f3a17da0f7c34503de1392056c29105f60c0432682d50c8202b431e89891a4e207c04582b500be2564148832b05f60c0432682d50c8202b431e8cb31a4e190c6ba867d14c90cae17d82911a4e0a646dd4301841a0a42140c32b19b2173c2e8867d05020d7a148c0ad0c9a0a44151c6a91ca10a4615182fb015a0a442c3898919b60c044c78b730b5d161e0f081df1332161c05b492983c216ba2c3c29103be161c494899d0559161e2c383c6933b140c43282fb0c6d24a60f0892880ab0154356492985220a8c3c782530b5d0a4615182fb015a165c2c8850305220c0416a8cb3042a18f405b8dd30b12161402482ad133a24a42eb849e933b176460c42918b22077c4cc8291016d26661d6858780620492148c29103be165c28180ad055a155432685870c450a4617d829085470bec05682a30532081c66d830105aa32cc5b986411026374c00f899d133216bc27f876280db2c0c03680d5171d266614b82a10546165c28180b713320ab24ceccaf0fc617424ccc49f1a8a005468f8b86931f1a9c2cb877c93172dcc3e78dc4930318dc05b44a38842034214fc4a308e6347c061829e92e33a0c2e84959884235fa2ddcc7b152e2b042dd8af88bbb316c5de8b448b9b302c1eb8c0e84f709ec11842fd8b9617340428d8c84a70bf4353835e815b094c0568d27095502b60568cdb1312094c35482fb054616543be426f965e2fec1eb8bf8841301441d640ad84a602b410489ad1c6502b617d897104a6076c2d4822b12b207f44c085dd0c2202b41374985855a02da4c0cbf704a525c612985a90a052566255825292af00cc1e1426f854618141a2826e929708ac625494997c22de41208bfe928f30cc61883d31671251655f838115292506018801f0249094e129866704560cc4276898b0ca124c61598ef100a20d42279c64d059e13ca47ac58719c1211e3268aa305662ec2198c66709da16ba174c2b10cca0b9419882b10cca0ba23aec9590eba25c240fc0f31b7520661e482ac8f2303740d2477d9a160d62392c4731d9107be129821d03dd19e609080728c6f2dbc40f877d168507be0f785f791f213a4472444b8caa134c1c881190c5e091a223c44716860f5459f444787b22eaa0f7c2fb03dd0cce223882e83df1a8c28288f50f2207bc199829118ce31ec2458a2110062064225896c866716bc4c581e11a02022c15081210e4a18cc0398636843b08742708678843b0c2417e8ca70b2e2194044821d13fa0ccc2fb865d05fa0bbc0458935066a19542cb86a7108e180c7968cbb06be081c09084d105aa1dec482c64106f5211e7648c5f0a4a0edc47988470a7517de2f485eb1d9223cc42385f6843b0bf4177865d13fa165c044808b126a343410e48659b8e3a0c764421d91c622444328901043a152c1db85b7184a17a46e38ec891a70bf465346ad8d5a3142199c8df10b6323444643098b4602da129c2fb061a13fc35188f503de0c241ad8cbb01ee06ac06581871986094a184c4ff061a23d465386a3066e0ccc09c8ba711ca22e447c848b18ce22d4600846f11a507be351835906be30e419a8337197606ac45a80f118ce0c245a286930c0631ac2bb85850b06117460881ef18b523d665389088ecb08744ac42918d461d9445a426f98da2d1461c8c11172209bc06f82911b7d22d662c8d1b06bd207e5b183cf1679139640f84e4914309d4301481f8b5a241a356cb4507a6316a272c8a10d5a29e4270867909c91ab645086ad120d159e2b382d48d5b1ab4482478f9976346a356c8b511ea0bf4353848b0d5a065c5e941e39066078c180462b8f1e36dc40f44c1898218ac2b1467985fa1a9c33c863b0ec633bc2698ea50ae6022c04481d508560e442f3492d992a2ca23cfc4b30f3e0dac290427196da1eb41388b108cd709fc34b46358c6a19aa310cc670c4230e2459cc5515fe09da42ac31d156631123cfc4b30f3e2c5a423c8f3091622ca404c11d022e20223e2cb710f9e19ea2efc48b129516f63508d84853b0a742ef87c48b4f0acc32685bd1b56169a41fcecb107d1f1612b825d190626722dfc9390f8a) (q (ReplayFast.packedGroup 6 0x31c40c286910f1a2d6c1aa8a1706fa19a41d741438b56050c0e983cb0b6a0d52092c2fb05421984351805f0116008c2d68125023e14042d58d3505d20cd419b839c85d31a8c02f81db015e07843268570824b00c417d82a10cc2193c31d86a300be076c05781d5046e36740ef81e1004616b43268125071e134c2d586a30cfe179c51584e1039a1a8c103835f032e19a417442a180be02bc0ea81df03c2022c011864d054200d421587870c46166466e42a185f6022c49a8337066a1a8c02f81db015e075411b8d9d004616b4150811f1a1214046bf83bf0f360d541c6859900be008c2d6811f03c20ed431382a391ca23e446b88ff101e231a150c05f015e008c17d808b126a0cdc19a81df03c2076c351864d05a21ed42d582a30ae102be02f81db03aa022c17d80af05421d4419689691b050cb63518d091a6a1a3c66c83c112550a8617d80af0cc218e402f81df03c2076c0ea86a3004616b46fa82a10a02049401881051a6a1a3c3488cd91cde174475f814308ea32641aa42a18876017c0ed82fb015e37d40f081d50046022c2d6842b082a0e3c31d8ee30cc20734351844b05d21a3c66c8197065a0d7c21082a11255112e0e6835b032e0ba61748a23123e33d4570443b815e193c01185ad08760ed4334443b80be02bc0ea8023011610ac1c7864f0c76341220ac4250ad502be02f81db03aa022c35182fb180a24d466c80af0ea234246bf85ff0783108419640af85f6022c49a8337066a017c0ed81d5180a33640ef81e1039a193401186a30b5a1db420a843b076a14040578cfb0f1a049431180310aaa074c1e58355040e0df41af8197075f13241748ab6815f008c2d6843b0a02105417d808b00be0f046028935066e076c0ea8cd903be07842d586a303a624ac2da82a1015e1a4c2988d190b320ebc223c3cb080d02be01185ad05f6022c02f81db03c21a8c2808c05126a1db40ea8cd903be02bc5d48446815f02bc28083b5106212aa174c2e91cba2b5c579852715c5105617d80230116017c60289350eda0cdc0ed81d519b216b421d83b5089633ec0e985310829112e01185ad087614041da82fb0116017c1e08c05126a0cdc0ed81d519b2077c0f0864d0b561a8c20a869303a616d42988d190ef60ebc2cc8329080d074e10381d2882b1a8c20a44479ba2148c23a8425075e0d5221dc08b00be0754326842b0caa156c1688644882b374432842e98a7a0ba472e8aee878301c410281d31afd0a8e1c682a2875310944da429789ce0a5a1cec38d0f1a0d5423a83bf08f6113a1aac20d080d0cc620d8de4865b156c2e8432b82d61152180ce5d11fd0a8e5d7878d0656113a14bcae31d362aea140c32d1645017e01185ab0c9a0bec16a863d0c820ad44c4808b0502017c01180710b4a190c65982970d4624d419a8d7f06be0efc0e9816b1d4a09bc66c82a30bce0e3420a837a852f0844140c02305f60b5431e898901160ad414082150b3209f449a428180460bec16a863d1312022c15082810e020a5c1df8d7e852f008c140811f05f60b5431e85ad076a14044c48297011632cc15a829904621c042cc82a10b4a19043218935066e35fc151830106f60e34313890711fe231c75b88d686030dac68f84068503008c2d6828085d314f4579428185320bec65982d5056a0a5c11882a100462624045863d0b320a0400f812100a2140449a83371afe0a8c1748d671b9230b420342e988fa382420342a38c8218f42ff8d6708ee1742140c2a105f60b54320863d0c86262404580231ba61dec1ce8d7f077e11e41bd426f84aa09742ec8b10837f021403f81bf0fa509065568381151908761c1838514fd076603f8085016a030c40841d3997636ea0d4c4d10c6d0226268894280eb10c452e402385f6008c044811b1a4e01cc1508dba8047022418088d300ea0a8c04482fb004606a42b983930fba1c020d4c02305f60a8c2d782e90116112c05b83311212235c47c8c9f0c5502b63ae897280470224148807500a20a8c326849f0352047c2b78573199e0ea44c4813706d2008c4548cf11155008e0af834504de0bbc5ab8bb30072008c5ef86fd06aa2e6c29f80ac8353047c1d340ad9676310c1eb8c3e80eb02b430080ad01120bec419807503b215440d4867d03c215d20d4c0ad0c5202b404482fb106601d40ec801f0066047c0d4822b0ac208740f0859116e620ac3be82371cc607fc5a28c6717e630ac5c88c110482074a10ec08905f606a408f894a835302b417d82a3093e17840f0882a815b1a8c04480ad023e08ac7528803054616bc17d82e900ea02dc3a88c4b0b5e155c17d88b5043a11bc239863b0c8635ec16a40ad8546127c32680890cfe16bc17d82e901161d44056820703b60d7c1ac85e7035226142ab8033195e0f0414040ad854616bc17d808901161d442ab8033196602dc1568caf0b06162410a8299102602b2151c089023e167c15186a915620e9a151c2a301120c0608f84fe85470bec044811f061a19346d985db189602da044c2fb011107be45b88a7091222ba056c5d10bcd022605680890cf20a840788dba8113193404482a303dd094e2eb845483df0224056825300a2111c0f7811913120b54659808b056a18cc3e785af0602153421d82148a9b16bc4098de68603176414c8e110b0a08520f7c253015a111c28281e103de) (ReplayFast.packedGroup 6 0x23c33180870562193408c812117de07c4194842b16fe1ed46ca837b0aa202ba047c8370f121f1c3d187ed011e2052056c02b010e0a7c06082d3076a02b417d88fe815b167c056429f80be00ac0438121053e168c2d485ad194e1a7c32e886519f202dc26882950b690a7e1698222852f168c2d4869f0ae1050e0fe832e815b0b4c2d180ad06921694115402b80562504308808705a60304151402b80560ad4321814300560ac415a863d010e017c32682970b5216b434f81f905a2048433f85d9052a01cc09282151bf21e2a14ac0b9017a0a5214bc02b0c820b4420a82ef042e017c16982b10313229416388888057021c01580c1005618742d28943066d00ae01580871cb20b4c02f81190242153432e813e8057021c01589410c22030404382d311fe0a5c3eb8e5c818316b46e6402b810e3964169864d023204841df80c10cc60b942c48bef031200ac04180b5017e0ca43c185ad040602dc4f4829e8183048408c80871cb2193421d8ca70cba13343228d8d017e030433a443b810e108672c841580be0b4c09f43bf810e38aa1cace5d12050dd666d84aa86030c04481434981162aac55f8a8512fa2aea17dc8c711ca399c46b42c7990a224a13ec8c71206235c2a288fe83f307e413e866a827f2294062c867118e213c78688f8815b2c1454b8adb124a2ba409f8a24810f02b42de808705fe0b4c484890314ea3c7c48340ad8bba167c2d580b7010e084c100820f04160bfc1698349074e0bec281822b182e2d445fa8c3d015a057c08d80c5172e02ac72280bd103102b617d8a13058e02b21a4c5dd0b3e16ac05b82d305fe017c08f85f7114a231c4278e8511f10c862d282a2804f2964529802714a90b3e10d8906844723e446388e511de1d844834195914a059647c884f064233aa04fc343069d01864498867111222940308906810f084c107820b05e20bfc326860f0dfe176423b8b6b044e088c0438099013e0b3c37e8169023e04543c385bd1d4a363421084a51b1614040ca83750ba2365420385ae810f083c105860f16d6176462080870be631da043c20f0416183c37f8477044e0e542ec880105fe021c20a8941106a082c223408785a6082c307820f05fe0bc45b5880100be021c2ec83bf02ca244c50d8a45147612bc5254165869210ec0b2434992220d2448743bf80be0b4c17882ff041e082c307880112121bfc23b8227072a16bc5b58049059e021c2ec864d02322dfc215847b1b1a191432784d309c20fbc1bd840909be0efc70f8a210692283a26fc9131436290452284df14950e5619b85a5072a250a30ec2d30545184619b85a51265183e32685670bbb0b4c17f805f12122294433828914ea183a2edc9b30d31174632683370b4a37da2e4c8a510ce242473c832191260c84444427b844e046c3c38839083609ec4a84421884217fc2e444a390f2012461144478a0216bc107821304ba30d462080bd088d065634086830d0a17240ca84a285df176412b85cf0b96007c31241ef85de07ba169c2d30b220b4c30086348b6b01cc31b44ed80721bda1cac39508550b666ca82d8865f198c5f78cdd0f290cb65d4832c85fb3634197803485ef0bf40418d8d05ee00d2273c0f504290b4e27682d30ca60ac433184e70ba216d42ed81fd1459176e3318cdd0bb5174632982d309ce198c15885b503aa077c2e880290bb707f43dc45d1856219342c480310855105620a842a89cf13b427345cd8a62364a2daca010ca50b96331833f03ea0b92273c66f0cce33f4273459b880a08522c4c6631b1a191451681f116fd153675a854c866b017c79583348b0f0e5c2d745858966047c50b456f896619842aa850f056a050a169c2f10ca5062635085f303121a520f9caa3023604546c682d30566193433085fd03e60dd41008d468acf1a8472845598ab619842fe837503fa351a00bc96902a2005c32241fb9546048421585d703f5155e1da866e84ef295c491827715ed12ae77884ab188915366c6850e8a7f1d645d083dd1b3d130e06689570957032c1198ab28397153c0e5898a804f295c013893e844b1564112447d962a0d2a0f9caa303e61e1a23dc38f085507ce2aa81f288f3235c67888e4878313441e044778bb229ea0f9c1f31a29112e150884e8877067447c43cb8b760bec639438791520e1c45843c1928208221dfc669118d0ebe713845487531be441d845686530dd46588328846f2c8411b8bcc84ff2f5c5ee83d3165509d672e88ea824b09d4092827f04290e7617d8c50853f0a7c31b438d82a212e42128520853b165414e436f957e1d9450f43558c86241214ec1db05390cde0f08b7284f700cc018836f071a09ec0ed87c5002a2db219ac7510ab60cbe6138330853b16ac14e427584ea0a92196c42506f5095e540825685f70bec1968ab684f7175c6f2827b0b910cb61c0838515250bee1c183851509050e75a814308550ba61fe84d2854323e40ce88a484df179c417423787a62f3a103c64d126e1fcc07980bb04dd07ee1c8832f105d074e2748880828700c41d44125854a298a02fc6a303f6017a057c90711de224c47f88c7176e219a045cee10985017e057808b0d46008c2d682fb00be07540ed81e103be08dc6ce82a10cc2049401a842b0f0e041428081430cc214041da864f0c760734351820703a60d7c1ac83cb032e))) (q (ReplayFast.packedGroup 6 0x2a8c010812102321e9a043c2d3010e028a045c061004219842cc87c0810f00842ca82d30c9a00840308aa30566048408c8511006607541128855045e2a6c26684cf0b22017c1238599016e084c0438c4506320c7c05488a4810f351426182ac80c300842cb808b00c20ac4057802080c3008433080a701160b4c02f864d00c202b47958751006600c400f84b90b2a021c0ed8591011e09c42cc824c811f17f42ec82f6810f00842ca808680c3047c04580a71d6a0184010808f1cb20ad42c280c50855023e32680a70966008433080bf055e3ad4030811902421614047877b018b28ac2cc8d5c817f029c2b78020815f07dc3f740a785a6029c05140ad80be02ba053c0210116029c15881f702322fba053c11f00be0b4c26f82d302c9023e01085f90cc21934288864503aa37fa045c2d30352047c02f83b511ae3cac010866119a613ca030c5910043018417f808f1966077c0ea82b318ca2a8c2d1802100be19343bb85a90b5a329c34f865d10ca02dc10684e10116332c1a78825020a091c56f87b5154a215425c88470a36150c3498cb3039a029c4518565035a1ea45278a4d0bd609fa053ccb3039a15940d687a90a7e120447e88f1166a391c144890a811f018404782ff194e047c3db408f8116023c03082ff0562168c326832f03fa0bca047c06105fe16b465384ff00c2197434f82ff194e16b42d4808b0b46008402f864d100602b408c81210782133405f81d505a215e40c487b5011e0a540538c1f089d02fe030865d00be0bfc056812100421a7c40185ad0b520b5415a862f1456023c14a8073024902b632e869f017e2a9c650408b80c21a7c5aa802080c300843268ddb00c2008416980ad0116179408f85a70145022e03080ad01160092056c2d300be229404580c500be01840ed82b30042179416987c3042e06541a5831f063204f413b816312423d3449240a985b611f2045c06101160acc08f8aa305a6193408d81151b1a005c051c3b50159022e04580610566008405480c503b6308c71e80a306a1031602f82d310ce213c45289091dda23e2054c64d004201841598d970b0e02a41148a7110a902a63268d97056604840fd8baf045e107442a408b80c207846598021018a022c05480248117031403081e119660acc01082230b4a17841698cdb117225041e381430116200c107825d01460d444458cdf0d161472045c855042e08ac0458abb157e152c0a64195962a12747a6884a829b2aec5608f4b157d050e11182d319b6078465985a50a0e08ac2f082b31de20dd44988351041e0ea4156804908aa105c25380bb0466206c43340c580c2078465980211546088c159864d066e153c1c983a3040234543c383510c460c643428d9680c309f40ca8021018a01840ed8b6d041e096a030c64d00c20ac450080c50c020bc40a1406180be0b4c03080c5832a00840a6833505e203120a6c05f1e56076c13d87ac818b017c01081950c9a3cac6cb85d704fa0b4c1da80c50236045417e8d8d0066235c045841d1a462e0411685ff0d0e147c0a6816901a20c2c229849b0411031602f8021032a0cd41698f2b03c20cdc1c983a304021dec08a80c5039509f608f819484e70edc45c422383c216fa0cac0211be60654111426f876a11e20cac05f05a6306c0ca42579232246c72f891c84470b4c11181cd03c20c02111ca01010d081e1418e8c8353017c17880af85a60652056c08b11ad021e169805f0b9100860578021010e02b465981e1023e0b4c2d485ad049902be01080ad010e32cc16981e1023e09f2056c0ad0042021c02f80af1836076c72c81a90c8618f415a82230b5a1a7c10381f9042a3a941288293069e0d0c13988c88447008408f82d30642008404380af0236396415b82b50c86076c0d480ad05a616bc41985e30f9e08e40b48521044502be056864d052e02ba0f1c0b500e502be1698021023e0a8c2cf85a505a60084484811f0a020ed4056849f117202bc2dd8c730c1225142f58902815b19342b380ac8353306c14e40ad835202b404382d303c609366e6802683c716b415141a9815a021c16985a30b4a0ed428281a79212127c45c8c7b18cd02b608f8021834e021c0108cb303c206a42d485ad194e219410683a7015a02da0d3c087004232cc0ef81e103aa0acc72c81a9034e16a434f826e8353021c01082b30841069e1598aa30c9a04645bf8d8d0cba19120c4ca171d5e1912060c0b7074e0e72057c37d09922afc55d836f1e9a2b02056ccf90c6d023e764824d0f1500ae1968034804f0e9c05b822b09fa127c1e54021810e1934015808f00420ac433180270182008460d8414804f162c3da856a8043023c015808700be193401385a30b5216b4653869f0cba06b427f80210966162c2b580331e5a1ed40fc82d10cfe179c10380ad0429009e01382d3010e017c09f81e304f9009e047802b0966162c08c81210ad600cc3e784d30a0a16ac01582d3010e023c02f81ad004212cc2c58033023204842b587cf09a614142d2841f004e076c72c863d015e19f412b80c5842e0622057c1f90b3602b60d388a10a5e1a52013c0c5004d023e01580870c9a02b4158808f0b4616a42d68ca710ca0cbc67c8203016e06a427f408f815a198c01582b105a619340478cdb128232b4322855f0b3e0ed41a48908811f0b4c01580ad1836) (q (ReplayFast.packedGroup 6 0x7542e381dd00b6167c03180c90fc2075408b8b6d16e6168c2c885a5041e07fc6d4843d0a0e08ac02040c98192153c4a78a8b03a2076c01a40c98726089202dc59f00c61f743f081d51baa005c064842d024a016c6d1822b0a0e368c5b880a50bc615cc5b68293041e07fc2c886031542010202dc0630b4a016a064c0630fc2075405285e3006600c400f839306ee1f140648233032a1ff20eac67b01f207f20dfc2c3020a02942f181d5037e095c0a8823883fb19ec4a88399094d07ee0ce834d040e335a0fac4c7049a0b320a9c54702a507c621e849e83db14644ca41e989a2215a0f2c4cb0759007600e89ea83c714f424640a18c921a8c6a4408787462dcc050405f8bc6153c2ce822916e6021c5e3805e83bf077c53481e319fa29b20f1c1e10b46299a0f0c561016d077e2c880b683af00640f141d183ca075c01a41b996822d1c2858b1e834f167c02781798376005c0f4415389323a9c1be81cd0a2505062f5860a824b02940e88a7d06f1036e32480db0a9e1dc4114894f024a210415f8e3d1566323c2d04113886e328c5ba40d981b2318a071c459086234f2060c3111cd9004636b871d09ba119c00881ec817f00ec03586ab01ba2f2a04ec185030e36b2039c84511b5016e3f08d1a80571f2c00d401384c6004a00dc0b7005616542cb85050522069c00d822319ee36044d186ad1b72312a015c663005e02dc05f81df0cda03040158505052216bc60886050d42016c1398c5b013a1fcc41d80431a4e01cc0798b9118ce2f4461c815308b6096c13c87091855027633185af0d4209cc2fd82910a0a02dc3568237188e33da015c15f0cc600bc05b80bf03be0b5c2d4822f0d3e329c432809d09fe34841a0833f023a045c6af803510420dec79681410fe620ec6938211041a07842e08509005609e46968255037213c4071894902261e5c134876f0df605e408086e083730b5c6078c37189e2e3c614803f0371078601a81e1083217320a0c0b70c6e127c62c8dd5043a0852060c66303fa0304432804f0086014410a8637002b00542f8409d8cc602746d640c189c6048c3bc835c817f07d40fb80bf0cce1e7428285af1626080c5a286630d4202dc13986ad18b60f5c63386150f7e0b741a08d95092e3b9a05fc1f70cda02fc2d485050522198c350827318b605040fd81f115b217d406041f18b5207dc0fa81f1040608de28282910cc61a841398c5b016e18145a2823702be07ec1188c2b0d5a0f5c4cb862118ce2fcc11e8261089200e45628b9084e7371c7418694846f0a4428281ad08962f420fec2910a0a050427183c718b505061488505035a2f4445288e504e6127205fc1f70b5e02fc05b8ca710ca080c0a081f71baa16ba05fc1f70b5e329c27f81f703ea07c4336820303fe07f42d780b7194e219405f8141893e348431b40e381c61214243896a81c7177c4a640bf90ca02dc34f865f0c9610bc13e815f023a07ec5bf823104f618dc4a381171a8a0bf401a8d29069e08dc16e80e30f6a09fc69685210d2605a40a08295017e2faa14ac267052a285458c8b370b662d0214ac6b30d6a1ca43608d7d171a2e2c5ca8b7a84ff1a7c06387250b9909ee08e8b7f0d3e197c325839104f509f665384cd09c61a7c32f864b04f704ac1a7855f1479018e14c81dd16d9004e009806284ef101417442719492219a116c63b0459097660584671825096e0b98171174e1f445e2425994ea242211cc5e316e608e212bc5e30aa6075c2ba408b873e022a126c37d039a2dca123c4090b9d09061cb8d7112a108ce1d7849e8037199401781f70a0a048400d8223006908be32f8647045b18fc32187948057047408b8d8d0055089620d895084470af408182228037006c2a486430f71077e33181de844707dc768421d809e07a20fdc66305720b9a0f9c7151b7907865bf864b006a375c1c8883908363a0c1aa41df86721eca017c02f057607c43dc41d5814a07540b641db844e1eb20eac10510ad072e3338556837f360442b8e04832b0fe4721414f832a053a0d4c2a7039a052a062c229024a256c416831b0c2603120cac22f108106263948d9881b710745f28ddf0c7e036a0b2c04f1b5e048a0b1c6a102a7174c74c414d8cc635b20a5c82d19e620020a1c8c3119e0e04458413f8fbe0e1a095c64b1b2d04962ad8330824312d46e7411f8a1e052a08dc0171b490466024812a822b039457a40db93a21eaa062c08104b102fe59683d317d902be10e8240815b18dc0df40a981b63502053c61b087217a44b340a38a9237b204ec6311a960b8a047c22f10f5022e4048bfc810f08a43ea406184ca0d1c387405f90f201346114027817227c2010c8ef081e231a00bc0210b2e0084330806105662a8c326805f19a6046c0138017176207541128024804f193403080210cc20acc551805f19a6191408a811f05a60b6425e87b5010e16444a885990b2a009a043c087004a0182043c0610566008432681f30ab232ca02fc0210b2a021c0108661011e017c0458061014e164415981db05a6166466d8941004e028c04e804906a2222c3d0833a811700842c88661011e022a053c33d02a5028e01385e51c0e097422b841718b1017e02f82d300421984043808f19b6018415980a31de204f412b82a102c5028e02f82d30042021c2aa85fd170204fa047c0610566) (ReplayFast.packedGroup 6 0x2d40588b3101e6300c1338261182a2ffc4b185c7085e33143ad8be1140606ec36841b58e6603ee35b876a816301bc60680b10022303c22e801f01a603ec35986bd0e821ce4246842f139a32720adc161177503ee00f876a80df0044607845d003e03ec39987310d6e1cac360806f180603b407981d116f101be00f8011181e09941308c0717fe01bc5bc815b18121dac0078b3082b71fa440585090a16057c0ad8bba80df007c074806f166106563558c0881f7007c0088c0f01a61234219843116f230240768c0304ce03ea005c011181e304c00f800b16f203a407680eb1662300c0ca80e7023e30546068acf01c630220cacb3117920044607801f01a6049209ac7d11775049602b87330e5e1adc44a800300d5047e00f8011181e039c5738c14801700446078c1308ba007c06980bd00ee002c5cf805902fa1d24365872f0e2612342178437086630246068c9d0a1214a426b83e51821002e0088c0f1826117400f80d3017a02ec05a800b179203c45808b31180600dc03587f90d7a10dc39c8c0901ce03ee5678c1480e32cc401b8011181e117400f8a5a801701dc0088c0f1826117400f80bb01f61ca444a80570002002c59880f3180601c460684330152104c11d8243047e16c45f0882517fd01c602b8b3100e232ba07dc01f0022303c06986b30e5e123421b84331812303465783e9137e2cc200fc011181e02f41e6801f18220f6c1ea8c091b62302a07cc059173d03be0ff8c0c803f03bc1e68ad501de02f460a801f07ca302200fc01f18260044607845f01a60f7459880f301d203c46018b791792181c21b80890a6e0ec200fc011181e117c07783cd01a602f405c8799195e302460683c307ba01f42188031003e2cc465c80f301d204d45e48c0316f22e7c044826700b205cc68e40ef879a004460780d309ca302c07980e901e2017422d83cf18062de45e48c0900ee03bc360805b182a099c09286cc80b703cc601805d0022303c22d80f1179203a45bc807701de1afc45d8c0703c203cc60180e916f2011c0088c0f01e22f2407786bf0e0603e4364873908b6034c29b81770922181402d40f98022303c05e842f0866303407ac36b12c610a41d58bff0b6215cc0db8be081df011c0448091885e10cc606836b1ab502263ad820d17c1016e0088c0f08b6017402d8c0d008e03a45bc807701e22f240798c0301a608345f0803d0486024435f80951afa10bc0af808881230dac00880d3161a22ec3a48c0704c22ffc4b185c7160e110c49385810afa164408f8dca80b7011c0748b7900ee03c45e480f318060044607845b00ba034c05e80bb161a10cc1b3820d17c200f43ad82430d7e354439488bb04c2104c6038bff0b62180c493868f0b222b446ca81e4802303bc07a8b79166236fc0ca8c1501ea03bc5bc80fb1806034c35a86c100222cc402d8c11006e024404680510c2a33e4217875b012a2f8411d823f0ae605e45ff4091879a2b5202dc3df07b230245678c0a8023004460886b50d821acc38e8195182a03d459880ef16f200dc07c8bc901f6300c06980b903aa076c605805b07ea30243868c1303fe02446be81b5047607f20ffc15f02c22eec08286f480b7065460a84810c2a016a0fecbe1169a2ffa0edc195182a0dc41f687e283ab30340ea8c0b07da30340ea81db181507560088c110d661c740ca8c1501ea2cc402b80ef16f201dc07c8bc901f6300c230881d117613540ea41e18d26304a0edcc0d032a305407a8b3101de2de45678c0903c20e2a008c195182a03e45e481db170a00420edc17702ea075660981bf8d26301a008cc0b0d721bbc0ca8c1501ea2cc402b80f9179203bc5bc80fb1806034c05c801108c20974606869309e2301c5dd83471be1004635980771176301c3498c13002206666af8b9e832b03d459880ef16f200dc0698195033202340358199181611a40ea8c1301f6300c13380f51662015c0778b7900ee03e45e480d30d6606fc3a48171177506660cc8c1103aa304c0ca8c0901f6300c13380f51662015c0778b79006e03e45e483eb195e30342328435101a2eec0df8dbe83ab03ec601826701ea2cc40778b79006e01dc07c8bc901a611ac0bb8d5283a31dac5984199832a302407d8c0304ce03d4598805701de2de401b807701f22f2406983df16361acc0cc8c1308d605dc3a4419981a603ec07a80ef16f203e45e4819518122cc401b83df1636066435c86ef0d6a1b0435b8057180602f405d8b0d037e2eec0b08171046a06d40498091033e1ef46068bff085e08ec1a384690a2a3a046038c0b061e0dc41f68cb4837f1ad436086b3032a302407d8c0304ce03d4598805701de2de401b807701f22f2406981bf11761d246038173173e042c0e88435181a14643bf815d02be06d41898bfe83a30254049823f02be3a2c5ff41bf88ca303428c8cc083331aec38886b50d821adc60182671662015c5f0875b1afa090c21a815f02c20a2c6068bbb033204143de87e708d6304a0cac3e3181611a407d8c0304ce03d459880ef16f200dc03b80d31aa603e45e4812582e205cc08bcbbb0fa22e7a064c8cd033a210a045c69f0cba3b246ee869680c7191c34f8aa480b7182445b404180820b0c040810503ba022c0648017037d01062f1864900b6153c6cb80c90cb6010434085ca8083016c03187e10b3e)))) (q (q (ReplayFast.packedGroup 6 0x303c22d8437037e03c45e480f3180601dc45d86bf0111011e08580d916f20044607804707f6024408583fb01e6300c06c8b790022303c0188c0b003e045c5f0875b0d921ce44bf805b1829045e08583fb003e15cc05b410b81b22de40188c0b00162cc4058810b0022303c22d84e10a4a007c069876b0d7a1ce40f1410b81b22cc45bc801f01f610bc00580d916f200446078433181a10dc604899f016a02f405d8031181602c45e48d791806007c399810b0912058c1fc88b6821710bc06c8b790022303c0058433181a145400f8b0d01ce305407ec7750d1902c65bc8b31006e004400f8197016203f436186e30dda1cb4141876b02161aca089c9d31819042e03b8011181e116c02e80d31982142407a8433181a14645dd816102e2067c0a383230e9103d606980b90126279c07740d9803e03a40758b311792355c0088c0f001600c460580711812116c00f80d30d661aec35e87110e7203d424980eb179203b46018011181e116c02e801f01a60fe445b80d9180e1a4c60a810b181a167c5a7410b84ce017470a819b104d03d6005803101d601c46048bc901da300c0088c0f1816116c02e801f0c0e30541fc81bf01b30c7c1a388bb06ae1f22038c0eb179203b460180e9166200446078c0b08b6017400f80d3017a02ec01d882300d615dc35986bd0d6e1ca439c80710c0a181c60a86930c06301c2d8817515da27845ff85c7181901c60088c0f01d62f240768c0308b6017400f80d3091e30342788bbb00f205c445d804d9706301c3498c148063002c05e8b0d07de23d46e3400b8022303c05e8b0d1826002c2998c110062302c1f78ad5079207042bf4031817202ec05e8011181e304c29b8bc919122de40788b31006e03dc601801f00623034026848901b230541338757181e10dc6048c0300df08ec121823f17c22ffc0298124809b00c460680b9017602f40088c0f0a6e2f246448b7901e22cc407b8c0308ba013411d8243047e2f845ff8b4d104a30542d882670c0e205c3a28736809b02e405d80bd0022303c29b8bc919122de40788b31003e2af2018c011181e14dc5e480f7180602e405d80bd19122de40788b3108ba007c1b3843300621d3436186bf0e421ca440e8527082100c60088c0f0866007c05d823b048608fc5f08bff104a16c420980fb0e59002e609800b181600c45bc806f179203c40268071181901360788b31006e01340088c0f08ba007c3fc80d981ee300c0788b3100ee01740088c0f08ba007c06980bd017210bc21b811518122ffc1b58261085216c406c87050e0e1b34369817b173e2b745dd40d9847e098402e8221036e06cc5f0898301f603640bd817d1776042c5cf406f809a01dc02e8011181e117400f80d3017a05dc03788950d9e1b3439780b10e0a1234598842f086610dc0798c0d1812300c02383fd01e901be0268011181e117400f806f166203cc601826504c2301c5ff81130e661cc4390872b0d82045c606836708662074231841109ba2eec2848b9f0626057208bc011181e034c05d85c7022a1d6c5f081bb104a2d7c11d831302b6025a08ac42f086e258c1b58c088227007c0088c0f01a62c342468493085e10cc302811f181901be0bb8011181e117400f80d3017a02c43998743091a10bc2198437181a30244e687cc809b0044607845d003e034c60a804d180603cc598806f181a10cc24680b10e6501be60a804d180603cc59880f71792017400f8011181e01bc08981b50ea9044e0268c0301ee2f240bb80f316620044607845d003e034c05e85ed0226302405887330e861234295842f0a121f32058c01f01f501be5e480770022303c00f88950d660742026c07700ba0044607845d003e034c13380e70e5e1d246ac817d022d00c60058c0b00ba304c00f8011181e03b40758c03179200c4606807d009a305413386070229013660680e9166200446078c13003e01bc0268c0880df117401d84f4809b30341b3807d01d62f240bb80ed180603a4598805d0022303c22e801f01a602f405d804d17fe098463186b1022a1c842bb86050772180c26a8dc518220fe405b404d809a30340758bc901da300c0748b310022303c03780b1049604962b9817881632cc42768be080df0d9c03e805d0022303c22e801f01a602f405c80bb161a1acc35e871d11761ce436a83b9180e124c2bb84dd0c0a180c5cf868f0b8a043a018c0eb179205dc0768c0300ba0044607845d003e034c03786b30d7a1adc38e873918c600c424680e717fe0d842178963182901be0758bc902ee03b4601805d0022303c22e801f01a62c34037848d0926039c2178605182a047c5ff8c6301621c84018411f92c62c1c2c087b4816303ac5e480e91662007c0048b1a8063007c0088c0f01da300c0738c1508ba034c246842f0eea124c30280eb179205dc0748b31017a02e458683b90e9e13742bb8b9f160e2ffc465873d0a5614243dd84270c8a00c4331813a80df03ac5e480e916620044607801f01a604940768c03017a2c34132826704c2301c60a8bff0b8e01bc214868f0f6901be0748b3100220654607400b8022303c609800b00de30341b880b116f203a40768b311806099c130811f182a2ffc39989630d6e065622281948163304c005806f181a007c05886c30d921adc39c811f180603cc0e840b19826002c0378c0d06e2) (q (ReplayFast.packedGroup 6 0x1c0c78c07068e09940c586e91ab204d2003c011181e001460980eb179214dc07480d3173e185c37686b7001d0016001801f0022303c02e8bc9008a0014604800b166202fc01d86b30d6a1b7c36080471776001c405880500122de2003ccc100a62de402e80490006041c0028c09001601c400f8011166202fc3598729000e303c05a85090fd230341b8877b0245011e0028c09003e004402e800b166202fc3598729000e000c60780b9022205643f3804680a70014604801f002201740058b31017e1acc39480071792000c60780b902c207fc5dd8c0d0222056428487e88017001c02e8bc9000602e40748b79001605845dd88e1009b010c160400b800a30240088c0f01d22de421b80f31806007c40586c90e7225fc60a86930022303c0748b79000a302440586c50dde03cc601800300ba2f2402280d31ade301a003c05d000e002c074816c8017001c5dd815f000a3024001805d1792011400f8011181e2cc405f803b0fd61acc4028b790dbe00260768c03068e33046038509031e05140808b9e800f057c0028c09000601745e480450c8218f4321801f0022303c06980bb161a001c5988057017e1fac35b8b7901da01c404c809b1806340c3d28bff181a1164631400782be0014604800300ba2f2402286410c7a007c0088c0f01a602e458680f301d2300c5bc803f086e202c01886c50d8e1b2437787110e7225fc60a8693180e0d1c13281a3051e120c08780f91aa10016001800500123042002c005166203a45bc80f31806000c02e8bc9008a007c0088c0f01a602e429c800b02be05840ff8bbb181a00c4470845901520c1418a8001000e087c5ff400b800a2cc40748b79000601745e480450022303c4d386f10e720134005836906d6302c6068433109101360088c0f00ba2f240018045134e1bac3608539000a2cc40748b7901e6300c0698b0f0126014c219836b181901160ba8173180e063c5cf400b81d22de4001863d0c8602d4586803d17c2041c022400580ba2f240088c0f017a02245cf800b182200140378c0a800b1364002400b80ba2f240448b9f02e6019c02b80030022303c06987991816116c05880ed1806002c35b8c6317fe071c026807d00f230345dd811117110136033805d17921e6460580b101da300c02b8089173e05cc0088c0f08b6002c35b804d00ce01745e48799181602c40768c030022303c22d805711761acc0074089800604346a5405d8112302405a80bd017635e460180b919122de40788b31000618f4321801f0022303c586876b0d661c0c02e842f086630341b589750b62041c02880350af2071c5f081b717fd014e00180bb016a08ec121823f17c22ffc0de8053057e08c2044c0b5017a02ec6bc8c03017232245bc80f11662000c31e8643003e004460780d3161a10dc55e823b04862f84083804f0af2046c1b085611665011e28480468063000c320863d0c8602ec586823b047e00c2023c7e9181900c66818bfe801f2cc4005c01f1aad002600b810703d1000e0238c09006230440048b31001e2de40758bc90022303c29c80ed1806015c005801f01a602e405a8b0d0112302c22d8091182a099c30380e715221fdc3978b9f000600e445d874902722f84603817102060b845dd8d950af2145c4bd4091801e2de40048b3101d62f2400f8d570022303c0078b79006230440758bc90a7203b4601800b01a61ae4377869316d2301a044c047181202f4037c36907ce0f0a023c03118220024598800f16f203ac5e48011181e14e40768c030016007c03880bf0d7a1ce407380e3182a30341b885831b91003e0378c09008e02d405e800b0176003c5e48d791806002459880311822007c0088c0f0ed62af435986bd0476090c11f87290e722f845ff8d91104a30542d885c713c23032037c047016a02f400580bb001e2f246bc8c0300122cc402ec01f00de2af2023c0b5017a002c05d800f179235e460180091662007c0088c0f085e10cc21b8c0d1812267c2d88047182a117c13386070ed61acc3a385ee808f10bc0058011181e10cc6068515161a03f2007c009166200dc0188c110016007c0088c0f0a722c6c35a86b90d7a1b04377873907762eec0078c09008e10bc2198112808f007c0088c0f01a602e4049848d08b203ba007c009166200c46088037003e2c6c35e87390d6a1b040088c0f0a72002c05c880b01c603ba004c0311822002c00f8011181e034c05c80e901e22de45e48539001e302421b800902be05845dd81ff188a3034284845903121fa2004c0e916f20044607800f181210dc0048c0b01e6300c00f880b0d921ce44bf8c1507e62b52007c009001e302a004c0e916f201dc0788bc901e6300c0188c110016004460780d3008e3024004842f086630341b589c903da14245dd816102e201740a280ff0202352c5cf405d88b6017429c86e70dca1b7c39c80b30dd2290c14381a280130044607845b01e22f240188c110016007c05c88490e661cc4390872b0d82022400483b909b20662044c0e916f203c45e480d30172024c07a815f02c2142402dcc451775011e0788bc901d22de400f8011181e034c21b803f10921ccc39887210e321b044bb8dbd01262e7c25f815f163900c60058031181603645bc810b008e30240088c0f086e03cc601801f00b630544bf87310d82022202dc05d0022) (ReplayFast.packedGroup 6 0x12fc01b8c0b07e62cc435586b90e2e002c27b4037802230241e680091822001c60784bf0766201c20387230e2e13dc29c85331792304c0c3816b141500461e680091822001c60784bf072e0e3c1fe83e71662302c0088b790dfa2f2429c800d11b500463b586b90d7a1bbc39c801109aa13646098b9f1ac22f2429c83bb10922eec21981ed181900463b586b90e2e1acc36b803709ee303429c85331792304c6b081ed00222e7a007c807007e10dc0f9400d89aa13646098d4f173d002e29c8533179233246094009800e303c25f84d1099a3024004800b085e003c006803b0d561ad43798dbd07de302a004c047085e0022023c007181e1344604800d097e000449b8b3100761aac35a86f31b7a0e246058365008b32bc606400d80020f3c1ee8c0b07e22cc2005c00b09a230240038c0f000222f446d843709122de4471804915b202aa005c4d11812001c60784bf00120f341f78c0b06c600340228b310076002c3554045899a09da006c4d118120fbc60584cd000210dc2188b790dfa30d45e4815f02d22eec006800f84ee2cc2006c17101ca1aac35986b90dbe1bbc0d085371826353c5cf84db0a1a2762004c4d11812001c60784bf0002002460583f1195e2cc460683dd00761aac2188365001500262688c09000e303c1e7800880172d9435a40098002229c28281ef086e2de40248a9d0155001e0008007001230240058db509421dcc239800d1d921412006cc13181630441e884d503bd002e004800f181a0ffc7298c111812001c25f800b194e00340228b79086a230427588c6808b001c0078c0d00120ffc72984bf001600346088001161a012472284d315b208b425289f308de32dc5cf400d939e2362005cc11079a3034000840307da2cc4605800b08c2304c2388cab0a62353c2528bc902de325c5cf85f301ba300c26c8c1504ce0032007c007000211b4250800f003f0ffc608400f800e11b400484e11ca61eec269400987ea0022005c36709aa1cec01b8bc90dfa2de2004c007161a0022003c00f000e302c0908ae4800f003c0908c11097e002c5e480071812394c1e883630e76007c60984950a6205bc0c9818d03220b8c5dd8b9f0202136409986dd0e7e194c27c403787b200c2003c39f072e003c6088001016e0f64003401183d62eea005c00f00160ccc008403194de1daa008cc111812394c6558ba51ac2304c5dd8b9f09ae31bc386400f801610bc25f840109a22cc4604803b001e0044605808d1b7a1c6c35e876b00d62de406f824f180500461f5846f1586346a007cc0908022cc40008bc901ba0044007808d08de129c282859313dd007e6dc8c0b07a2077c26c84d5173e304c0c880c6801710bc25f8001161a002c5e4801f182200c41fb8397087a2cc46068037181611bc5ac403780020f641b3873b182632943528b4880632c3460484d30c76190c084822d026e2e7c0188037007b100c5984037879a10bc25f803b16361ad43798dbd07da302a018cc11161a20ec2288c0b00aa26ea00fc4bf000210042688b31181203740078011011a11bc30f401181ba003c01d806b0d6a1bcc6de838918160d846dc400f80760f341f5806b18161ad43798dbc8017002c1ff8d61173e2c3460881c51caa08b46558c1309ae21f465387b111c9002e00584d1087a3044606800f099e146c6098ba51776142c47388ad09d22362007c1af0d52363a005c67d161a002c6d98d1a801711b41958cba801336cc24f40078fea2cc2002c017024d000e00b8128800300045bc80e91662015c0768c03000a304c0048bc902ee00446078537000e1174001801f01a602e40078bff001608ec6ab80610d661ae435e8c070dde1ce406081a50eaa2eec1438d58801f015c0bb845d18c61adc6ab400b80022de40748b3100ae03b46018005182600245e481770022303c29b845d0006190431e864301a602ec58681c70462340c1878bbb180e01e41a389c080030014609800917920044607853708ba007c069807700161234398872f0e6a1b04377800f0316024c000803d006e22545f08b31040a300c1428096801f00245e480070172057c0b0805a8017004460784371812001c0088c0f017a10bc21987cd18190026003800518262e945dd817b000600240de80b9017602f46448b7900ee03c4598803701ee300c0088c0f000a304c22e801f0ed601b435a826504ce09843608c07182a2ffc493830f0462171c11d874d1819002605c80bb017a32245bc807701e22cc401b80f71806004460780051826117400f80d317c21dac03682430d6a099c13086c1182a2ffc3a68095022a3032003c0050006190c284851d000e057c0088c0f000a304c22e8003017204446aa8157180e0c540bf8bff00122de407480ed01d62cc46018bc9119614dc1a386ef0f210026001800702be044405c8157062a2ffc03d8d55180e09b40028c1302fe00240268b308013004460780051826117400f80371605001e001801f000e2de40048bc901e22cc4005800f173e01144ec80311775011607d86e2806303dc60180f11662007c0188752801f04343f2400b800a304c001817b02fa05fc5dd8b9f180e0b7c7324009800a304c0bb8011181e14dc06981a1000a304c0bb8011181e14dc22e86e90e8214aa003c011181e0014609845d0006034c07480ed01d62cc46018bc900ae))) (q (ReplayFast.packedGroup 6 0x2c038cd3b00c101be00b8d111e5d01b604e8d2880d720f4429819d10bd01a606488968037199c2d682f90b46006a030c061111d019e27483bc80c301742d680611122017434f865d00b20ef4274888c808f176402340618b52017202fcec5001501764498efd1119016e006850480b30c24700400980a2138c09180091dcd015e1b681e4809b033402640558106023a026c0cf0f35011e20583830a86029a01fc04101b5009663e8be71e0d007e00b8302801f16c44778021190100362d5806909f60034270803f04b214ec47c400d80d213ec02384fb001a007c1cb8017001601a447c88e50ac2003c47782410091003e325800f00aa009402640558a5e25445b889c3014a1464694816c809b002c44982ab0ac209c4165401f801a13ec034804d120e007c44985b900a623ba023c5a511fd007e03484fb009a241c006815f121223e4270804708120154477801f0079015601f84fb00d231fc472404780d213ec0268907007e23e448484e1008e0e5c2eb8b7680a713ec03488e5096200fc47c890909c21e1446383970bae277a026c04d007e13ec03488f912121384023404d89f601a400b800b0b62013469d8892809b003427d806911f223942dc8025048223ba01fc06909f6242427088f9001a057c29288e50a4e23bc00b800b0b72224c00f89071c5e102458b813d043634c4481831f0b1e198447f8e4d0d39007e7178409162e04f425985b11c72231c3ff8d391a62387c13580d71a7e0b32006c06909f6242447c84e10c96213c00688ff003e12cc01f85251c5e102400b804b009a241c2ec8e39197a231c78088a4809b343c2f485eb120619846b3869d0a6a229201fc06909f6003401f80170097002c024c271059900fe03484fb11f22424270803f008f1e14463403f80d213ec32584e1109e23e462a89c31149007e03484fb11de01a427d884f11f2239425885270ece224c2708e0f114a143429d8409090209646a18397027a11346c385d710fd003603484fb11f2242447284e1001a23bc25885270f0a231c286801f0a7500361cd84b300d213ec47c890909c200fc0278017001a048c29281050f0a148446384090b1e240c02582ce807f0e6c259806909f62424270858f16e6240c483803f142e102410d403f96e6241c01f80459112005c1a9800a807f12cc42788f912120ae42a585eb0b6e085c4598a2f114900f600b800a802326a4773400d896614740278dec801700340058874801f0c2c25980111335002e005800f0d3e19744388f4307790036333800c80430084483403b918e26dc42740379b4e176a018c1dd00bd007e240840919a90046024810502d2048a007c5a910e500364378efd10e9002e2d6886a800f0034175800b155e005c00389a4801b165c175400b8b462ab2003c62d060e33f455a8647039e254c2b0869f0b5a298464980ae800714240f3400180160f34006800f1812000c022815f000210bc2208b79007e00f43b580d51bd10006006800308da0004252800d161a36ca001c00d0016007c003801100062cc40078c09181a0d94006800b079a0fb46058461006e2de43b5843500621acc26a87291826104423881911bf900de606800b001a0fb46058461001e302400080070022000c598803b00ae01f41e6807f006e057c0b5816917922eec06e8b1b0fb205c43598c130e9211c40c8825f01a100de024800703620046606800f1812003400583cd00022e7c1ff83ed080630446058b3109b200ec0088031103a2de43918727186a1b6c35e842f03d62c6c38f8bbb179214240c0897a8023003c604803b00160f340af823516f205ac0b48bc91776344c58d400f801a0fd400540038206010c001400d801a30440038ca707690036607800b002200dc022804718121aac35e87390d721bbc35986df0dae019c5e480e500160f34003800102be1fac5bc8169177601e40b881a10a6e304c6a78501173e00340f589d9001e123c640404787f2002a022c00700090046607800b00220fe460440118016004401bc40516610046003800100ae038435586b30dae1b7c0088c9b024e06b40d58c1302de060c0c0818508ba2e7c5dd8281180e07ac08081311ab20c944478527029100460af816b0021002e00384ff001500463f58b78801f03940008b0d1662015c01d86ab100a1acc35c83450dde0684241874904be0a1c60182a504a23832006cacb185d002e0038c11194e08aa004c56d0cb5001e0038c0f001230440078037115e0034605800b06d2001c60780091822003c2998dc11825002e0088b31000e303c0048c11001e00346058c091ca6002c35586bd0e72038c0224011800e303c0048c11001e00346058011173e00dc02c8d271792039429c81730fb60134604804706e2048403a8c0c809b001c60780091822003c0068c0b00222e7c01b8d27179214e43ed817301ca01641b4804784221f8c6018c1501ce117c13386ae806f000401b4011801e00246088007181e0004008803787c224dc5984011801230440038c0f001e00346058011182614cc45740119b86394c65f400d801230440038c0f07aa003c00681de801f00246088007181e12fc1e680111812394c0238c0b001a003c01b8b78808f0fcc59886ab0d7a1ce400580e3181a11d464e8583085e305422f8d3c806f00240088e5318120f346088007181e) (q (ReplayFast.packedGroup 6 0x37bc0358025002e006c41f8ca70b46082c10787a9039e2fa2012c03f1bde00940358289003700fc6f7801700161da400d835310ed009601f8def01ba20f442f8853000a009206ec2891136150400280be8077328401d8d9b1bf9003e048800f03e2134a053c081014d03465d680a380961302050c0ab08a500d6051800f014200d2047c4cd02ce034404740c1810e03040dc40c5818a2f6202cc92d164e016459240db81a206e406380d998ba2f042858c5681af02ac00740d59dce134a053c085001d028e05180a7001d00ee01d8dfc81a3034463040998132050a069c04b19a10346634850b178502a6048808e814b17fc05480a5169501661ea805881930f4c02c40c787ae0162062c3d900b103061ee8058817f122c02c40b787c20162059c3b700b102c62748058801f148400740af8a46003a055c41d001d02a6211800e814f109400740a58a5a003a051c4b9001d028625d800e81130db4044409b84ee24da04cc561027d025e5e7867717b5017e02f81f8812b16a401f4093890a0162048c4b3001d023e28d800e811b21446974089899e0822043cc53189a142c5df407b855a101c02c401386a6004a02ec05d1dcd011602284a880eb011454f4011808a0042004c045001101c6022858c80df01144d54067808a2a92032c0450cb5017e02281c280bb01146ca400580de16b4002404f808a013c08d405b8392127a02ac63700b1014e243805880970e1402c40479c92016200fc0451925003e0378005001e007a022c647000a192c0e540418b2e00fe037800480771a6423f8696806716b417c802a806300c40378a3a806300ec331803314721a7c2d68a270ebe1384018403b808a28cc01d8a3b008200fc51a80171baa261c781893c808300fc51a80451466010451388291451011601d85a3147500fe2cb803e808316b401fca3b00771ec44e540338b2a28d42d48cfd147500c61de80068043019448b400f8b52003a00fc5a311d1003e476801f0d3e19740078021000e019c54c4021801e239c34f865d09de0ef200fc01f0d3e003c30c88bf1052165c475401f807a21740e7859704e9003e3c988ef0b5a0c22002c01704de003c2598005081238bc290805b00f61a2403a400591f200844638005121209bc007874b06fa016c72940058b3e23fc137801f120e005c0028271001e016c34d400f803e241c47c8021001d0016137800513622292007c00f11c9008600288a50142005c00288a504de192c4e1804a803f0014452801f11fe19242ea8cbc803f011400288a5002e002c50689031e060bd44334005802e002c00f8907006223fc010808d02a6005c005801f0062213c002834511f20234225808f085e0d3413282cd0e16335a018c0050075008600289090122007c4838867002e017a002c0170016001447f803100420222018c005003e005c046800a8043001447f80170016007c48385e500ea0d4c4448141120619940fb82ec800b005c0058033000a010442782cd039a178c0fd88f8800b007c4838005004200c2019c867003e241c2c88979120500c610d8092803f011c481801f118e005c00288ef007e015402e8783006223fc2d78e5d060e15140e6827106fa235c02984a30066134a018c01f118e00fc484805500ba00c42d288670c1a0162023c095003e00fc48480170016158446385990c5a01640238270807f1654481805500ba007c4638071006223fc414803e80e3167c433801700163c0c47f403f8b5622e2012cbd500b1007e00f805500c1007e00b8345004a24242cf803f0452069c138814d0ace007c585403f802e00fc01289091daa23fc138837f0729009601f85d7000a23bc00b802511ae01c40438867014a08643d682831d9a21a2043ce79063e0c6c18b813d0c82091c70b4071800a00fc00b8783042e08a44338289048a39e40e68271063e2dcc0438393029d00963c18071004a23fa038c017001601c4044cecf10cd01c601f82290f5a01260e68017059a002a01fc01700160224481803f11fe3b3c72e8867039a38d40a5403f8092242403888d70f0600962a7803f1272219c0e680248113022404ac59111fd022600b800b1d9e1fec433404980e2235c325801700160d14044859f00910226062831f011d01c600b800b00e223fc7678867059206a41664071802e07d4005403b8b3e2422002c26f000a00ec47f84b300b62822002c071000a005c0444083802e38d40054071800a015402e803b11fe17542a780170f060e9404182bf00e2143a041c38d09c501c600b800b0cc6025202ac0171a76002a01dc8f9012e231c0418097068a005c0058561011a00ec69d805500b900ee02d884f012e23e400b800b0ac2023414d807b051a335c083803b1c7a01c204bc01700160014038805b096615843c18e551ca604842a4837d02aa26e2002c017000a01d400b800b14ee02561a988888127164448140918b3e23fa047c8a508960d2a046c8f9118e23fc04680838106235a046c2c5011323e448388e500b6003c2598e530f3e1524082812302a201d2041c80f11c901fe093864b13b50196032806f80de19ba032c017049201943c04033896e12cc25a8033023a00d202acf2b023a0e340a88055057e0c72019c0330bb2157411385cb1772173a03ecc3318920d1c5e7407b8f5e028a03cc0bb1a9901de0e9805880eb) (ReplayFast.packedGroup 6 0x28017005201040018001000623ec00180d1147d000600088d0800700040018009012a001401488d5014623f2001c009009200ac04a8005005a001c01480d50002002c0938029002a220c00680bf001e03c4031800310c1003e0008029001d001e000802900de00c400380bf190e1504011885916da003e1d3849f013231ca006c02911e1002600080050619000e046806080030014000802d0052025402080ad000602d406184a7001227a400640098006005c00780e900ce1032001c02d008202b404a8001002e00440098009000604146f689c500a23514006400981ce002424f800c8007004c00880d9005a0104056809500520054000801701d2007c00e80250006006403980ed0042006a012c0e9005a0104056800100e20032010c0b100ee002c42f8ec311e10076074802d001e007c00b8011003a00a40108643096e022408c82531de10086074802d002e0044020802901ce152409580448027005c00884e3003a0104014802d01ce024405e8549008a37b405580348023003c000802d008202b4074802f001a039c014806701060172007c029002e002c0208005002600b40008011004201ec1be801500560124008800f16da0b2415482ab138e15a44974021802a025407380e91a8a01e4034400f800a0254016801501ce03a40108d45025a00ec0074021800a00b400880010026005c073807b074202240228ded01ae039c002802d012a00940248011002e0004009807b074201fc2a1804501b2005407480370076032c04585e90b86008401f856301dd004600a80e7000a00040168013002e004400a809501ce03a4269807b0122009c01d400184260002016c0c1000100ae1078000804b08040004019807e016200ac08f0001003600080c100f500060028029001a000400b8032801b009404a80a5010200640168085016a030c253802900ae0eb4553801507860032012c02b00720204016808501862a9c0eb80a907860092015c001002e00a401540158002005c0eb802a801b036c05740018052001404a8017001a0054000849f01d2007c005887d11ba3b0c42d4015812a264c00a80bf00a62b244fb8a871d8603c44ae4015812a2b344ff8ad30126005201cc4ff014900565448ec301e2257a006c0e901ce0254002803d0082029427084ff001a005405380f301b201b404e80eb00c6322404f803b0bae028200ac197000a029427f8095001a0104009803d016603a40738039002e019426681d900be010c02a8015009e0852021c0a5099a005c07480e70422026c021807d017602e406e812b00c6011201ec0050072010401e88df110a03a404a8047001a23cc48080bf190e007c431404781d202540238aeb15f602fc000849f01e203d44b7404780b6012c0038ab9008e013202dc0a509c23b0c668804d800e2ae44aa80bf0002007c24f403981c6032402080cd000a025400b804d001a033c00580d301aa02fc0008ce7000a025407480e700820244035805f0072013e00f804e809b025405284e10062021c06f80e100b602fc0008cd106fa013403a80e4809b025424f80e90bae0132043c087014901a6095809e801b0294006849f03de000201fc03f016e031c04b4039894e316427340218c12008403488e280430004107808f16ae307463c8c4317662fec63a846100720084443812f11c501a605888f680b32c9c0628bde8047008c034403b804600ea01fc059007d00ce019803e81eb1fc401f40f3804621b2036c02300da00fa031c063007d022e011808b007d03c66ea803e813b027401f409f8046027a039c02300e503be01187a881db008c42640eb80461f82074c69f007d039e32e803e81cb008c52740e380462262018c023006103860118a5081bf008c52340dd80460d0a06cc02303590356011889c81a7008c45140cf8046226a066c023113d03260118876818319dc01f40bd81220352000c03f0b5a00fc0008ca68027219401f4001807e19c433980010b2e09ca000c0170016019402a87f3041a08445c7820317e230dc009800080cb07a4690803f0ce215b4032406b819a02f4067847100d502b62628372812f025c01f40a7807e21940598096814b329c01f408f85f200fa043c4e101a5013605580a5009901d632c85eb0a9602cc2bd406f80960c1a011c03f0b5a00fc011898c80b7149c32b80b30959008e01f8def09a2008a014c5a3007d008e01f8def0046084433b80290d4e0d7c6768358804700fc0378def09f6165c011802909c60f1c206801d0cee1a9c2d18e5b0cda059402d8055002b005401f406f807e02546f784fb0b2e008c01484e3078e19dc3c7805480d7347c054405b9a160d5a026cc21093d00be033805a805300fc3538def0cee13ec6848937007e1a9c6f786771a1219c42d4882f0b2e01ac27d80c9014e00a40178b09093e129c033843f009a0d6c0b38025804a021a017c03f005237bc27d806b0cee165c33885a90d4e342406480a7004601541e3806f00ea019c017835b1cb60c44193402f807e13ec02a8caf02ce03040474029807e37bc33886770b52165c03584fb0cda00bc00c8029005a030c0ec8bb5078a346c05640a7807e1a9c6f786771a12029a064cca51b8e0152053c03f0122029c6f7867101523cb44f6406b807e13446f740258372032406c401b807e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24031 : (runProg 6 (evenMask 217) (s24031,get4 s24031 0) p24031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h74 h76 h84 h94 h107 h110 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s24031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4584,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5479 u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1862,Z7570,Z1862,Z1862⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4806 u12 12) u76 76) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5713,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2030,(R u127 Z3242 127)⟩,⟨⟨(R u1 Z398 1),(R (R Z4895 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1438 84),Z5860,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R (R Z2291 u76 76) u107 107) u112 112),Z3506⟩,⟨⟨(R u71 Z733 71),Z5324,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1723,Z6977,Z1723,Z1723⟩,(R u116 Z2644 116),(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4666 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1046,(R Z5570 u112 112),Z1046,Z1046⟩,⟨Z1909,Z7634,Z1909,Z1909⟩,(R u116 Z2923 116)⟩,⟨⟨Z291,(R (R Z4834 u12 12) u76 76),Z291,Z291⟩,⟨(R u84 Z1225 84),(R Z5758 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z2078 u112 112),(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u74 Z486 74),Z5049,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1554,(R Z6783 u28 28),Z1554,Z1554⟩,(R (R Z2346 u110 110) u125 125),Z3645⟩,⟨⟨(R Z780 u12 12),(R Z5373 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1756,Z7227,Z1756,Z1756⟩,(R u116 Z2706 116),Z4246⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4739 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R Z5623 u107 107),Z1082,Z1082⟩,⟨Z1954,Z7719,Z1954,Z1954⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4852 u12 12) u76 76) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),Z5786,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3373⟩,⟨⟨Z615,Z5247,Z615,Z615⟩,⟨(R u127 Z1598 127),(R Z6842 u28 28),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z3750⟩,⟨⟨(R u65 Z849 65),Z5406,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,(R Z7355 u28 28),Z1803,Z1803⟩,Z2749,Z4379⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4778 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5665 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R Z7754 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4872 u12 12) u76 76) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1386,Z5826,Z1386,Z1386⟩,Z2242,Z3443⟩,⟨⟨Z654,(R Z5283 u107 107),Z654,Z654⟩,⟨Z1659,Z6911,Z1659,Z1659⟩,Z2560,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R u84 Z905 84),(R Z5457 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1836,(R Z7491 u28 28),Z1836,Z1836⟩,(R u126 Z2815 126),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4603 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1010 84),(R Z5488 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1871,(R Z7589 u28 28),Z1871,Z1871⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z261,(R (R Z4811 u12 12) u76 76),Z261,Z261⟩,⟨Z1197,(R Z5722 u107 107),Z1197,Z1197⟩,Z2044,(R u127 Z3246 127)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4901 u12 12) u76 76),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6014,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2295,Z3545⟩,⟨⟨(R u71 Z742 71),(R Z5345 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,Z6988,Z1734,Z1734⟩,(R u116 Z2649 116),Z4116⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4683,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1058,Z5598,Z1058,Z1058⟩,⟨Z1920,(R Z7647 u28 28),Z1920,Z1920⟩,(R u57 Z2941 57)⟩,⟨⟨Z295,(R (R Z4839 u12 12) u76 76),Z295,Z295⟩,⟨(R u57 Z1239 57),Z5765,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2082 u112 112),(R u126 Z3305 126)⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z5201 u112 112),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨Z1580,Z6789,Z1580,Z1580⟩,Z2423,Z3661⟩,⟨⟨Z798,Z5380,Z798,Z798⟩,⟨Z1760,Z7266,Z1760,Z1760⟩,(R u116 (R u84 Z2710 84) 116),Z4271⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4746 u12 12) u76 76),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5634 u112 112),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1963,(R Z7734 u28 28),Z1963,Z1963⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R Z5796 u107 107) u112 112),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z3380⟩,⟨⟨Z625,(R Z5251 u112 112),Z625,Z625⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6847 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2515 57),Z3757⟩,⟨⟨(R u65 Z856 65),Z5432,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u107 107),(R Z7413 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R Z2766 u125 125),Z4423⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4786 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1141 7),(R Z5675 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R Z7760 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z361 71),(R (R Z4877 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,Z5835,Z1391,Z1391⟩,Z2247,Z3469⟩,⟨⟨(R u74 Z683 74),(R Z5294 u112 112),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1689 65),Z6920,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z4000 u12 12) u76 76)⟩,⟨⟨Z915,(R Z5464 u107 107),Z915,Z915⟩,⟨Z1848,Z7518,Z1848,Z1848⟩,Z2825,Z4539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4636,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5494,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1893,(R Z7593 u28 28),Z1893,Z1893⟩,(R u116 Z2905 116)⟩,⟨⟨Z268,(R (R Z4823 u12 12) u76 76),Z268,Z268⟩,⟨(R Z1207 u20 20),(R Z5736 u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2054,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z430 65),Z4977,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,(R Z6542 u28 28),Z1485,Z1485⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3550⟩,⟨⟨(R u71 Z749 71),Z5353,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,(R Z6997 u28 28),Z1743,Z1743⟩,(R u116 (R u84 Z2696 84) 116),Z4222⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4703,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R Z5610 u112 112),Z1070,Z1070⟩,⟨Z1925,(R Z7689 u28 28),Z1925,Z1925⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z314 7),(R (R Z4843 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1265 121),(R Z5770 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u57 Z2095 57),Z3328⟩,⟨⟨(R Z514 u12 12),Z5211,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1585,(R Z6808 u28 28),Z1585,Z1585⟩,(R (R Z2449 u107 107) u112 112),Z3690⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5390 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1764,Z7278,Z1764,Z1764⟩,Z2719,Z4300⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4768 u12 12) u76 76),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1118,Z5640,Z1118,Z1118⟩,⟨Z1973,(R Z7744 u28 28),Z1973,Z1973⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z333 71),(R (R Z4863 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u74 Z1322 74),(R Z5803 u107 107),(R u74 Z1322 74),(R u74 Z1322 74)⟩,(R u74 Z2177 74),Z3386⟩,⟨⟨Z635,Z5269,Z635,Z635⟩,⟨Z1640,Z6859,Z1640,Z1640⟩,(R u121 Z2541 121),Z3854⟩,⟨⟨(R Z885 u20 20),(R Z5436 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1820,(R Z7449 u28 28),Z1820,Z1820⟩,(R Z2771 u125 125),Z4447⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4792 u12 12) u76 76) u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1158 71),(R Z5687 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z7799,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4883 u12 12) u76 76) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1422 84),(R Z5843 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2254,Z3475⟩,⟨⟨(R u7 Z707 7),Z5301,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z6949 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2599 116),(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨(R u84 Z945 84),Z5468,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1853,(R Z7526 u28 28),Z1853,Z1853⟩,Z2852,(R Z4556 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4652 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,Z5506,Z1025,Z1025⟩,⟨Z1902,Z7613,Z1902,Z1902⟩,Z2914⟩,⟨⟨Z287,(R (R (R Z4829 u12 12) u76 76) u107 107),Z287,Z287⟩,⟨(R u84 Z1219 84),(R Z5753 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2068,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u74 Z476 74),Z5019,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6721 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2336,Z3635⟩,⟨⟨Z761,Z5361,Z761,Z761⟩,⟨Z1750,Z7018,Z1750,Z1750⟩,(R u116 (R u84 Z2702 84) 116),Z4231⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1075,Z5614,Z1075,Z1075⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7693 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z4847 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),Z5780,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2126 121),Z3355⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5220,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u127 Z1592 127),(R Z6829 u28 28),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2472,Z3696⟩,⟨⟨(R u1 Z823 1),(R Z5399 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R Z7310 u28 28),Z1787,Z1787⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4774 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u94 94),Z5650,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1981 7),(R Z7749 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R Z5812 u107 107),Z1358,Z1358⟩,Z2198,Z3425⟩,⟨⟨Z647,Z5275,Z647,Z647⟩,⟨(R Z1654 u94 94),Z6901,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u121 Z2548 121),(R Z3939 u107 107)⟩,⟨⟨Z899,(R Z5445 u107 107),Z899,Z899⟩,⟨Z1827,Z7469,Z1827,Z1827⟩,(R u126 Z2807 126),(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4801 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z5703,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),Z7833,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3120⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4887 u12 12) u76 76) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1429 84),(R Z5850 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2266 u12 12),Z3498⟩,⟨⟨(R u7 Z716 7),Z5317,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z6961 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2632,(R (R (R Z4024 u12 12) u76 76) u112 112)⟩,⟨⟨Z969,(R Z5475 u107 107),Z969,Z969⟩,⟨(R u116 Z1858 116),Z7548,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u127 Z2859 127),Z4568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4592 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5481 u112 112),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1863 116),(R Z7578 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2874⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4807 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5714,Z1182,Z1182⟩,Z2038,(R u127 Z3243 127)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4896 u12 12) u76 76),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1443 u76 76),Z5866,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R (R Z2292 u76 76) u107 107),Z3517⟩,⟨⟨(R u71 Z736 71),Z5325,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1724,Z6978,Z1724,Z1724⟩,(R u116 Z2645 116),(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4668 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,Z5575,Z1053,Z1053⟩,⟨Z1911,Z7639,Z1911,Z1911⟩,Z2928⟩,⟨⟨Z292,(R (R Z4835 u12 12) u76 76),Z292,Z292⟩,⟨(R u84 Z1226 84),(R Z5759 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2079,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R (R u74 Z487 74) u76 76),Z5052,(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨Z1555,Z6785,Z1555,Z1555⟩,(R Z2347 u125 125),Z3647⟩,⟨⟨Z782,Z5374,Z782,Z782⟩,⟨Z1757,(R Z7228 u28 28),Z1757,Z1757⟩,(R u116 (R u84 Z2707 84) 116),Z4248⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4741 u12 12) u76 76),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1088,(R Z5625 u112 112),Z1088,Z1088⟩,⟨Z1956,Z7723,Z1956,Z1956⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z326 71),(R (R Z4853 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1282,(R (R Z5789 u107 107) u112 112),Z1282,Z1282⟩,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z3375⟩,⟨⟨Z618,Z5248,Z618,Z618⟩,⟨Z1600,(R Z6843 u28 28),Z1600,Z1600⟩,Z2507,Z3753⟩,⟨⟨(R u65 Z851 65),Z5413,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),(R Z7357 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2757,Z4399⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4779 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),Z5668,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R Z7755 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4873 u12 12) u76 76) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,Z5830,Z1388,Z1388⟩,Z2243,Z3445⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R Z5285 u112 112),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1663 1),Z6912,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z908,Z5459,Z908,Z908⟩,⟨Z1845,(R Z7502 u28 28),Z1845,Z1845⟩,(R u126 Z2816 126),(R Z4520 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4608 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5490 u112 112),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1873,(R Z7590 u28 28),Z1873,Z1873⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z263,(R (R Z4814 u12 12) u76 76),Z263,Z263⟩,⟨(R Z1203 u20 20),Z5730,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2047,(R u127 Z3247 127)⟩,⟨⟨(R u65 Z424 65),Z4931,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6362 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2310,Z3546⟩,⟨⟨(R u71 Z745 71),Z5346,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,(R Z6993 u28 28),Z1735,Z1735⟩,Z2665,Z4191⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4688,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1060,Z5606,Z1060,Z1060⟩,⟨Z1921,(R Z7648 u28 28),Z1921,Z1921⟩,(R u57 Z2945 57)⟩,⟨⟨Z296,(R (R (R Z4840 u12 12) u76 76) u107 107),Z296,Z296⟩,⟨(R u57 Z1242 57),Z5766,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2083,Z3318⟩,⟨⟨(R u74 Z491 74),Z5202,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1581,Z6792,Z1581,Z1581⟩,(R Z2425 u63 63),Z3663⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5383 u107 107) u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1761,Z7267,Z1761,Z1761⟩,(R u116 (R u84 Z2711 84) 116),(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4747 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R Z5636 u112 112),Z1108,Z1108⟩,⟨Z1969,(R Z7741 u28 28),Z1969,Z1969⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z4860 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R Z5798 u107 107) u112 112),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,Z2164,Z3382⟩,⟨⟨Z628,(R Z5261 u112 112),Z628,Z628⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6852,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2518 57),Z3818⟩,⟨⟨Z859,Z5433,Z859,Z859⟩,⟨(R Z1817 u107 107),Z7418,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z2767 u125 125),Z4427⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4787 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5676 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R Z7763 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z362 71),(R (R Z4878 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1392,(R Z5838 u112 112),Z1392,Z1392⟩,Z2248,Z3470⟩,⟨⟨(R u74 Z689 74),(R Z5295 u112 112),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u65 Z1692 65),Z6921,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2587 116),(R (R Z4002 u12 12) u76 76)⟩,⟨⟨Z917,Z5465,Z917,Z917⟩,⟨Z1849,(R Z7523 u28 28),Z1849,Z1849⟩,Z2826,Z4543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4642,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5497,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1894,(R Z7594 u28 28),Z1894,Z1894⟩,Z2908⟩,⟨⟨Z269,(R (R Z4824 u12 12) u76 76),Z269,Z269⟩,⟨(R u84 Z1209 84),Z5741,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2055,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z431 65),Z4989,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,(R Z6554 u28 28),Z1487,Z1487⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3613⟩,⟨⟨(R u71 Z751 71),(R Z5354 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R Z6998 u28 28),Z1744,Z1744⟩,(R u116 Z2697 116),(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4704,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1072,Z5611,Z1072,Z1072⟩,⟨Z1928,(R Z7690 u28 28),Z1928,Z1928⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z4844 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1268 121),(R Z5771 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2115 121),Z3351⟩,⟨⟨(R Z515 u12 12),Z5212,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u127 Z1586 127),Z6811,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2459,Z3691⟩,⟨⟨Z811,Z5394,Z811,Z811⟩,⟨Z1765,Z7283,Z1765,Z1765⟩,Z2735,Z4303⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4771 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,Z5641,Z1121,Z1121⟩,⟨(R Z1974 u110 110),(R Z7745 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z3021 57)⟩,⟨⟨Z334,(R (R Z4864 u12 12) u76 76),Z334,Z334⟩,⟨(R u74 Z1328 74),(R Z5804 u107 107),(R u74 Z1328 74),(R u74 Z1328 74)⟩,(R Z2183 u110 110),Z3388⟩,⟨⟨Z641,(R Z5270 u112 112),Z641,Z641⟩,⟨Z1649,Z6864,Z1649,Z1649⟩,(R u121 Z2542 121),Z3866⟩,⟨⟨(R Z887 u20 20),Z5439,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,Z7461,Z1822,Z1822⟩,(R u126 Z2800 126),Z4472⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4796 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1163 71),(R Z5689 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),Z7808,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u116 Z3114 116)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4884 u12 12) u76 76) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1424,(R Z5845 u112 112),Z1424,Z1424⟩,Z2256,Z3489⟩,⟨⟨(R u7 Z710 7),Z5308,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z6950,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2602 116),(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨(R u84 Z947 84),Z5470,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u116 Z1854 116),(R Z7527 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u127 Z2853 127),Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4655 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1028,Z5519,Z1028,Z1028⟩,⟨Z1903,Z7614,Z1903,Z1903⟩,(R u116 Z2916 116)⟩,⟨⟨Z288,(R (R (R Z4831 u12 12) u76 76) u112 112),Z288,Z288⟩,⟨(R u84 Z1220 84),(R (R Z5754 u107 107) u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2069,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u74 Z483 74),(R Z5027 u107 107),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6757,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2342 u110 110) u125 125),Z3641⟩,⟨⟨Z768,Z5363,Z768,Z768⟩,⟨Z1752,Z7027,Z1752,Z1752⟩,(R u116 Z2703 116),Z4239⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4724,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5615,Z1076,Z1076⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7705,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4849 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),Z5781,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2128 121),Z3357⟩,⟨⟨(R Z545 u107 107),Z5233,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u127 Z1594 127),Z6835,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z3725⟩,⟨⟨(R u65 Z843 65),(R Z5400 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R Z7322 u28 28),Z1788,Z1788⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4338⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u94 94),Z5653,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1984 7),(R Z7750 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z4869 u12 12) u76 76) u107 107) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,(R Z5814 u107 107),Z1373,Z1373⟩,Z2204,Z3427⟩,⟨⟨Z649,(R Z5277 u107 107),Z649,Z649⟩,⟨(R Z1655 u94 94),Z6905,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u121 Z2550 121),(R Z3947 u112 112)⟩,⟨⟨(R u84 Z901 84),Z5446,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1829,Z7470,Z1829,Z1829⟩,(R u126 Z2809 126),(R Z4487 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4803 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5705,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u71 Z2021 71),(R u126 Z3200 126)⟩,⟨⟨(R u71 Z370 71),(R (R Z4889 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1431 84),Z5854,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2282,Z3500⟩,⟨⟨(R u7 Z720 7),(R Z5318 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z6972 u28 28),Z1706,Z1706⟩,(R (R Z2634 u52 52) u179 179),(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u84 Z997 84),(R Z5476 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1859,Z7557,Z1859,Z1859⟩,(R u127 Z2860 127),Z4571⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4594 u107 107) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1008 84),Z5485,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1864 116),Z7584,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2878⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4808 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1184,Z5715,Z1184,Z1184⟩,Z2041,(R u127 Z3244 127)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4898 u12 12) u76 76),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1447,Z5869,Z1447,Z1447⟩,(R (R (R Z2293 u76 76) u107 107) u112 112),Z3519⟩,⟨⟨(R u71 Z739 71),Z5340,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1726,(R Z6982 u28 28),Z1726,Z1726⟩,(R u116 Z2646 116),Z4084⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,Z5584,Z1054,Z1054⟩,⟨Z1914,(R Z7645 u28 28),Z1914,Z1914⟩,(R u57 Z2939 57)⟩,⟨⟨Z293,(R (R Z4836 u12 12) u76 76),Z293,Z293⟩,⟨Z1232,(R Z5761 u112 112),Z1232,Z1232⟩,(R Z2080 u112 112),(R u126 Z3301 126)⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5054,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1564,Z6786,Z1564,Z1564⟩,Z2401,Z3649⟩,⟨⟨(R Z783 u12 12),(R Z5375 u112 112),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1758,Z7244,Z1758,Z1758⟩,(R u116 (R u84 Z2708 84) 116),Z4256⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5630,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1957,Z7727,Z1957,Z1957⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z327 71),(R (R Z4856 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1288,(R Z5790 u107 107),Z1288,Z1288⟩,(R (R (R Z2160 u10 10) u58 58) u170 170),Z3376⟩,⟨⟨Z621,(R Z5249 u107 107),Z621,Z621⟩,⟨Z1606,(R Z6844 u28 28),Z1606,Z1606⟩,(R u57 Z2509 57),Z3754⟩,⟨⟨(R u65 Z853 65),Z5415,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R Z7358 u28 28),Z1814,Z1814⟩,Z2758,Z4408⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4781 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),Z5670,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),(R Z7756 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,Z5832,Z1389,Z1389⟩,Z2244,Z3446⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z5290,(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1666 1),Z6918,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z3992 u12 12) u76 76)⟩,⟨⟨Z909,Z5461,Z909,Z909⟩,⟨Z1846,Z7508,Z1846,Z1846⟩,(R u126 Z2818 126),Z4531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4614 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5491 u112 112),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1876,(R Z7591 u28 28),Z1876,Z1876⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z266,(R (R (R Z4817 u12 12) u76 76) u107 107),Z266,Z266⟩,⟨(R Z1205 u20 20),(R Z5732 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2052,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z427 65),Z4935,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6410 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3547⟩,⟨⟨(R u71 Z746 71),Z5348,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,(R Z6995 u28 28),Z1739,Z1739⟩,(R u116 Z2693 116),Z4211⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4695,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1062,(R Z5608 u107 107),Z1062,Z1062⟩,⟨Z1923,Z7660,Z1923,Z1923⟩,(R u57 Z2946 57)⟩,⟨⟨Z297,(R (R Z4841 u12 12) u76 76),Z297,Z297⟩,⟨(R u57 Z1245 57),(R Z5768 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2086 57),Z3319⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z5204,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨Z1582,(R Z6796 u28 28),Z1582,Z1582⟩,(R u127 Z2441 127),Z3665⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z5387 u107 107),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1762,Z7273,Z1762,Z1762⟩,(R u116 (R u84 Z2712 84) 116),Z4291⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4748 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,Z5638,Z1112,Z1112⟩,⟨(R Z1971 u110 110),(R Z7742 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4861 u12 12) u76 76) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R Z5799 u107 107) u112 112),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,(R u74 Z2166 74),Z3384⟩,⟨⟨Z629,Z5265,Z629,Z629⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6856,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2535 121),Z3823⟩,⟨⟨Z864,(R Z5434 u107 107),Z864,Z864⟩,⟨Z1818,(R Z7445 u28 28),Z1818,Z1818⟩,(R Z2769 u125 125),Z4440⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4789 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1146 7),(R Z5678 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z7765 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z363 71),(R (R Z4880 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R Z5840 u112 112),Z1393,Z1393⟩,Z2250,Z3471⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5296 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1694 65),(R Z6922 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2589 116),(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R Z938 u20 20),(R Z5466 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u116 Z1850 116),(R Z7524 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2832,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1017 84),Z5503,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1898,(R Z7596 u28 28),Z1898,Z1898⟩,(R u116 Z2910 116)⟩,⟨⟨Z270,(R (R Z4826 u12 12) u76 76),Z270,Z270⟩,⟨Z1210,Z5748,Z1210,Z1210⟩,Z2057,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u74 Z472 74),(R Z4993 u107 107),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1490,Z6614,Z1490,Z1490⟩,Z2332,Z3632⟩,⟨⟨Z754,(R Z5356 u112 112),Z754,Z754⟩,⟨Z1746,Z7011,Z1746,Z1746⟩,(R u116 (R u84 Z2699 84) 116),(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4711,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1073,Z5612,Z1073,Z1073⟩,⟨Z1931,(R Z7691 u28 28),Z1931,Z1931⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z318 71),(R (R Z4845 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),(R Z5772 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2117 121),Z3352⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5213 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u127 Z1588 127),Z6814,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2461,Z3692⟩,⟨⟨(R u1 Z814 1),Z5395,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,Z7308,Z1771,Z1771⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4308⟩⟩,⟨⟨⟨Z88,(R (R Z4772 u12 12) u76 76),Z88,Z88⟩,⟨(R Z1123 u94 94),Z5645,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1975 u110 110),(R Z7747 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z4865 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1336 u94 94),(R Z5805 u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2194,Z3390⟩,⟨⟨Z644,Z5272,Z644,Z644⟩,⟨Z1652,Z6865,Z1652,Z1652⟩,(R u121 Z2544 121),Z3868⟩,⟨⟨(R u84 Z892 84),Z5443,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1823,Z7463,Z1823,Z1823⟩,(R u126 Z2803 126),Z4476⟩⟩,⟨⟨⟨Z194,(R (R Z4797 u12 12) u76 76),Z194,Z194⟩,⟨(R u71 Z1165 71),(R Z5691 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z7823,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u116 Z3115 116)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4885 u12 12) u76 76) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1425 84),(R Z5847 u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2259,Z3491⟩,⟨⟨(R u7 Z713 7),Z5315,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z6955,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2611,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R u84 Z948 84),Z5471,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1856 116),Z7542,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2854,(R Z4562 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4659 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R Z5523 u107 107),Z1032,Z1032⟩,⟨Z1905,Z7623,Z1905,Z1905⟩,(R u116 Z2917 116)⟩,⟨⟨Z289,(R (R Z4832 u12 12) u76 76),Z289,Z289⟩,⟨(R u84 Z1221 84),(R Z5755 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2072,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u74 Z484 74),(R Z5040 u112 112),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6760,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2344 u110 110) u125 125),Z3642⟩,⟨⟨Z774,(R Z5366 u112 112),Z774,Z774⟩,⟨Z1753,(R Z7205 u28 28),Z1753,Z1753⟩,(R u116 Z2704 116),Z4243⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4734 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z5617 u107 107),Z1077,Z1077⟩,⟨Z1951,Z7708,Z1951,Z1951⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),Z5783,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2131 u107 107),Z3359⟩,⟨⟨Z599,Z5237,Z599,Z599⟩,⟨(R u127 Z1595 127),(R Z6840 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z3729⟩,⟨⟨(R u65 Z845 65),(R Z5401 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R Z7333 u28 28),Z1790,Z1790⟩,Z2746,Z4340⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4776 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5656 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1986 7),(R Z7751 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,(R Z5819 u112 112),Z1378,Z1378⟩,Z2207,Z3430⟩,⟨⟨Z651,(R (R Z5278 u107 107) u112 112),Z651,Z651⟩,⟨(R Z1656 u94 94),(R Z6907 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u121 Z2551 121),Z3966⟩,⟨⟨(R u84 Z903 84),(R Z5447 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1831,Z7473,Z1831,Z1831⟩,(R u126 Z2812 126),Z4506⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5709,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u71 Z2022 71),(R u126 Z3201 126)⟩,⟨⟨Z386,(R (R Z4891 u12 12) u76 76),Z386,Z386⟩,⟨Z1433,Z5855,Z1433,Z1433⟩,(R (R Z2289 u107 107) u112 112),Z3501⟩,⟨⟨(R u7 Z723 7),Z5319,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z6973,Z1712,Z1712⟩,(R u116 Z2640 116),(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5477 u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1860 116),Z7567,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u127 Z2862 127),Z4576⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4600 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5486,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1866,(R Z7588 u28 28),Z1866,Z1866⟩,Z2888⟩,⟨⟨Z247,(R (R Z4810 u12 12) u76 76),Z247,Z247⟩,⟨Z1191,(R (R Z5718 u107 107) u112 112),Z1191,Z1191⟩,Z2042,(R u127 Z3245 127)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4899 u12 12) u76 76),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1461,(R Z5990 u28 28),Z1461,Z1461⟩,(R (R Z2294 u76 76) u112 112),Z3524⟩,⟨⟨(R u71 Z740 71),Z5342,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,Z6983,Z1729,Z1729⟩,(R u116 Z2647 116),Z4108⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4679,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1056,Z5588,Z1056,Z1056⟩,⟨Z1919,(R Z7646 u28 28),Z1919,Z1919⟩,(R u57 Z2940 57)⟩,⟨⟨Z294,(R (R Z4838 u12 12) u76 76),Z294,Z294⟩,⟨Z1235,Z5762,Z1235,Z1235⟩,(R Z2081 u112 112),(R u126 Z3303 126)⟩,⟨⟨(R (R u74 Z489 74) u76 76),Z5196,(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨Z1565,Z6788,Z1565,Z1565⟩,Z2402,Z3651⟩,⟨⟨Z787,Z5379,Z787,Z787⟩,⟨Z1759,(R Z7253 u28 28),Z1759,Z1759⟩,(R u116 Z2709 116),Z4268⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4745 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5632 u112 112),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1962,Z7729,Z1962,Z1962⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z328 71),(R (R Z4857 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5794 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z3378⟩,⟨⟨Z623,Z5250,Z623,Z623⟩,⟨Z1614,(R Z6845 u28 28),Z1614,Z1614⟩,(R u57 Z2512 57),Z3756⟩,⟨⟨(R u65 Z854 65),Z5425,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u107 107),(R Z7359 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2761,Z4416⟩⟩,⟨⟨⟨Z141,(R (R Z4782 u12 12) u76 76),Z141,Z141⟩,⟨(R u7 Z1139 7),(R Z5674 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),(R Z7759 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3071⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4876 u12 12) u76 76) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,Z5833,Z1390,Z1390⟩,Z2245,Z3449⟩,⟨⟨(R u74 Z679 74),(R Z5292 u112 112),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u1 Z1672 1),Z6919,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z910,Z5462,Z910,Z910⟩,⟨(R u116 Z1847 116),Z7513,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2821,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4622 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5492 u112 112),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1879,(R Z7592 u28 28),Z1879,Z1879⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z267,(R (R (R Z4819 u12 12) u76 76) u112 112),Z267,Z267⟩,⟨Z1206,(R Z5734 u112 112),Z1206,Z1206⟩,Z2053,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z428 65),Z4964,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1484,(R Z6538 u28 28),Z1484,Z1484⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3548⟩,⟨⟨(R u71 Z748 71),Z5352,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1740,(R Z6996 u28 28),Z1740,Z1740⟩,(R u116 Z2695 116),Z4212⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4699,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1067,Z5609,Z1067,Z1067⟩,⟨Z1924,Z7666,Z1924,Z1924⟩,(R u57 Z2947 57)⟩,⟨⟨Z298,(R (R (R Z4842 u12 12) u76 76) u112 112),Z298,Z298⟩,⟨(R u57 Z1248 57),(R Z5769 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2089 57),Z3326⟩,⟨⟨Z512,Z5208,Z512,Z512⟩,⟨(R u127 Z1583 127),Z6802,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u127 Z2443 127),Z3689⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5388 u107 107),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1763,Z7274,Z1763,Z1763⟩,(R u116 Z2713 116),Z4299⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4749 u12 12) u76 76),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1114,Z5639,Z1114,Z1114⟩,⟨(R Z1972 u110 110),(R Z7743 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3018⟩,⟨⟨(R u71 Z332 71),(R (R Z4862 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u74 Z1317 74),(R (R Z5800 u107 107) u112 112),(R u74 Z1317 74),(R u74 Z1317 74)⟩,(R u74 Z2171 74),Z3385⟩,⟨⟨Z631,(R Z5268 u107 107),Z631,Z631⟩,⟨Z1638,Z6858,Z1638,Z1638⟩,(R u121 Z2538 121),Z3824⟩,⟨⟨Z882,Z5435,Z882,Z882⟩,⟨Z1819,(R Z7446 u28 28),Z1819,Z1819⟩,(R Z2770 u125 125),(R Z4442 u112 112)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z4790 u12 12) u76 76) u107 107),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1148 7),Z5685,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z7798,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z364 71),(R (R Z4881 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1421,(R Z5841 u112 112),Z1421,Z1421⟩,Z2253,Z3472⟩,⟨⟨Z705,Z5298,Z705,Z705⟩,⟨(R u65 Z1695 65),Z6923,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2598 116),(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R Z940 u20 20),Z5467,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u116 Z1852 116),(R Z7525 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R Z2849 u63 63),(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4651 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z5504,Z1023,Z1023⟩,⟨Z1899,Z7608,Z1899,Z1899⟩,Z2913⟩,⟨⟨Z271,(R (R Z4828 u12 12) u76 76),Z271,Z271⟩,⟨(R u84 Z1213 84),Z5750,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2059,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u74 Z473 74),Z5000,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6638,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2334,Z3633⟩,⟨⟨Z758,Z5360,Z758,Z758⟩,⟨Z1749,Z7012,Z1749,Z1749⟩,(R u116 (R u84 Z2701 84) 116),(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1074,Z5613,Z1074,Z1074⟩,⟨Z1937,(R Z7692 u28 28),Z1937,Z1937⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z4846 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1271 121),Z5777,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2119 121),Z3353⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5215 u112 112),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u127 Z1589 127),(R Z6819 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2463,Z3694⟩,⟨⟨(R u1 Z817 1),(R Z5397 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,Z7309,Z1773,Z1773⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4332⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4773 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u94 94),Z5648,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1976 u110 110),(R Z7748 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z4866 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R Z5809 u107 107),Z1341,Z1341⟩,Z2196,Z3422⟩,⟨⟨Z646,Z5273,Z646,Z646⟩,⟨(R Z1653 u94 94),Z6874,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u121 Z2547 121),(R (R Z3895 u12 12) u76 76)⟩,⟨⟨Z897,Z5444,Z897,Z897⟩,⟨Z1825,Z7467,Z1825,Z1825⟩,(R u126 Z2806 126),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4800 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z5696,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),Z7829,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4886 u12 12) u76 76) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1427,(R Z5848 u112 112),Z1427,Z1427⟩,(R Z2264 u12 12),Z3495⟩,⟨⟨(R u7 Z714 7),Z5316,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z6959,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2613,(R (R (R Z4022 u12 12) u76 76) u112 112)⟩,⟨⟨(R u84 Z952 84),(R (R Z5474 u107 107) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1857,Z7547,Z1857,Z1857⟩,(R u127 Z2856 127),(R Z4564 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4662 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,Z5549,Z1044,Z1044⟩,⟨Z1908,(R Z7633 u28 28),Z1908,Z1908⟩,(R u116 Z2921 116)⟩,⟨⟨Z290,(R (R Z4833 u12 12) u76 76),Z290,Z290⟩,⟨Z1222,(R Z5757 u107 107),Z1222,Z1222⟩,(R Z2077 u112 112),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u74 Z485 74),Z5045,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1553,(R Z6769 u28 28),Z1553,Z1553⟩,(R (R Z2345 u110 110) u125 125),Z3644⟩,⟨⟨(R Z779 u12 12),Z5371,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1755,(R Z7217 u28 28),Z1755,Z1755⟩,(R u116 (R u84 Z2705 84) 116),Z4244⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4735 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R (R Z5618 u107 107) u112 112),Z1079,Z1079⟩,⟨Z1953,Z7714,Z1953,Z1953⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z324 71),(R (R Z4851 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),Z5784,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2136,Z3372⟩,⟨⟨Z609,Z5245,Z609,Z609⟩,⟨(R u127 Z1597 127),(R Z6841 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3732⟩,⟨⟨(R u65 Z847 65),Z5405,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1792,(R Z7354 u28 28),Z1792,Z1792⟩,Z2748,(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4777 u12 12) u76 76) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,Z5657,Z1129,Z1129⟩,⟨(R u7 Z1987 7),(R Z7753 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,(R Z5821 u112 112),Z1379,Z1379⟩,(R Z2210 u171 171),Z3441⟩,⟨⟨Z652,(R Z5282 u107 107),Z652,Z652⟩,⟨(R Z1658 u94 94),Z6909,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2556,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u84 Z904 84),Z5454,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1833,Z7479,Z1833,Z1833⟩,(R u126 Z2813 126),Z4508⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4805 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5710 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u71 Z2023 71),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z387,(R (R Z4892 u12 12) u76 76),Z387,Z387⟩,⟨(R u84 Z1435 84),Z5858,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2290 u76 76) u107 107) u112 112),Z3505⟩,⟨⟨(R u7 Z725 7),(R Z5320 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1718,Z6976,Z1718,Z1718⟩,(R u116 Z2642 116),(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5478 u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1861 116),(R Z7568 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u127 Z2865 127),Z4582⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24031 ok24031)
