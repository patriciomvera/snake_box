import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s41515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 57349) (lf 57349)) (node (lf 720662262378037388) (lf 8486403077401597247512) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115288703129) (lf 8486529196882861523002) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967005335) (lf 134706147213400) (lf 14967005335) (lf 14967005335))) (node (node (lf 13490135177) (lf 3342697) (lf 13490135177) (lf 13490135177)) (node (lf 11476967587) (lf 7527172387765978988572) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 8486484168583169130568) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 720652911562194956) (lf 1827023) (lf 1827023))) (node (node (lf 792721505079361672) (lf 1116994970222805003) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 58827831861283) (lf 8412616112101741101100) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535120453701) (lf 1008926170412744794) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498697) (lf 882786897804951572) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 18143619768329) (lf 1080989262411497483) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174686383) (lf 918833287144243252) (lf 16174686383) (lf 16174686383)) (node (lf 5436465227) (lf 134700107169812) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 909815092638990368) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1204359) (lf 3244321) (lf 1204359) (lf 1204359)) (node (lf 10805829787) (lf 8412697165899917639704) (lf 10805829787) (lf 10805829787)) (node (lf 105015911211163) (lf 9150485886046581620800) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769369) (lf 6272586614173472079880) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 95118293049477) (lf 1008889888475185176) (lf 95118293049477) (lf 95118293049477)) (node (lf 55528894275589) (lf 8265096193911231774748) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505150531) (lf 1080973869248757832) (lf 55530505150531) (lf 55530505150531)) (node (lf 1153045214564941984) (lf 8781415867995595816972) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 29139004465171) (lf 1008916276754251848) (lf 29139004465171) (lf 29139004465171)) (node (lf 26941055082509) (lf 8265123224305089069100) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333810761) (lf 9150612004428334268512) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177933) (lf 7453250300183650320406) (lf 16175177933) (lf 16175177933))) (node (node (lf 101715631349909) (lf 7822122132363240767512) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187603) (lf 8412724202890844700724) (lf 3557187603) (lf 3557187603)) (node (lf 53331750412365) (lf 134700912541728) (lf 53331750412365) (lf 53331750412365)) (node (lf 17181909236) (lf 7453250308979743342630) (lf 17181909236) (lf 17181909236)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 4630683653) (lf 4630683653)) (node (lf 35736342700049) (lf 9150620972045170425880) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953575583) (lf 9150566950839874437184) (lf 12953575583) (lf 12953575583)) (node (lf 999920078253867162) (lf 891787499989942280) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 385055) (lf 1116978477548142603) (lf 385055) (lf 385055)) (node (lf 8412526040113556504708) (lf 8855464061865049227292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182403) (lf 8855446073854818779212) (lf 125908377182403) (lf 125908377182403)) (node (lf 57181383442500) (lf 76972793921548) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 99516339658901) (lf 1008922873824018516) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 7379535397975390371892) (lf 3288719399) (lf 3288719399)) (node (lf 58829979639883) (lf 1117024657037197418) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192058063) (lf 7305676349792728727578) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 85231410240267290920763402) (lf 9150359763266782461976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557179412) (lf 8043645209526441345082) (lf 3557179412) (lf 3557179412)) (node (lf 1728595) (lf 134701315194918) (lf 1728595) (lf 1728595)) (node (lf 17181687998) (lf 1071953475720118320) (lf 17181687998) (lf 17181687998)))) (node (node (node (lf 581639) (lf 3260743) (lf 581639) (lf 581639)) (node (lf 123708011454621) (lf 8264952078723155656732) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738289045536) (lf 8043699260418551283784) (lf 35738289045536) (lf 35738289045536)) (node (lf 53332690034767) (lf 666609716033650700) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1140957193) (lf 981883680853491723) (lf 1140957193) (lf 1140957193)) (node (lf 11879637129) (lf 9150395803058917769260) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172896167501956) (lf 8486511196778003169364) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029942616103) (lf 738671708118220820) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10256524826167014998022) (lf 1080983764853276679) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819226791) (lf 8855301945472603127860) (lf 12819226791) (lf 12819226791)) (node (lf 42336231399437) (lf 1103463281961631756) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419363505) (lf 792721501253402656) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1286173) (lf 8412553050711841521688) (lf 1286173) (lf 1286173)) (node (lf 12013854871) (lf 8855355991966666555450) (lf 12013854871) (lf 12013854871)) (node (lf 48933972369477) (lf 134706147819630) (lf 48933972369477) (lf 48933972369477)) (node (lf 3227907) (lf 107759119499332) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548869) (lf 3293455) (lf 548869) (lf 548869)) (node (lf 990879889489035404) (lf 8265060162915189489688) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16711688377) (lf 9150620990736868098106) (lf 16711688377) (lf 16711688377)) (node (lf 14899888278) (lf 5903588682303826657288) (lf 14899888278) (lf 14899888278))) (node (node (lf 352267) (lf 3309935) (lf 352267) (lf 352267)) (node (lf 12013854883) (lf 8412616103305648078876) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 8412724213885960978504) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 7231862344203410636812) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1812127763) (lf 1008911876090232843) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 9150485875051465343020) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933703852103) (lf 1026940568922259546) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642341) (lf 909808494495481876) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 48930482233365) (lf 1080990361923141643) (lf 48930482233365) (lf 48930482233365)) (node (lf 16174686381) (lf 8265096207105371308084) (lf 16174686381) (lf 16174686381)) (node (lf 5302214727) (lf 1103472078725873686) (lf 5302214727) (lf 5302214727)) (node (lf 134155586912434) (lf 87967910264864) (lf 134155586912434) (lf 134155586912434)))) (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 10671579287) (lf 9150566928849641881624) (lf 10671579287) (lf 10671579287)) (node (lf 104466155389082) (lf 8486421113790339317824) (lf 104466155389082) (lf 104466155389082)) (node (lf 50033349713947) (lf 720650714149552136) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 774704907479523460) (lf 1035911486239457304) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15369281699) (lf 8855392004271011168284) (lf 15369281699) (lf 15369281699)) (node (lf 55531042054213) (lf 8265096220299510841420) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 792710507210866700) (lf 6913040483) (lf 6913040483))) (node (node (lf 46732801155093) (lf 1035937872303685643) (lf 46732801155093) (lf 46732801155093)) (node (lf 26391299260428) (lf 9150566939844758159404) (lf 26391299260428) (lf 26391299260428)) (node (lf 110514274869385) (lf 1080987063388291168) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906480301) (lf 6051252716781923729434) (lf 15906480301) (lf 15906480301))) (node (node (lf 720660063086346376) (lf 702645111867277336) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550840499) (lf 9150593965840568942644) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192783) (lf 1103478676735262756) (lf 62128917192783) (lf 62128917192783)) (node (lf 2105589) (lf 1071957877524906022) (lf 2105589) (lf 2105589)))) (node (node (node (lf 11074084997) (lf 3326257) (lf 11074084997) (lf 11074084997)) (node (lf 87046200935750735069642768) (lf 7084324429206577840156) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819325103) (lf 8855446067257749012544) (lf 12819325103) (lf 12819325103)) (node (lf 15101305051) (lf 5534689831825006821388) (lf 15101305051) (lf 15101305051))) (node (node (lf 1187975) (lf 900814488306286603) (lf 1187975) (lf 1187975)) (node (lf 1324114368627269638) (lf 9150620974244193681436) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 125908377215173) (lf 9150611993433217990732) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497681093) (lf 675621314945531924) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 117110136316053) (lf 1035944469373550603) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 8412553066105004310580) (lf 4228243499) (lf 4228243499)) (node (lf 113813212455107) (lf 1103472077786349576) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040911023) (lf 765696606027989018) (lf 16040911023) (lf 16040911023))) (node (node (lf 120407194837147) (lf 7527082313574408159256) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973625493) (lf 8855301948771138011194) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586627) (lf 134702523875376) (lf 6107586627) (lf 6107586627)) (node (lf 2105585) (lf 108863999836230) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1630343) (lf 3342667) (lf 1630343) (lf 1630343)) (node (lf 123708011454609) (lf 8855247889082935050268) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 918844282260521032) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321435) (lf 8781316788803793485836) (lf 15101321435) (lf 15101321435))) (node (node (lf 2214731785) (lf 98965107064884) (lf 2214731785) (lf 2214731785)) (node (lf 12416491657) (lf 8486340038001930223660) (lf 12416491657) (lf 12416491657)) (node (lf 12027736542807803314182) (lf 8486529211176512684116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 4353927054535982596134) (lf 765693305882492948) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 1252017190627065862) (lf 1117012563415990362) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 35737416622125) (lf 8043681235024925491252) (lf 35737416622125) (lf 35737416622125)) (node (lf 42336164282380) (lf 1103478675124649996) (lf 42336164282380) (lf 42336164282380)) (node (lf 1153054011731837104) (lf 909828290536620064) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 18143888187405) (lf 7822284261949826400280) (lf 18143888187405) (lf 18143888187405)) (node (lf 101167016493206) (lf 8412670162993851039802) (lf 101167016493206) (lf 101167016493206)) (node (lf 48384216547396) (lf 134703328460868) (lf 48384216547396) (lf 48384216547396)) (node (lf 3318163) (lf 108857557385286) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3277079) (lf 286739) (lf 286739)) (node (lf 4228128799) (lf 8043735262827291246616) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 7527172407557188288576) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 5903624711100845686792) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8338730055520019054755) (lf 9150485866255372320796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 9150593976835685220424) (lf 13624729795) (lf 13624729795)) (node (lf 53332622901280) (lf 7453232280287582666764) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 14161191059) (lf 1116998268757737483) (lf 14161191059) (lf 14161191059)) (node (lf 95669055742114) (lf 9150503889449974857772) (lf 95669055742114) (lf 95669055742114)) (node (lf 48933166964745) (lf 8855473103149164445786) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960349040712) (lf 999880487445659668) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 396334361072549896) (lf 131948912394251) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 12953460881) (lf 8855392017465150701620) (lf 12953460881) (lf 12953460881)) (node (lf 7449731143) (lf 134700241387542) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 765702101975515172) (lf 2007221) (lf 2007221)))) (node (node (node (lf 872488965) (lf 3260711) (lf 872488965) (lf 872488965)) (node (lf 14966579351) (lf 8855446045267516456984) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244511) (lf 8412670166292385923136) (lf 35738356244511) (lf 35738356244511)) (node (lf 50033282596890) (lf 101164197281800) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 918828892453707908) (lf 1116976279532273688) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11611185285) (lf 8486484144393913319452) (lf 11611185285) (lf 11611185285)) (node (lf 55531042021381) (lf 8855392030659290234956) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789635) (lf 101164465848332) (lf 15369789635) (lf 15369789635))) (node (node (lf 46732801122309) (lf 1117002666804314123) (lf 46732801122309) (lf 46732801122309)) (node (lf 130304007577741) (lf 8855446056262632734764) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514207752328) (lf 8855473108646722584676) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856929871) (lf 720660608680460314) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 828750302635262088) (lf 7084324427007554584600) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1466531) (lf 9150611980239078457396) (lf 1466531) (lf 1466531)) (node (lf 53331750395921) (lf 134701180977188) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007261) (lf 101166479114282) (lf 2007261) (lf 2007261)))) (node (node (node (lf 13221601413) (lf 3309887) (lf 13221601413) (lf 13221601413)) (node (lf 123705863954589) (lf 8264916049926136627228) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325087) (lf 8855464081656258527296) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 6124985642184786214924) (lf 15101305045) (lf 15101305045))) (node (node (lf 1302663) (lf 1008900880973791243) (lf 1302663) (lf 1302663)) (node (lf 15503581351) (lf 7084360466799689891884) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289221) (lf 1117004865827848268) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820260036) (lf 6051252713483388846100) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 117110136283269) (lf 1117009263874179083) (lf 117110136283269) (lf 117110136283269)) (node (lf 7449600047) (lf 9150422829054728552500) (lf 7449600047) (lf 7449600047)) (node (lf 981897982156300482) (lf 134702523547656) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856913457) (lf 6272631663363885400096) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 102815008776339) (lf 8412526029114077249560) (lf 102815008776339) (lf 102815008776339)) (node (lf 1098977826827436180) (lf 8043681238323460374586) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14295916739) (lf 134701986414640) (lf 14295916739) (lf 14295916739)) (node (lf 17249018081) (lf 111063023288394) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9740205138888510980100) (lf 3342673) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8265006124671624773776) (lf 8264979100320919928860) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197695665) (lf 8265096218100487585864) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321375) (lf 828747003226963980) (lf 15101321375) (lf 15101321375))) (node (node (lf 5436088337) (lf 1116991672695062580) (lf 5436088337) (lf 5436088337)) (node (lf 96768164659336) (lf 7822284272944942678060) (lf 96768164659336) (lf 96768164659336)) (node (lf 127007083520195) (lf 1035944469642133588) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143297191) (lf 792714903646765076) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10671562903) (lf 123152416636939) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446929) (lf 900818888634728500) (lf 62126769446929) (lf 62126769446929)) (node (lf 130305886822541) (lf 134699570495500) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 7453367399271520305184) (lf 974931) (lf 974931))) (node (node (lf 17594132365324) (lf 8486367048604578218008) (lf 17594132365324) (lf 17594132365324)) (node (lf 1515701) (lf 8486484160886587736122) (lf 1515701) (lf 1515701)) (node (lf 117112149942421) (lf 134703462613062) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 111057654382666) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 1106053) (lf 1106053)) (node (lf 6375596059) (lf 954846691000483864) (lf 6375596059) (lf 6375596059)) (node (lf 34088820228122) (lf 8412616123096857378880) (lf 34088820228122) (lf 34088820228122)) (node (lf 48933972287513) (lf 5903633718300100444168) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 86321394720901) (lf 810731499300257799) (lf 86321394720901) (lf 86321394720901)) (node (lf 55528894275619) (lf 918820093004709916) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235375299) (lf 9150611991234194735176) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490593) (lf 7453250294686092181516) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 12013756563) (lf 954873077803057159) (lf 12013756563) (lf 12013756563)) (node (lf 1417261) (lf 8486457131592242069548) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 9150666044325327929434) (lf 44535120437257) (lf 44535120437257)) (node (lf 60480320978986) (lf 828750302432985110) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 101715094462613) (lf 6346382606463792283672) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855301943827497320592) (lf 8486484157588052852788) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040714443) (lf 1103473178908606496) (lf 16040714443) (lf 16040714443)) (node (lf 66528373178456) (lf 828759099465662500) (lf 66528373178456) (lf 66528373178456)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 1409392645) (lf 1409392645)) (node (lf 53330676293663) (lf 8855464059666025971736) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575611) (lf 9150539929242110165056) (lf 12953575611) (lf 12953575611)) (node (lf 122610245066907) (lf 882780299661443080) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 647185) (lf 954848891969896476) (lf 647185) (lf 647185)) (node (lf 15369281669) (lf 8486511165991677591580) (lf 15369281669) (lf 15369281669)) (node (lf 117111478853827) (lf 9150566957436944203852) (lf 117111478853827) (lf 117111478853827)) (node (lf 1035953273856082082) (lf 7453376395475658784780) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 99516339626131) (lf 1080976069815566412) (lf 99516339626131) (lf 99516339626131)) (node (lf 1062944631225090188) (lf 9150620983040286703660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 58829174317131) (lf 9150666049822886068324) (lf 58829174317131) (lf 58829174317131)) (node (lf 110620845065368920025317422) (lf 7453232287984164061210) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 32437539397651) (lf 8043555118842196099096) (lf 32437539397651) (lf 32437539397651)) (node (lf 1482805) (lf 1080962874132480052) (lf 1482805) (lf 1482805)) (node (lf 101553310987325458780586000) (lf 1103486373450989606) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248805055) (lf 8191264189316566958122) (lf 17248805055) (lf 17248805055)))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106113677893785) (lf 7379508363183486566428) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738356162593) (lf 9150620994035402981440) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832803997) (lf 7010429357724455305228) (lf 14832803997) (lf 14832803997))) (node (node (lf 1695903) (lf 1116987273641295883) (lf 1695903) (lf 1695903)) (node (lf 11879637157) (lf 8264952087519248678956) (lf 11879637157) (lf 11879637157)) (node (lf 7822338331541218279556) (lf 8486484175180238897236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099008066820014244) (lf 720657311219318804) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7822230218758660702340) (lf 1026940568519524363) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040468655) (lf 8265006135112823734324) (lf 16040468655) (lf 16040468655)) (node (lf 119860593516738) (lf 1103492968507588616) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129789796400) (lf 747685504979615776) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 981871590655615122) (lf 9150395792063801491480) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819308711) (lf 900822187169611834) (lf 12819308711) (lf 12819308711)) (node (lf 1728659) (lf 134703463465030) (lf 1728659) (lf 1728659)) (node (lf 17248821441) (lf 891820483728162884) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13490004101) (lf 3318163) (lf 13490004101) (lf 13490004101)) (node (lf 2885984291) (lf 8043645193033766928412) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231119024) (lf 8855392028460266979400) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1827035) (lf 8781343810401557757964) (lf 1827035) (lf 1827035))) (node (node (lf 11879456909) (lf 981886979388424203) (lf 11879456909) (lf 11879456909)) (node (lf 1400875) (lf 7527172396562072010796) (lf 1400875) (lf 1400875)) (node (lf 15503777987) (lf 1117009263874359380) (lf 15503777987) (lf 15503777987)) (node (lf 130857387475110) (lf 101165002719252) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1253401) (lf 1035953265466703879) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 8043699249423435006004) (lf 11879702701) (lf 11879702701)) (node (lf 1062970472097464460) (lf 1103478675661520916) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 679987) (lf 891800693055733792) (lf 679987) (lf 679987))) (node (node (lf 121506572230805) (lf 7822320290746845429784) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515673) (lf 8486511182484352008250) (lf 1515673) (lf 1515673)) (node (lf 1098995421161226388) (lf 16442392656) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178765) (lf 130849266532440) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90117) (lf 3211535) (lf 90117) (lf 90117)) (node (lf 990879889489084564) (lf 8855337958876459368472) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12416622745) (lf 8855464078357723643962) (lf 12416622745) (lf 12416622745)) (node (lf 14161600663) (lf 134705073422430) (lf 14161600663) (lf 14161600663))) (node (node (lf 7379382255801213173892) (lf 3162479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12013838499) (lf 7822320292945868685340) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 981894677043822664) (lf 4765294659) (lf 4765294659)) (node (lf 1826975) (lf 720652912099065868) (lf 1826975) (lf 1826975))) (node (node (lf 1204243) (lf 900825487650652224) (lf 1204243) (lf 1204243)) (node (lf 90067113590792198824411146) (lf 8486403088396713525292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166964805) (lf 8855446081551400173658) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642343) (lf 891794095985967124) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 48930482233367) (lf 1117018059967332359) (lf 48930482233367) (lf 48930482233367)) (node (lf 132504104607919) (lf 8855355988668131672116) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436465223) (lf 134700107235348) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 87966836457504) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335431) (lf 3277089) (lf 1335431) (lf 1335431)) (node (lf 10805829783) (lf 8486484142194890063896) (lf 10805829783) (lf 10805829783)) (node (lf 102816351084699) (lf 7822338327135587500096) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426767385) (lf 828750301493461000) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 112710479093893) (lf 1026904286984699928) (lf 112710479093893) (lf 112710479093893)) (node (lf 10773348923200854310916) (lf 8412670146501176623132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042021443) (lf 1117002666804592712) (lf 55531042021443) (lf 55531042021443)) (node (lf 140752589668512) (lf 828759097855049740) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 46732801122323) (lf 1026930672914726919) (lf 46732801122323) (lf 46732801122323)) (node (lf 26391299309604) (lf 8412697176895033917484) (lf 26391299309604) (lf 26391299309604)) (node (lf 48933703852041) (lf 1035951066711900256) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177901) (lf 101165136740374) (lf 16175177901) (lf 16175177901))) (node (node (lf 101715094446217) (lf 8264843990133075312664) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840803) (lf 8486511179185817124916) (lf 3959840803) (lf 3959840803)) (node (lf 62127843434573) (lf 134700912672800) (lf 62127843434573) (lf 62127843434573)) (node (lf 140754200461496) (lf 891813892429758502) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 4630814725) (lf 4630814725)) (node (lf 53330676293657) (lf 1116976278525526040) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581247) (lf 8412724209487914467392) (lf 1581247) (lf 1581247)) (node (lf 999920078253801626) (lf 74772696924168) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 647199) (lf 810742494416699403) (lf 647199) (lf 647199)) (node (lf 1324083581831888902) (lf 9150611967044938924060) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 117111747322053) (lf 9150593979034708475980) (lf 117111747322053) (lf 117111747322053)) (node (lf 57181383442468) (lf 5903633724897170210836) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 117108525703317) (lf 1008922871206674443) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 7822257255745224917044) (lf 4228259887) (lf 4228259887)) (node (lf 58829979607107) (lf 1103458883646619656) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194319) (lf 7453250302382673575962) (lf 16175194319) (lf 16175194319))) (node (node (lf 85232590831888008332066826) (lf 6862999526919656341528) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 29140413874196) (lf 8265006138411358617658) (lf 29140413874196) (lf 29140413874196)) (node (lf 6107603027) (lf 134701315325990) (lf 6107603027) (lf 6107603027)) (node (lf 140753462083774) (lf 909834889216999492) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1122439) (lf 3293511) (lf 1122439) (lf 1122439)) (node (lf 106113677861009) (lf 8412526031313100505116) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362469408) (lf 8265060189303468556360) (lf 4362469408) (lf 4362469408)) (node (lf 12913153249393756454942) (lf 666609716570521612) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 2214731789) (lf 1008905279020367879) (lf 2214731789) (lf 2214731789)) (node (lf 12416508041) (lf 7379535393577343860780) (lf 12416508041) (lf 12416508041)) (node (lf 1630279) (lf 1008922871877861460) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 828753600833699860) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10256524826167014998022) (lf 1080983766396960858) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040452263) (lf 9150449850652492824628) (lf 16040452263) (lf 16040452263)) (node (lf 44535388872717) (lf 1103472078054785036) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753663541484) (lf 792721502327144480) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 18143888236565) (lf 8486340027006813945880) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819161239) (lf 9150503897146556252218) (lf 12819161239) (lf 12819161239)) (node (lf 48933972369429) (lf 134702925742142) (lf 48933972369429) (lf 48933972369429)) (node (lf 3252619) (lf 107759119564868) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 3326223) (lf 155659) (lf 155659)) (node (lf 1302559) (lf 8412634115505134338072) (lf 1302559) (lf 1302559)) (node (lf 136902151184537) (lf 1080966172667363386) (lf 136902151184537) (lf 136902151184537)) (node (lf 14094483606) (lf 6272523563778688778248) (lf 14094483606) (lf 14094483606))) (node (node (lf 614411) (lf 3342703) (lf 614411) (lf 614411)) (node (lf 15235080355) (lf 8486403079600620503068) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 8486511190180933402696) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 7453223273088327909388) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10134659219) (lf 1026926274868150283) (lf 10134659219) (lf 10134659219)) (node (lf 102815948431523) (lf 7822338316140471222316) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729796874311) (lf 8855464095949909688410) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454227529) (lf 909808495569223700) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 48929945329673) (lf 1117019159478976519) (lf 48929945329673) (lf 48929945329673)) (node (lf 106114751766673) (lf 8412670159695316156468) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989323) (lf 1103473178237517846) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 1071944679627227168) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1597603) (lf 3162407) (lf 1597603) (lf 1597603)) (node (lf 12819095707) (lf 8412724187497681911832) (lf 12819095707) (lf 12819095707)) (node (lf 102816283967642) (lf 9150503900445091135552) (lf 102816283967642) (lf 102816283967642)) (node (lf 51683154083914) (lf 7453250292487068925960) (lf 51683154083914) (lf 51683154083914))) (node (node (lf 918820095555379332) (lf 1035911484024225803) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 125905692565667) (lf 9150539909450900865052) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 8412670172889455689804) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 882806691430170636) (lf 7181475939) (lf 7181475939))) (node (node (lf 29139004465157) (lf 1080973870792310856) (lf 29139004465157) (lf 29139004465157)) (node (lf 97318390292645) (lf 8412724198492798189612) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490503876) (lf 1117015860944126048) (lf 13490503876) (lf 13490503876)) (node (lf 1080994217999302828) (lf 6272613645666841002010) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 828750302635278484) (lf 8855139800492854706200) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12148170915) (lf 8486529193584326639668) (lf 12148170915) (lf 12148170915)) (node (lf 53331750395977) (lf 134702523777060) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105581) (lf 828759099868315690) (lf 2105581) (lf 2105581)))) (node (node (node (lf 13221568645) (lf 3162431) (lf 13221568645) (lf 13221568645)) (node (lf 87046201075363972919787536) (lf 7379472334386467536924) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12819325087) (lf 9150593972437638709312) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 5682263784414951669772) (lf 14832853205) (lf 14832853205))) (node (node (lf 1302673) (lf 918828887084204043) (lf 1302673) (lf 1302673)) (node (lf 1368227) (lf 1080949679992946716) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 1035940071595622476) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307497681061) (lf 6051225691885624573972) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 99516339626117) (lf 116555346771979) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449468971) (lf 8486340042399976734772) (lf 7449468971) (lf 7449468971)) (node (lf 120410416455883) (lf 1103473177297993736) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317645164718) (lf 909828290133966874) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 102814874558611) (lf 7822230218754297856024) (lf 102814874558611) (lf 102814874558611)) (node (lf 1098979476296319140) (lf 9150449853951027707962) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6107586579) (lf 1103489672657010736) (lf 6107586579) (lf 6107586579)) (node (lf 2105569) (lf 108864000032838) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (node (lf 7084274890716363292816) (lf 9150395794262824747036) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197744817) (lf 8855355999663247949896) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321435) (lf 6051225687487578062860) (lf 15101321435) (lf 15101321435))) (node (node (lf 3288473609) (lf 98963160465419) (lf 3288473609) (lf 3288473609)) (node (lf 12416589961) (lf 8855274919476792344620) (lf 12416589961) (lf 12416589961)) (node (lf 12027736546106405347334) (lf 1026937270387376212) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143526599) (lf 828759098391920660) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10268893331) (lf 1117012562409111563) (lf 10268893331) (lf 10268893331)) (node (lf 62126769446959) (lf 8265042163909842763828) (lf 62126769446959) (lf 62126769446959)) (node (lf 43985633050636) (lf 134702523580428) (lf 43985633050636) (lf 43985633050636)) (node (lf 140753663541424) (lf 101165807829024) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 17594132414484) (lf 8043645190834743672856) (lf 17594132414484) (lf 17594132414484)) (node (lf 104465954029718) (lf 9150539925943575281722) (lf 104465954029718) (lf 104465954029718)) (node (lf 48384216547348) (lf 1103503967650562116) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326211) (lf 108858631127110) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548883) (lf 3293463) (lf 548883) (lf 548883)) (node (lf 6375612447) (lf 8265096191712208519192) (lf 6375612447) (lf 6375612447)) (node (lf 32439015923739) (lf 7822320312737077985344) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769429) (lf 828743704423596040) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 81000833945388945089052676) (lf 98965106622475) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351717) (lf 7822338307344378200092) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 8486529204579442917448) (lf 14161600707) (lf 14161600707)) (node (lf 53332622835744) (lf 828755799320117260) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 10403111059) (lf 918844280247222279) (lf 10403111059) (lf 10403111059)) (node (lf 102266259734699) (lf 8043735273822407524396) (lf 102266259734699) (lf 102266259734699)) (node (lf 57729259986953) (lf 9150621008329054142554) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801099) (lf 81370840498196) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 396334361072533512) (lf 136347495776267) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 16174817457) (lf 9150539922645040398388) (lf 16174817457) (lf 16174817457)) (node (lf 7449862223) (lf 134700241453078) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 765702102512386084) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (node (lf 14966841503) (lf 9150593950447406153752) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893935505438) (lf 8486457142587358347328) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 423388398255423514) (lf 101164197412872) (lf 423388398255423514) (lf 423388398255423514))) (node (node (lf 139275) (lf 1116976278524854283) (lf 139275) (lf 139275)) (node (lf 15369347237) (lf 8855419025868775440412) (lf 15369347237) (lf 15369347237)) (node (lf 97926090784102505085681668) (lf 9150539935839179931724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 7453340366678639755276) (lf 15369789603) (lf 15369789603))) (node (node (lf 86321931657363) (lf 1026932871938015243) (lf 86321931657363) (lf 86321931657363)) (node (lf 792728653582860428) (lf 9150593961442522431532) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13490503816) (lf 9150621013826612281444) (lf 13490503816) (lf 13490503816)) (node (lf 62129856929839) (lf 6272631660065350516762) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1269787) (lf 7379472332187444281368) (lf 1269787) (lf 1269787)) (node (lf 1466515) (lf 1035926877456089140) (lf 1466515) (lf 1466515)) (node (lf 62127843418129) (lf 134701181108260) (lf 62127843418129) (lf 62127843418129)) (node (lf 1941725) (lf 7453367404769078444074) (lf 1941725) (lf 1941725)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 106113677910169) (lf 8412490002516081475612) (lf 106113677910169) (lf 106113677910169)) (node (lf 1564847) (lf 9150611986836148224064) (lf 1564847) (lf 1564847)) (node (lf 15101305037) (lf 6272559594774731063308) (lf 15101305037) (lf 15101305037))) (node (node (lf 1433735) (lf 1026915279751708683) (lf 1433735) (lf 1433735)) (node (lf 1892519) (lf 7379508371979579588652) (lf 1892519) (lf 1892519)) (node (lf 125907840311429) (lf 9150666036628746534988) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099008066820260004) (lf 828750302298767380) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 6641530511650192507012) (lf 1008926172358901850) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 7379562419573154644020) (lf 11879702699) (lf 11879702699)) (node (lf 113263389532354) (lf 1103486371437723656) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129856716849) (lf 828752502127362080) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120409073901723) (lf 8486313005409049673752) (lf 120409073901723) (lf 120409073901723)) (node (lf 1098979476296204436) (lf 8265042167208377647162) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14295916691) (lf 1103512762401538096) (lf 14295916691) (lf 14295916691)) (node (lf 17249018049) (lf 12348883024) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9740205143287027277830) (lf 3162463) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8265006124671624741008) (lf 8412553052910864777244) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197695649) (lf 8412670170690432434248) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321423) (lf 7305604284502109274124) (lf 15101321423) (lf 15101321423))) (node (node (lf 5436219409) (lf 1116991671687872523) (lf 5436219409) (lf 5436219409)) (node (lf 101166211170440) (lf 8265006130714777223212) (lf 101166211170440) (lf 101166211170440)) (node (lf 13893181639) (lf 8855473099850629562452) (lf 13893181639) (lf 13893181639)) (node (lf 130857387704518) (lf 891813891221798932) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1253527) (lf 1117015860944044039) (lf 1253527) (lf 1253527)) (node (lf 11215908654132681342992) (lf 8855337974269622157364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1062970472097464516) (lf 1103469879568367636) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974899) (lf 882793493264105504) (lf 974899) (lf 974899))) (node (node (lf 88521223397525) (lf 8855301930079440338968) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416622745) (lf 8855419042361449857082) (lf 12416622745) (lf 12416622745)) (node (lf 121510330671253) (lf 134703462678598) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260681) (lf 999910174259609674) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 4228112407) (lf 8855392002071987912728) (lf 4228112407) (lf 4228112407)) (node (lf 32438948806682) (lf 8486403099391829803072) (lf 32438948806682) (lf 32438948806682)) (node (lf 66526426865689) (lf 828744803935240200) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 95118293082253) (lf 810731504870522904) (lf 95118293082253) (lf 95118293082253)) (node (lf 29140078338053) (lf 8855355975473992138780) (lf 29140078338053) (lf 29140078338053)) (node (lf 8338874188302428700867) (lf 1035937872572366920) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140752589668572) (lf 765688907835981836) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 14161240211) (lf 954873081225707592) (lf 14161240211) (lf 14161240211)) (node (lf 26941055131685) (lf 954857686116761644) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745221) (lf 8486529217773582450784) (lf 57730333745221) (lf 57730333745221)) (node (lf 60480320782378) (lf 720658409657204758) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 88520954929289) (lf 6641530511643681980440) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466419) (lf 981883681927544884) (lf 1466419) (lf 1466419)) (node (lf 14966972615) (lf 1103478676466827296) (lf 14966972615) (lf 14966972615)) (node (lf 8121139304) (lf 792723700276658212) (lf 8121139304) (lf 8121139304)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 2483134469) (lf 2483134469)) (node (lf 35736342732825) (lf 9150611964845915668504) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691405487) (lf 8265123235300205346880) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245001371) (lf 882780300735184904) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 253963) (lf 1035913683047514123) (lf 253963) (lf 253963)) (node (lf 99517413499013) (lf 9150593952646429409308) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571876035) (lf 8412724216084984234060) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 909804095912099852) (lf 1876069) (lf 1876069))) (node (node (lf 117108525670547) (lf 1080976068271767563) (lf 117108525670547) (lf 117108525670547)) (node (lf 1062946280693858444) (lf 1116987273641803820) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 58829040083011) (lf 1080990361923174502) (lf 58829040083011) (lf 58829040083011)) (node (lf 13503521126143666798638) (lf 6494019610548032061466) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 50031738724379) (lf 8264916047727113371672) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 1116991671688314932) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553901283135817486237712) (lf 1103489671985922086) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040845503) (lf 909820590197129258) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 73735) (lf 3162439) (lf 73735) (lf 73735)) (node (lf 123705863938201) (lf 7527082315773431414812) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362584112) (lf 1116998268758081600) (lf 4362584112) (lf 4362584112)) (node (lf 14832738461) (lf 7231790286609372577804) (lf 14832738461) (lf 14832738461))) (node (node (lf 1695919) (lf 864790088797028363) (lf 1695919) (lf 1695919)) (node (lf 12416508069) (lf 8486313016404165951532) (lf 12416508069) (lf 12416508069)) (node (lf 8412634141899923931268) (lf 8855419056655101018196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 828752501322055700) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957683957892) (lf 1035947770123173978) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 8412580087702768582708) (lf 11745452199) (lf 11745452199)) (node (lf 1679437) (lf 134699301863432) (lf 1679437) (lf 1679437)) (node (lf 62129789599792) (lf 828755800662294560) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 981886983952629915) (lf 7379535382582227583000) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819308695) (lf 8855337977568157040698) (lf 12819308695) (lf 12819308695)) (node (lf 14698569923) (lf 16443179088) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 891820484265033796) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10268844169) (lf 3342687) (lf 10268844169) (lf 10268844169)) (node (lf 3422855203) (lf 8412580074508629049372) (lf 3422855203) (lf 3422855203)) (node (lf 1153027620231119008) (lf 9150539933640156676168) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 14967070879) (lf 6051252709085342334988) (lf 14967070879) (lf 14967070879))) (node (node (lf 10805715081) (lf 1026922976333217803) (lf 10805715081) (lf 10805715081)) (node (lf 58826892337187) (lf 7822320301741961707564) (lf 58826892337187) (lf 58826892337187)) (node (lf 15503843527) (lf 9150666041026793046100) (lf 15503843527) (lf 15503843527)) (node (lf 1071983720075411622) (lf 7453367392674450538516) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 18143619768341) (lf 1035953265466703883) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783085) (lf 8265060178308352278580) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854107422429315212) (lf 134702523645972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 64877763379250) (lf 891800694129475616) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 88521223348365) (lf 8043681219631762702360) (lf 88521223348365) (lf 88521223348365)) (node (lf 2039993) (lf 1008908578226700346) (lf 2039993) (lf 2039993)) (node (lf 9003002017000365523092) (lf 16442523728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195149))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 155653) (lf 155653)) (node (lf 990879889489084556) (lf 9150485864056349065240) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16711622837) (lf 9150611983537613340730) (lf 16711622837) (lf 16711622837)) (node (lf 14966907031) (lf 134706147213416) (lf 14966907031) (lf 14966907031))) (node (node (lf 106507) (lf 3260783) (lf 106507) (lf 106507)) (node (lf 15235063971) (lf 8043681221830785957916) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 8855419050058031251528) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 6272631652368769122316) (lf 1843297) (lf 1843297))) (node (node (lf 1543675923) (lf 918839882200645643) (lf 1543675923) (lf 1543675923)) (node (lf 90068884478223274941366282) (lf 900814490588217388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 9150593986731289870426) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 891794097059708948) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 48929945346057) (lf 1117018059967332363) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953460909) (lf 9150503893848021368884) (lf 12953460909) (lf 12953460909)) (node (lf 6376005711) (lf 134700107366420) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 87967910199328) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597575) (lf 3195173) (lf 1597575) (lf 1597575)) (node (lf 12819112095) (lf 981868288764755992) (lf 12819112095) (lf 12819112095)) (node (lf 104466155454634) (lf 8265060184905422045248) (lf 104466155454634) (lf 104466155454634)) (node (lf 1794139) (lf 720650712538939400) (lf 1794139) (lf 1794139))) (node (node (lf 112711552835717) (lf 1026904284635267083) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611185315) (lf 8486457122796149047324) (lf 11611185315) (lf 11611185315)) (node (lf 46734412161093) (lf 9150666034429723279432) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589652128) (lf 7453277316283856453644) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 29139004497941) (lf 1026930672914726923) (lf 29139004497941) (lf 29139004497941)) (node (lf 26391299309580) (lf 8486484153190006341676) (lf 26391299309580) (lf 26391299309580)) (node (lf 57729796874249) (lf 8855473106447699329120) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676941) (lf 101165136805910) (lf 15906676941) (lf 15906676941))) (node (node (lf 101715631349897) (lf 8412417942723020161048) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959840787) (lf 1008905279691817012) (lf 3959840787) (lf 3959840787)) (node (lf 53331750412361) (lf 1103473179177041956) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712106168) (lf 101166210482214) (lf 16712106168) (lf 16712106168)))) (node (node (node (lf 9463472261) (lf 3260721) (lf 9463472261) (lf 9463472261)) (node (lf 53330676293649) (lf 9150666008041444212760) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575599) (lf 8486511185782886891584) (lf 12953575599) (lf 12953575599)) (node (lf 990912328639266970) (lf 74773770665992) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 647215) (lf 864785690750451723) (lf 647215) (lf 647215)) (node (lf 10847144907794593103878) (lf 1035913683316555804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840344261) (lf 8486529206778466173004) (lf 125907840344261) (lf 125907840344261)) (node (lf 55531914428452) (lf 828744804740546580) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 99516071190661) (lf 1026937269984591879) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449485359) (lf 8043618184630142189620) (lf 7449485359) (lf 7449485359)) (node (lf 99739700883462732043010058) (lf 1103463281693196296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 765696604417376282) (lf 16175194287) (lf 16175194287))) (node (node (lf 85232590957989897410068490) (lf 7084360455804573614104) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3557064724) (lf 8412580091001303466042) (lf 3557064724) (lf 3557064724)) (node (lf 5704933443) (lf 1103478677137915946) (lf 5704933443) (lf 5704933443)) (node (lf 15973728446) (lf 107764488208452) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 1237127) (lf 3342663) (lf 1237127) (lf 1237127)) (node (lf 123705863905425) (lf 8486313007608072929308) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691389105) (lf 8412634141893413404744) (lf 106115691389105) (lf 106115691389105)) (node (lf 1576312652513787934) (lf 8191020978444014092300) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 3288473613) (lf 1008905281637974068) (lf 3288473613) (lf 3288473613)) (node (lf 12416589989) (lf 8043618180232095678508) (lf 12416589989) (lf 12416589989)) (node (lf 12027628456416746422278) (lf 8855446078252865290324) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029808136231) (lf 7231889370199221420052) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1252013892092182534) (lf 1080983764853276683) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 16040583343) (lf 7527172400960118521908) (lf 16040583343) (lf 16040583343)) (node (lf 43985633099844) (lf 1103473177566429196) (lf 43985633099844) (lf 43985633099844)) (node (lf 1153054011731837104) (lf 8781442900588476366880) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 18143888236557) (lf 9150422813661565763608) (lf 18143888236557) (lf 18143888236557)) (node (lf 104465954128038) (lf 8043735281518988918842) (lf 104465954128038) (lf 104465954128038)) (node (lf 46734814781461) (lf 134702925938750) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260675) (lf 909835981749305414) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286731) (lf 3162391) (lf 286731) (lf 286731)) (node (lf 2214846491) (lf 8486421091800106762264) (lf 2214846491) (lf 2214846491)) (node (lf 16711622809) (lf 1116994970223198266) (lf 16711622809) (lf 16711622809)) (node (lf 14899789974) (lf 7453115184498247565320) (lf 14899789974) (lf 14899789974))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 12013887651) (lf 900805694495195164) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 1008916274808094792) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 738667310608580620) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10403094675) (lf 1035933474257109003) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 8043699245025388494892) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120453641) (lf 9150612001129799385178) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738633) (lf 81369766690836) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 48930482233353) (lf 1117019159478976523) (lf 48930482233353) (lf 48930482233353)) (node (lf 132504104607917) (lf 8486457135990288580660) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449731147) (lf 1103478675795738646) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 828755800930730020) (lf 2007269) (lf 2007269)))) (node (node (node (lf 873787397950718084) (lf 3211559) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 14966579355) (lf 8486511163792654336024) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 8043735284817523802176) (lf 1564735) (lf 1564735)) (node (lf 51683154083866) (lf 891813890416492552) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 918828891648401540) (lf 1080947482513244184) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125906229436579) (lf 8265123215508996046876) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412128261) (lf 8486457149184428113996) (lf 46734412128261) (lf 46734412128261)) (node (lf 7181492323) (lf 909828289194442764) (lf 7181492323) (lf 7181492323))) (node (node (lf 46731190509573) (lf 1117002666804314119) (lf 46731190509573) (lf 46731190509573)) (node (lf 95119232770189) (lf 8486511174787770613804) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514207752328) (lf 9150666047623862812768) (lf 110514207752328) (lf 110514207752328)) (node (lf 1957999) (lf 828750302701420570) (lf 1957999) (lf 1957999))) (node (node (lf 828746454143238280) (lf 9150287705672744402968) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12148170899) (lf 1026919678201331764) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 1103486373316771876) (lf 62127843418185) (lf 62127843418185)) (node (lf 2105565) (lf 792726998811541546) (lf 2105565) (lf 2105565)))) (node (node (node (lf 10000375941) (lf 3244351) (lf 10000375941) (lf 10000375941)) (node (lf 88521357631641) (lf 7822194192156302082076) (lf 88521357631641) (lf 88521357631641)) (node (lf 1564859) (lf 8486529200181396406336) (lf 1564859) (lf 1564859)) (node (lf 14832853197) (lf 5903624713299868942348) (lf 14832853197) (lf 14832853197))) (node (node (lf 1433745) (lf 954857684640038923) (lf 1433745) (lf 1433745)) (node (lf 15503515811) (lf 1116978477548781596) (lf 15503515811) (lf 15503515811)) (node (lf 125907571875973) (lf 8855473095452583051340) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 828747003763834900) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 117108525670533) (lf 1080980467862077524) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243495) (lf 837768493851426868) (lf 4228243495) (lf 4228243495)) (node (lf 120410282221763) (lf 1103475376321282056) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974385) (lf 101165405175834) (lf 1974385) (lf 1974385))) (node (node (lf 120407060603027) (lf 8043591147639215128600) (lf 120407060603027) (lf 120407060603027)) (node (lf 1098979476296319124) (lf 7527172404258653405242) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1745107) (lf 134701986218032) (lf 1745107) (lf 1745107)) (node (lf 2105537) (lf 1071965575314260038) (lf 2105537) (lf 2105537)))) (node (node (node (lf 9739988966106397196292) (lf 3244369) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8264866511433774596240) (lf 7379535384781250838556) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197744801) (lf 9150503904843137646664) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321423) (lf 6125012663782550487052) (lf 15101321423) (lf 15101321423))) (node (node (lf 5435957257) (lf 1080962874132037643) (lf 5435957257) (lf 5435957257)) (node (lf 828759099600830600) (lf 9150422824656682041388) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12027736546106338197510) (lf 8855464092651374805076) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 7231916391796985692180) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10268893331) (lf 1026943867054456843) (lf 10268893331) (lf 10268893331)) (node (lf 35737416605713) (lf 8412616116499787612212) (lf 35737416605713) (lf 35737416605713)) (node (lf 112713566560397) (lf 134699570298892) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753663525040) (lf 101165807894560) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 17594132414476) (lf 8265006119719660945432) (lf 17594132414476) (lf 17594132414476)) (node (lf 104465551376534) (lf 8265123232001670463546) (lf 104465551376534) (lf 104465551376534)) (node (lf 46734747664404) (lf 134703328591940) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178761) (lf 108858631192646) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548899) (lf 3326231) (lf 548899) (lf 548899)) (node (lf 2080595991) (lf 8412670144302153367576) (lf 2080595991) (lf 2080595991)) (node (lf 34088820293674) (lf 8043681241621995257920) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332287332377) (lf 666607517547266056) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 81000834017446539126980612) (lf 702645113813434392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140078338083) (lf 8412634117704157593628) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235342531) (lf 1026930673317609544) (lf 15235342531) (lf 15235342531)) (node (lf 53332220182560) (lf 7231889365801174908940) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 12013723795) (lf 918844284206678088) (lf 12013723795) (lf 12013723795)) (node (lf 102266125508770) (lf 8265096202707324796972) (lf 102266125508770) (lf 102266125508770)) (node (lf 48933703852101) (lf 1080983764853407834) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 6272586621870053474326) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 88520954929301) (lf 1117024657037197319) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174686353) (lf 8265123228703135580212) (lf 16174686353) (lf 16174686353)) (node (lf 13893198023) (lf 134700241584150) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 8191120070829955956772) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140627843104918) (lf 8486529178191163850776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1432179870104141854) (lf 954868681233039424) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 122610379350171) (lf 7305793433487435923464) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 253969) (lf 810733703893778460) (lf 253969) (lf 253969)) (node (lf 12148056197) (lf 9150566931048665137180) (lf 12148056197) (lf 12148056197)) (node (lf 97926681079912863791333380) (lf 8265123241897275113548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 7453367388276404027404) (lf 15504007363) (lf 15504007363))) (node (node (lf 99516071190675) (lf 1035940071326973963) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062946280693907620) (lf 8486529189186280128556) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13490487432) (lf 1080989262411546724) (lf 13490487432) (lf 13490487432)) (node (lf 62129856897103) (lf 7453223280784909303834) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 32437673631771) (lf 7527046284777389129752) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550824099) (lf 8855473082258443518004) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192777) (lf 1103512761596231716) (lf 62128917192777) (lf 62128917192777)) (node (lf 140753864851676) (lf 882798991359115306) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 123705863954585) (lf 8486276978811053899804) (lf 123705863954585) (lf 123705863954585)) (node (lf 1564831) (lf 1035933474525855808) (lf 1564831) (lf 1564831)) (node (lf 15101304989) (lf 6493920523659648335884) (lf 15101304989) (lf 15101304989))) (node (node (lf 1695879) (lf 94565113888779) (lf 1695879) (lf 1695879)) (node (lf 15503515811) (lf 7822230229749414133804) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182341) (lf 8265123246295321624660) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099004218327990436) (lf 720657309608706068) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7822122132367603810436) (lf 1026940568519524359) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 7822284277342989189172) (lf 11879702695) (lf 11879702695)) (node (lf 119860593524939) (lf 1103489669972656136) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129454063665) (lf 738678305187987488) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120409073868947) (lf 810731502924365848) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416606375) (lf 8412616119798322495546) (lf 12416606375) (lf 12416606375)) (node (lf 1794259) (lf 134702926594110) (lf 1794259) (lf 1794259)) (node (lf 17248952545) (lf 130854232637544) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10268778629) (lf 3211615) (lf 10268778629) (lf 10268778629)) (node (lf 8265006124671490523280) (lf 9150422815860589019164) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197630113) (lf 8486457146985404858440) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321375) (lf 7453178237092054122508) (lf 15101321375) (lf 15101321375))) (node (node (lf 9731940489) (lf 864793387331960843) (lf 9731940489) (lf 9731940489)) (node (lf 101166882275464) (lf 8412580083304722071596) (lf 101166882275464) (lf 101166882275464)) (node (lf 127007486189767) (lf 9150621005030519259220) (lf 127007486189767) (lf 127007486189767)) (node (lf 130857387704486) (lf 101165002588180) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1237139) (lf 1117015861950873696) (lf 1237139) (lf 1237139)) (node (lf 11216124826914795126800) (lf 9150485879449511854132) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 990904631520952460) (lf 1103472078591655956) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811091) (lf 882793493800976416) (lf 811091) (lf 811091))) (node (node (lf 88521223397517) (lf 9150449835259330035736) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581241) (lf 9150566947541339553850) (lf 1581241) (lf 1581241)) (node (lf 1098999269653364932) (lf 134703462809670) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293449) (lf 6980042832) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3293467) (lf 1335429) (lf 1335429)) (node (lf 6375596055) (lf 9150539907251877609496) (lf 6375596055) (lf 6375596055)) (node (lf 105015911276715) (lf 900825485704495168) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769417) (lf 675614716802023432) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 112710479126669) (lf 900803497418096664) (lf 112710479126669) (lf 112710479126669)) (node (lf 55528894341157) (lf 9150503880653881835548) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 8855473093253559795784) (lf 1613893) (lf 1613893)) (node (lf 123709958095008) (lf 765688908372852748) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 7748434236364146507923) (lf 954873077803057163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055131661) (lf 8855392013067104190508) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166948361) (lf 1026943867457142880) (lf 48933166948361) (lf 48933166948361)) (node (lf 58830449360938) (lf 720658410730946582) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 101715631349911) (lf 6862891440528599253016) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959857203) (lf 8855419039062914973748) (lf 3959857203) (lf 3959857203)) (node (lf 16040714439) (lf 1103489671583268896) (lf 16040714439) (lf 16040714439)) (node (lf 8121139288) (lf 792723701350400036) (lf 8121139288) (lf 8121139288)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (node (lf 53328528777241) (lf 1035911484293300248) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575611) (lf 8412697187890150195264) (lf 12953575611) (lf 12953575611)) (node (lf 120410684874907) (lf 891787498379329544) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 385035) (lf 85769020735499) (lf 385035) (lf 385035)) (node (lf 125905692565637) (lf 8486529180390187106332) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289283) (lf 8486511192379956658252) (lf 117111747289283) (lf 117111747289283)) (node (lf 55531981545509) (lf 909804097522712588) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 117110136283283) (lf 1117004865827602439) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 9150666019036560490540) (lf 1433647) (lf 1433647)) (node (lf 58829979623499) (lf 1117019159479009382) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503521126143398363182) (lf 828755800259641370) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 50031738740763) (lf 8412490000317058220056) (lf 50031738740763) (lf 50031738740763)) (node (lf 29140413874196) (lf 9150666023434607001652) (lf 29140413874196) (lf 29140413874196)) (node (lf 101553901350691461298454544) (lf 1103492970520854566) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17181819102) (lf 96762929479728) (lf 17181819102) (lf 17181819102)))) (node (node (node (lf 188423) (lf 3211591) (lf 188423) (lf 188423)) (node (lf 106113677893777) (lf 7822230220953321111580) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362584096) (lf 9150666030031676768320) (lf 4362584096) (lf 4362584096)) (node (lf 8265136760400524181660) (lf 7305577262904345001996) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 927837191354318982) (lf 918833285130780683) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11208532105) (lf 810742498040643628) (lf 11208532105) (lf 11208532105)) (node (lf 8412670170696942895236) (lf 9150566961834990714964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65428391796839) (lf 7231862348601457147924) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 7822230220957885309060) (lf 1035947767908483083) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 8486367063997741006900) (lf 12819226795) (lf 12819226795)) (node (lf 44535388921925) (lf 134699302060040) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129386946608) (lf 7453250305681208459296) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 981886983818403986) (lf 7822257240352062128152) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416508055) (lf 9150485882748046737466) (lf 12416508055) (lf 12416508055)) (node (lf 14698569875) (lf 16443179096) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 891820485338775620) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187435657) (lf 3178857) (lf 110511187435657) (lf 110511187435657)) (node (lf 2886000675) (lf 8486367050803601473564) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620231053472) (lf 8265123239698251857992) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14967070927) (lf 828750301761896460) (lf 14967070927) (lf 14967070927))) (node (node (lf 11879456905) (lf 1035930175722176523) (lf 11879456905) (lf 11879456905)) (node (lf 58827831877675) (lf 8043681230626878980140) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486430125394151096454) (lf 8412724223781565628506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243941) (lf 882786896194338836) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13745439023113) (lf 125351439925259) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849709) (lf 8412634130898297126964) (lf 132503030849709) (lf 132503030849709)) (node (lf 1062970472097415308) (lf 1103489670777962516) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007267) (lf 909815091565248544) (lf 2007267) (lf 2007267))) (node (node (lf 121506840682645) (lf 8265042148516679974936) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622809) (lf 8855446063959214129210) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269653250196) (lf 134706147213392) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3244301))))) (node (node (node (node (node (lf 286725) (lf 3260687) (lf 286725) (lf 286725)) (node (lf 990878240020267148) (lf 7822338305145354944536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526425) (lf 8855473085556978401338) (lf 12953526425) (lf 12953526425)) (node (lf 14899888326) (lf 5460866824533992112136) (lf 14899888326) (lf 14899888326))) (node (node (lf 221195) (lf 3285391) (lf 221195) (lf 221195)) (node (lf 11476983971) (lf 8265042150715703230492) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 9150566955237920948296) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 828752500785184780) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1812111379) (lf 954868679756480523) (lf 1812111379) (lf 1812111379)) (node (lf 90068884532267569981440010) (lf 8855337969871575646252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 40136939708425) (lf 8486529214475047567450) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 909808493958610964) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 18143619751945) (lf 126450951569419) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879686289) (lf 8043735278220454035508) (lf 11879686289) (lf 11879686289)) (node (lf 7449747535) (lf 1103512760522489876) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 1071944679627030560) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 14966595743) (lf 8855419023669752184856) (lf 14966595743) (lf 14966595743)) (node (lf 104466155454618) (lf 8412634137495366893632) (lf 104466155454618) (lf 104466155454618)) (node (lf 52232909840411) (lf 720650713075810312) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 112711552966797) (lf 1035911484024225799) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148056227) (lf 954848890023739420) (lf 12148056227) (lf 12148056227)) (node (lf 55530505183301) (lf 8043735291414593568844) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 792710506137124876) (lf 1859683) (lf 1859683))) (node (node (lf 46731190542357) (lf 1035937874518523976) (lf 46731190542357) (lf 46731190542357)) (node (lf 24741830492172) (lf 8855419034664868462636) (lf 24741830492172) (lf 24741830492172)) (node (lf 57730333745161) (lf 9150621011627589025888) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676909) (lf 82470352125974) (lf 15906676909) (lf 15906676909))) (node (node (lf 6789122479188201341064) (lf 8486204919017992585240) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482931) (lf 8855446060660679245876) (lf 1482931) (lf 1482931)) (node (lf 62127843434569) (lf 1103475378200330276) (lf 62127843434569) (lf 62127843434569)) (node (lf 140754200461496) (lf 101166210678822) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 10000343173) (lf 3309873) (lf 10000343173) (lf 10000343173)) (node (lf 87045020344130017658339344) (lf 6641602571436743295004) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953575583) (lf 1008911876761583680) (lf 12953575583) (lf 12953575583)) (node (lf 999919527894007962) (lf 74773770731528) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 81605370723245044590002182) (lf 900814488306286599) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1324114368157466630) (lf 8855473069064303984668) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 112713432342661) (lf 8855464088253328293964) (lf 112713432342661) (lf 112713432342661)) (node (lf 57181383196708) (lf 675621313871790100) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 117108257235077) (lf 1026937269984591883) (lf 117108257235077) (lf 117108257235077)) (node (lf 3154468903) (lf 8264979113515059462196) (lf 3154468903) (lf 3154468903)) (node (lf 99740291179273090748661770) (lf 1103464381204840456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 765696604954247194) (lf 16040911055) (lf 16040911055))) (node (node (lf 102815008792731) (lf 7379508360984463310872) (lf 102815008792731) (lf 102815008792731)) (node (lf 99517816152213) (lf 8486367067296275890234) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933395) (lf 134701583761450) (lf 5704933395) (lf 5704933395)) (node (lf 2105593) (lf 107764488405060) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1368199) (lf 3244363) (lf 1368199) (lf 1368199)) (node (lf 123708011454617) (lf 810733701947621404) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691389089) (lf 8486421118188385828936) (lf 106115691389089) (lf 106115691389089)) (node (lf 1576312102422429726) (lf 666609717644263436) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 5435957261) (lf 1026919677798285323) (lf 5435957261) (lf 5435957261)) (node (lf 11879620745) (lf 8264979109117012951084) (lf 11879620745) (lf 11879620745)) (node (lf 98531217785703672605851654) (lf 9150593983432754987092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 4353927054535982596166) (lf 7453250299084138692628) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 1252017190694215686) (lf 1117012562409111559) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 1450033) (lf 7822320306140008218676) (lf 1450033) (lf 1450033)) (node (lf 43985633099788) (lf 1103475376589717516) (lf 43985633099788) (lf 43985633099788)) (node (lf 132507124990128) (lf 882806692772347936) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 15944730714125) (lf 7379562404179991855128) (lf 15944730714125) (lf 15944730714125)) (node (lf 104465954128022) (lf 8265096210403906191418) (lf 104465954128022) (lf 104465954128022)) (node (lf 48933972254741) (lf 134703328395332) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 8191264204709729747014) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548875) (lf 3227927) (lf 548875) (lf 548875)) (node (lf 2214846487) (lf 9150503878454858579992) (lf 2214846487) (lf 2214846487)) (node (lf 1531963) (lf 9150666026733141884986) (lf 1531963) (lf 1531963)) (node (lf 122059885166742) (lf 5534689829625983565832) (lf 122059885166742) (lf 122059885166742))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 15235113123) (lf 8855337961075482624028) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 8855446071655795523656) (lf 15235326147) (lf 15235326147)) (node (lf 53332622901328) (lf 738667311682322444) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 12013707411) (lf 105560230330379) (lf 12013707411) (lf 12013707411)) (node (lf 837765199746654370) (lf 8265060173910305767468) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 57730333745223) (lf 1035947768177016922) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642313) (lf 81370840432660) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 396334361072549908) (lf 131950455947370) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 132503030833297) (lf 954862084163272756) (lf 132503030833297) (lf 132503030833297)) (node (lf 6375989319) (lf 1103489670912180246) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 7453250307880231714852) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (node (lf 12819095703) (lf 1008889886529028120) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244527) (lf 8265096213702441074752) (lf 35738356244527) (lf 35738356244527)) (node (lf 51683154018330) (lf 101164197216264) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 918828892453732493) (lf 1116976278524854279) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12148121765) (lf 8412697168098940895260) (lf 12148121765) (lf 12148121765)) (node (lf 55530505150469) (lf 954875278302806092) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504023779) (lf 101164465651724) (lf 15504023779) (lf 15504023779))) (node (node (lf 46732801187861) (lf 1117002667811340360) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390243469) (lf 1008900881645305900) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514207752328) (lf 1035953265735155812) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856929895) (lf 7453205266386399789082) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 828750302635278472) (lf 6641602569237720039448) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1532083) (lf 8855464075059188760628) (lf 1532083) (lf 1532083)) (node (lf 62128917192781) (lf 134701180911652) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007277) (lf 792726999885283370) (lf 2007277) (lf 2007277)))) (node (node (node (lf 11074117765) (lf 3277119) (lf 11074117765) (lf 11074117765)) (node (lf 106113677910173) (lf 8043555121041219354652) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325103) (lf 1026926275271098432) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 6051198665889813790732) (lf 14832853149) (lf 14832853149))) (node (node (lf 1695889) (lf 981879282806915083) (lf 1695889) (lf 1695889)) (node (lf 1433767) (lf 9150666010240467468316) (lf 1433767) (lf 1433767)) (node (lf 125908377247941) (lf 9150621000632472748108) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 693635712381304852) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 117110136348821) (lf 1117009264881107028) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 8855274923874838855732) (lf 7449468967) (lf 7449468967)) (node (lf 120410416439491) (lf 1103478674856214536) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856913489) (lf 7453376403172240179226) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120409073885339) (lf 8264952076524132401176) (lf 120409073885339) (lf 120409073885339)) (node (lf 9002839869819446395028) (lf 7822320309438543102010) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698586323) (lf 134701986283568) (lf 14698586323) (lf 14698586323)) (node (lf 17249018097) (lf 111063023091786) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 79791760533807327459983364) (lf 3293521) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8265006124671624773784) (lf 7822257242551085383708) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115288670369) (lf 8043735289215570313288) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843423) (lf 6272586616372495335436) (lf 1843423) (lf 1843423))) (node (node (lf 3288604689) (lf 1116991671687872519) (lf 3288604689) (lf 3288604689)) (node (lf 101166882275492) (lf 7379562415175108132908) (lf 101166882275492) (lf 101166882275492)) (node (lf 13490512067) (lf 9150611997831264501844) (lf 13490512067) (lf 13490512067)) (node (lf 127008828350631) (lf 7453277320681902964756) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10671562903) (lf 1035951066443415563) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446957) (lf 8486403092794760036404) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886871693) (lf 134699570364428) (lf 130305886871693) (lf 130305886871693)) (node (lf 974947) (lf 101165808025632) (lf 974947) (lf 974947))) (node (node (lf 15944663597068) (lf 8412580072309605793816) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953526453) (lf 8412697184591615311930) (lf 12953526453) (lf 12953526453)) (node (lf 48384216432660) (lf 1103512763743715396) (lf 48384216432660) (lf 48384216432660)) (node (lf 3211529) (lf 999910174259544138) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228112411) (lf 8486457120597125791768) (lf 4228112411) (lf 4228112411)) (node (lf 34088820293658) (lf 8265042170506912530496) (lf 34088820293658) (lf 34088820293658)) (node (lf 66526426865737) (lf 666607518621007880) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 81000834017453136398098442) (lf 774702707851493400) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 55528357404707) (lf 8486421093999130017820) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161633475) (lf 8855464086054305038408) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 7305676342096147333132) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 14161207443) (lf 918844280247222283) (lf 14161207443) (lf 14161207443)) (node (lf 102266259726498) (lf 8412670155297269645356) (lf 102266259726498) (lf 102266259726498)) (node (lf 57729796874309) (lf 1117012562409242714) (lf 57729796874309) (lf 57729796874309)) (node (lf 60480320979018) (lf 7453178242589612261398) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 84122774184073) (lf 1117024657037197323) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607889) (lf 8412697181293080428596) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972619) (lf 1103472079396962336) (lf 14966972619) (lf 14966972619)) (node (lf 66528440295513) (lf 765702103586127908) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 4630585349) (lf 4630585349)) (node (lf 1318945) (lf 1026904285038542872) (lf 1318945) (lf 1318945)) (node (lf 1432179320012783646) (lf 8855392024062220468288) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 122610245066955) (lf 882780299124572168) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 385041) (lf 864776894657298443) (lf 385041) (lf 385041)) (node (lf 15369412773) (lf 8412724189696705167388) (lf 15369412773) (lf 15369412773)) (node (lf 112713432342723) (lf 8855419052257054507084) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007331) (lf 882782498147827724) (lf 15504007331) (lf 15504007331))) (node (node (lf 117108257235091) (lf 112157300195339) (lf 117108257235091) (lf 117108257235091)) (node (lf 1062946280693907596) (lf 9150611975841031946284) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1663051) (lf 1117018059967381604) (lf 1663051) (lf 1663051)) (node (lf 62129856897071) (lf 6272640667264605274138) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 50029859676187) (lf 7822194189957278826520) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550824083) (lf 9150620987438333214772) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192721) (lf 1103478676869480486) (lf 62128917192721) (lf 62128917192721)) (node (lf 17248936159) (lf 909820588586516522) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 13221798021) (lf 13221798021)) (node (lf 88521223381137) (lf 9150359765465805717532) (lf 88521223381137) (lf 88521223381137)) (node (lf 1581121) (lf 8855473088855513284672) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 828743704692031500) (lf 14832804045) (lf 14832804045))) (node (node (lf 1433759) (lf 1080958476085461003) (lf 1433759) (lf 1433759)) (node (lf 15503581351) (lf 8043591158634331406380) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 8412697198885266473044) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074083391570215076) (lf 720657310145576980) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7822230220957885309074) (lf 1026940570868416602) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819243183) (lf 8043645206227906461748) (lf 12819243183) (lf 12819243183)) (node (lf 119860459299010) (lf 1103490769484300296) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129789796432) (lf 747685504442744864) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 837756402579759250) (lf 8855247886883911794712) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416606359) (lf 8486403096093294919738) (lf 12416606359) (lf 12416606359)) (node (lf 1728707) (lf 134703329247300) (lf 1728707) (lf 1728707)) (node (lf 17248952513) (lf 104459510874174) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 110511187370117) (lf 3277151) (lf 110511187370117) (lf 110511187370117)) (node (lf 2617548835) (lf 7379562406379015110684) (lf 2617548835) (lf 2617548835)) (node (lf 869299194036617376) (lf 954873079279550536) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14967070927) (lf 693631314334793740) (lf 14967070927) (lf 14967070927))) (node (node (lf 10805715085) (lf 918836583665713163) (lf 10805715085) (lf 10805715085)) (node (lf 101166882259080) (lf 9150449846254446313516) (lf 101166882259080) (lf 101166882259080)) (node (lf 15503794375) (lf 1080980466318524500) (lf 15503794375) (lf 15503794375)) (node (lf 127008761233574) (lf 999900282278887444) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1302679) (lf 1117015860944044043) (lf 1302679) (lf 1302679)) (node (lf 11216124835161333678096) (lf 7822338320538517733428) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1062962225558880396) (lf 1103473178103300116) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 882793494874718240) (lf 811059) (lf 811059))) (node (node (lf 86322065875085) (lf 7527172385566955733016) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526425) (lf 8412724206189379584058) (lf 12953526425) (lf 12953526425)) (node (lf 1098999269653364884) (lf 134703731245130) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3326217) (lf 130849266401360) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (node (lf 6375858207) (lf 8265123213309972791320) (lf 6375858207) (lf 6375858207)) (node (lf 105015911276699) (lf 8855337980866691924032) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287234073) (lf 675614717875765256) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 112711552868493) (lf 954846692946640920) (lf 112711552868493) (lf 112711552868493)) (node (lf 55528357404677) (lf 8043735265026314502172) (lf 55528357404677) (lf 55528357404677)) (node (lf 46734143692867) (lf 9150620998433449492552) (lf 46734143692867) (lf 46734143692867)) (node (lf 1153045214564941984) (lf 765688909446594572) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1220629) (lf 981894678989979720) (lf 1220629) (lf 1220629)) (node (lf 24741897609229) (lf 9150539918246993887276) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 8855464099248444571744) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177957) (lf 828755799991205910) (lf 16175177957) (lf 16175177957))) (node (node (lf 88520954912905) (lf 7379400274593406222360) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187619) (lf 9150566944242804670516) (lf 3557187619) (lf 3557187619)) (node (lf 16040845519) (lf 134700912476192) (lf 16040845519) (lf 16040845519)) (node (lf 8121024600) (lf 101166076461092) (lf 8121024600) (lf 8121024600)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 2483200005) (lf 2483200005)) (node (lf 53330676293661) (lf 8855473066865280729112) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575599) (lf 8486484164185122619456) (lf 12953575599) (lf 12953575599)) (node (lf 999920078253867210) (lf 891787498916200456) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 647179) (lf 1116978477548142599) (lf 647179) (lf 647179)) (node (lf 125906229436549) (lf 1026906484061798428) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311491) (lf 1008918473831350348) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 8781559983183671934988) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 86321931657349) (lf 1008922871206674439) (lf 86321931657349) (lf 86321931657349)) (node (lf 3288719403) (lf 7084387492795500675124) (lf 3288719403) (lf 3288719403)) (node (lf 58829174300739) (lf 9150666050922397696102) (lf 58829174300739) (lf 58829174300739)) (node (lf 16175194343) (lf 7231889373497756303386) (lf 16175194343) (lf 16175194343))) (node (node (lf 50031738707987) (lf 8855211858086892765208) (lf 50031738707987) (lf 50031738707987)) (node (lf 3557179428) (lf 7379562422871689527354) (lf 3557179428) (lf 3557179428)) (node (lf 101553901350691461164236816) (lf 134701315129382) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17181819070) (lf 96764003287088) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 319495) (lf 3227975) (lf 319495) (lf 319495)) (node (lf 123705863938193) (lf 8043591149838238384156) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738289045536) (lf 7822338331533634011208) (lf 35738289045536) (lf 35738289045536)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911))) (node (node (lf 1187857) (lf 954862086109429812) (lf 1187857) (lf 1187857)) (node (lf 12416589991) (lf 8855247897879028072492) (lf 12416589991) (lf 12416589991)) (node (lf 8412670172895966150788) (lf 8412724220483030745172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616135) (lf 7453223277486374420500) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1237015) (lf 119853881704459) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 864790091615698996) (lf 16040452267) (lf 16040452267)) (node (lf 44535388921869) (lf 1103512759717183496) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192107185) (lf 792721500716531744) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 981886983952621714) (lf 8264979098121896673304) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819259543) (lf 8265060181606887161914) (lf 12819259543) (lf 12819259543)) (node (lf 1744981) (lf 16443179112) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 107758045757508) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13490069641) (lf 3228009) (lf 13490069641) (lf 13490069641)) (node (lf 11208532131) (lf 9150449837458353291292) (lf 11208532131) (lf 11208532131)) (node (lf 1153027619828400288) (lf 8412697192288196706376) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14967070879) (lf 7453205258689818394636) (lf 14967070879) (lf 14967070879))) (node (node (lf 11879587985) (lf 1116994970222804999) (lf 11879587985) (lf 11879587985)) (node (lf 58827831894059) (lf 8265042159511796252716) (lf 58827831894059) (lf 58827831894059)) (node (lf 1646665) (lf 8486511200076538052698) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 882786896731209748) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 48929945346069) (lf 1080989263955099748) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953460911) (lf 8486421107193269551156) (lf 12953460911) (lf 12953460911)) (node (lf 1695823) (lf 1103490770289606676) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 8191264183819008819232) (lf 2007251) (lf 2007251))) (node (node (lf 121506840682637) (lf 8412616101106624823320) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526453) (lf 9150593969139103825978) (lf 12953526453) (lf 12953526453)) (node (lf 14967005383) (lf 16442523736) (lf 14967005383) (lf 14967005383)) (lf 3326221))))))
set_option maxRecDepth 524288 in
private def p41515 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x432e1a180ef08b20dca41cd0cb107143463ec9010a1631ca42b9509ba1a2214643c8850909b1eb423c482f869a085c208909b086e20bc446884c90d3214c434483385c60fb2407c017221220ca400c0ef0116203c34690b1100145ae01484dea2d3088c06e51678056137a8b2c16b0239458e27b860aa2c3166c37d42c580be0b12403c223044e182211ac1770469031e40380c6901f160440750e580be439285ad0b50129457e2ce80dca2bb0dfc06e515b870203728acc59d0c0d455e07e80dca2ab1d4c2dd5153870e03728a8c85b0fd9453e1fc83e490432084125514d868e426a8a5c35301b9452602d80c71002223c3f68071000e427a8a3c38f01b9451607f826ca287019c1aa80dc80e701cc875d0eb049543be10b808721dd450602780b0a27f00c404a513b8b02016c243913aa27b016c89dc50d09cd44e643585baa26f03e43b6513586be0c5a405c80b018d44ce0638801111e1fb4038513180a202a20b1c05b0302058a897c48b0ab144b6345901ea2571fc4436484f818e201c443884f086d44a6209877a848f060412351279002031a892c411086d427e84f82c4a23b016c88e5123869a42aa890c7f11085203602d806f0fda223c4068162a23f016c039511d806a01b288dc18101d20d04855511984660fb288bc45906ed445634585bca157016c868887910660b0c00880072155434602d87f510264342889c05b0302059a859c887109d1f7e00b80c721661f7a41ec879107921664468858a18b0a0419b486590a6219285ad0c5018d200e40180c68383104406390b50381407e06385bd203e2002888c3590ec5443e3f887fca1cf341c29e8cc486070224181424780b603a4107824702c2208686488208fff21c442987fe865f03e419790e6a21b0a1c1ad8316a21726a44ea8b8f024e299a4d4c9a9024a04a455349a9943204bc4d4510990f21f9a883c5c30c3617aa404c809018d44161ce83c0a2070e7420d510187ea11e287fc2d907c943f616f83eca1f7098423e50f985020c5287bc10d03bd43d61fa83e6a1e70b6c1f650f18c42400a84ac0f7212943be08487e2906f223c41b50ed911a20ba875c8210fe322343f847e380ba1f8a407c0f3018d20161ce83be8fc7031c40287e3101e05a2874c83921960dd281cc04720711fee44887fa907f20fc1ba50e7809e02a2872c0c7100a1f8c41782c8a1c7224441c50e184c211fa86cc05f21b1437e10681e5018e024c862c801111e1fe2415c05101591fa6072832106e91f7641588330fba1fa43f688632189437640280c6a18b4314038485f911a217a86dc83310f2218a86cc27d0589435e1fa82eea1ab009c18b50d386ba0c5a868c06d000a0582867c09106e643363fd90cb91222102863d0c7018d4326446880ea18f203c4468804908f1fa442350c58012139a84ac1fb2129430e447880ca15f0174857509780da031c84b87ec9037221c40d50a580be429406350a7a14e20aa860c21502c142fe1b083e8a17b223c41548179122205a85dc35d21730a0418b485b911e216a85bc0c7216b205c859c891100542c63ee881f903e0922852d0a5101142be08490ad818e20143f1880f02c520464088887106142ae0b0806d21532034853c88f0fd9429616190a38fd220ca850c6ab0e2d427e41980c70fd2202284ec35d0625426e13e82c2a133044c0ef483f818e20fc84bc88f1001425602680a8a1270e4c3b650918f921cfc3df508f8f1e130c32b85f48f471e3c3d1428985120a2c3c450578cb6415a846c5b50d1d422e131839108fd0ef608f82930779422603f852ea10f01ec0d75085847a1a42841c17307d1420604e857ca0ff06ec0f5507b8f2241ea83ec36708b541ee1d383cc8f431e2c3e787a0a0f31e2c1fe87a4a0ef0a0c01650758b8618b2839c24308b941c63c785cd0cb2050c2fb506f847e1172836c40320cd41ae27c849aa0d3020429950678f1e0ea40a483cca0cb1f4c3c584090f45418e3c587a0a0c3109c21483b50621417e82e878887070e5c1c180dca0bb009c01486b8a0b70a3c82cc35f0621415e12e809d040941561ae830e84830dc41208462a0a70d6c18850518cae1c9426785728b97170c2e584b3002e215444787daa09f1e3436887b30be9413600d802909b1412e213842b050241261ae8310a08f18142ff811c878f0f1c08781528d2f124434b50458b2a12442ac4195832a410e0858152a083410482186fd0e12333a821ccd30dfe3332820ccc9198e1c0c662503fa07e390c2858e3e8f4f1f443d3503fa07639142878e3c8003001c0008341058a0dd4415888f107d212e447884aa07b1f343da503b8a421424720503980c603ec0cf8082a06f218481ac887102140ce1d483ca850b0354016428385060a143c450318b2e1562817c0fb0446066c135502d8ec61db41ac902b8b3e0372814c6530af1409e3c1860890e7223c43942758ca615f2137c275019609ba812c78b0f45408e06b8270a04303fc1cc501f911e21aa34bc5950aa10afe113826b04da1f6434b87b4855b0afc156802ca03b196c3da501b8a7a18aa80cc35f0625405e143830ea02b14f438d50138efe4046394900f8ca61ed2806c78707f2402e16983e8a01314f4318500782360762802c5d10ba600b2801c79d20031dcc1df4fff86de1d727fec36f06453fee2d685b51985) (q (ReplayFast.packedGroup 6 0x192c2e785f6a4c312ac2b4525f8eee1b0292ec5cf0bf5496e042808924314966053857ca4af073c1035255899e17ea929c1730c1d49463eb83930ec9493e264924d8b9a17e2925c6130f39492630d879ca48f1f6434d524581fe1a6c113902ca4871f543da52418faa1a92246c7830da61b4402b848d09b148fe328923d8b9a17da91dc4cf0dad48e60b983e6a46f0ebc21352358fb2098423d52338c9e48aa918c6b10da148be0b98608a45b18843ce522b839e1902914c4c9209d4836146828f0f1147f6359802ca2df020429a4f4b810e022c8fb498d8fae0e4c23f496f8fae1ed24aec5eb12931dc43ce493584861a52494c76f0d8123f60a685fa91771acc8b748ab915622ec33c895c917722ac32f91fc9157021c04588bb12ba252445d895d245224d43e3898d0f9625bc3d68087011623f4310861d0bea17dc4558929026e18243039071098605c40cc869703b23d2a47ec9350f8e263491588fd089a48343e2522b810e022420d87730f3948a6043808b130f170431848bb9176261a486c5cf0c7d22ee49a87cb12de1f3448687ad010e022c04492010e3a22ec3bb841b11fa489e0e792258baa1902911c72d0f79488633786a0a28f0df48a3521f8f7a1d143a1921d0d4126263a280dc926b24d44b7866f13121a6a90ec25f04a2037290dc1430bed48661b78324a42f0d943a55215825e07ba909c2b7079548461b287c0a41b1cb404580890e36261a4c4c087011619243288988929347dc4a4497b885a117249ac987010e022c04489350e361c7439687750f7e18c4906895d121a193c9084935930e24d4903897b0f1a1ed2908d2011175483e33c87c0a41b021c044842d083210f447e51fd810e022c3174989929247dc4ae4935926a47f44c4520b86be0a041884935a41224d43928987240e25ea904c08b010a480a903c08b011247ea902c38508f1480e2d78566a403021c04291ff847e07b28fec08b01121c7c4bd898723f71aac38e51f9829e17da8fbc5c30c6147d602f886310be428c86e800d058947ce07b80dca3e3415c06e51ef8aaa15642458274a3db121c28991eb89ce45468a8807088670d0c22c8432a3d300dc075851f00e1479e32a8208a3cb45440374f719cfe158c7b851e39d7e1b9475c51e1808a02aa33bc67723bf175431f51dd8452044c0eb51db8e5215ea351c639200d1a7635187ad0d3947662ea86490cd218fa8ebc10d044207cc0eb50e983ae076c08d863e9fdf0c6c13c90e89fcf00d40384fe59fce16142c78fe49fcf3fbc2c18fe68dd71bac3c451cf8f96473a8eac05305e5474e35c8788a3a319643da51cf8cde1a6a8e6c49509261e228e5c86509c9070604483490381472685382c4a38f17342fa51c58e861ef28e1c5c30c55470613b918b2239436e86d82c6a37f0e9c1e551bd80ca08bc06e51bb8f9619bc3e051b990e216f28dbc19d04d542961a3827d011242928b4c06522d146d6070803100d946ce3e687bea363195c3da502b846640aa8b8c279060a45c415151af8b9a423a8d6d17b09b946ae162801509cd46a61ef87888e730d0437087510e7140ae1b2902aa1b7436c27551a790220b228d2c39d0829468e2b18092a343195c2fb519f8dc63af28cec68d049145ce8b9911ca337122426c51998056136a40fc883103d44e64419138a32f009c160519582720a9c01651938ab616ea8c8c2830581463e3f88070a31b167424484fca3171fb48c4d0bd0585461e24184e6a30b0d948af50e9867e43a4182518390d616e28c0c027022a0f34160517f891213728bec04d02ba054c058802720a20b028bdc48f091a1e228bcc2191105430603690a9218145de3e5900ea2eb1f2c33787bca2e71fb48618160a2e3209c41d516f8d6200b289fc5c3094a17a289ed0c902d1449e418903502d1446e0c090c0a1a301340fd90d0a22f43b416150df821205a2039c05b00e5433e04290cea16b021485a509f80be427a2e5c0e321bd17262e485ca8fbb01843ee482f80be20ba88ac585222943be1a19116a077164c3334891869a43ba0b1c20f02c5223e107911a911b160c89e488b810a44fa444c523207501c602d807080db016c036406f80b601ba161c05f058502560428094860b022418241c3810e070a0e2c087038913a603084e889cf01842734091810a02422a3c08b0a8d139603084e489db018427644eb80c213aa163c05f058d0b2602f82c882d301740b4416580ba05920b3c05d02cd058602e81608a8b022c2a24093810a024a04bc085012d221e2d78564860f022418347e1911a1f8243fc88d10fd209e44688269107223c89347db911e1f6a440c88f1105214e429888a90f7214c440487990a621ea438c85310e121de43c8888905321e44144857910e21da411c8871045209644888568fd7224441240178fd6005a3f3c7e7002d1f963f280168fc31f8400b47db8fb6005a8a6c05f22994306084805d21811e9e3c587a6878f014c1e346d38f1a1b4a1e7c791079d0f463c883d08bef1e3c2fb44fd80d213f2041c06301051b463c686d08db31e3436c46d58f1a1b5236bc78d0dad17f63c785fc8bf31e3c2fc45f58f1e17d22fdc78f0bf50f363c883cc87a71e441e943cb8f220f2a3d2c78b0f4940ce3c89032a2db1f2c3da40738d1a148c03950d181ee02ac054826d21a209aa884c7290669) (ReplayFast.packedGroup 6 0x4f4e39187b4a7a3060c107824aa79f008400c87910f1e05629e6c0250032137439284d8a797147c7f653c98cae471a9e3c77307814f169e285230a4a3fb29e2cfe90a4e3faa9e1c6570bf94f0635786d2a77f1e0c30553bd8f2240722e5c0870b954eee10790aaa773195c91e52558b9a195c92a53b7869a431a92cc72924b14ed613b9380a767009400c87210e3e136a9d7c0d5004a4eba2a2c4870a8942be10a90aea763170c2f453af8e42154a8f5c015000e47aa9d6c7bb07d94eae38f86d0a75312d441287eea74f193496d539780ca018c9cb53a58fda216c27253a38e4e1ed29d0c8a10b6a22b29cfc06900c614ca890d12106e94e7603480652737173430553999c62060c70d5397a72e4e64709806500c605ec70d539980ca4e5c0318e22a72f4e5c0c081871d894e5e769817d1e31449e89382c4a72b006401187250e520b029c9c64f039e080a490c3fb0f49240e490889d0486240a9c8c105215922d621e847c912b22d444a538f8c9e1ed29c6c06700ca11341d783eca717019c03283a707d13c8e03280631e4638bc0c08f6aa7131c9c36c538780d2019c9c2c6af0ded21863f988610a1a1394004806e886708442195383a152059a9c0c341213d1f763ee82c4a6ff1e0c3c38290a6fb120c28184e4a6f709dc9bcc34f05894dc632c85f4a6d716e48c7d18f10d94b6602280f50105219e42c8866a38b0a1427e50df8b3a13f268ac7c92389333624585508c7318e40ef4c0b8c4e07125e4c21f15970d4421b4a9b842a437a4c7c0f703ea02a24b2c5d709321e224b1c63b0d2d258602a853309b51d9e3b387ab0ed524e610d8168836b19342a58676825b1f2c8dd91750cde10b4096934b036a06e45e486a1095b08dc22e41b9889a46ea0dac6530c9211343968be117e64dac605412d8f2604b469d91bb025a4dc421687731a2a06d496c8aca836b46ec8ba83650e8e263c33787cb26d904b69b891bb22ea0d94396842d0f261dcc3b8876f08aa473c32886530caa4de449c8a9b12c61d1c666896112ca32dc06e80df082a105c38b830105fe06d40dc853b0a7243743f084ad025a17b2666c6530caa2a6c3b992d892c734449b58ccc927324e49b58962a6f3336c9b58cb0a6ef081487b91e6a6eb049c2f553738476117254dcab326d62a6a9b8d1bb085a19bc3b98649244a06cc20b536f8b3212642a9536da43a4d3a9b5c76f25e94da61fa847aa6cf19bc9a553658a6e1c5a45cc8b926c626940948aa2a6c704940978a149173274453181271715225644a889f025e226a45ad363116a04a445c5363824e049446f5361811e07c29afc73f0f794d763c98798a6b717343c453598fb21ed29abc7750d894d5625493538d561b029a8c7710bd54d3e32a86a0a69b0fcc83d534b88864b9a9a4c4a70e1a1b029a3c709268b1b0c9a1c76f0f354d063b9879aa1f71eac87d533f844a4a5a2f2c7750bca1b1299ec7b326770814101804d01594ce635786d0a66f1c0499ac6a90d814cce047856aa4bf497c1e05331875a04f41e8532f8e5e1ab438b532d8e52029c19b532b897613340165329880602040d6516b803645aa993c05101614c9627b86f6a647472403853218cbe1a4a98fc08105ed4c762169090a63710b43df531986423a4a98bc6a90ef54c562da8756a62716bc3475311863e07ba987c7830da54c36133847ea61702040d7530989561b02983c71f0f694c1632d8578a607020427b85309d9b3b4c76681e51cad4c0621691baa5ff047c97b52fd8f660cda97dced103ca393a97cc6ab0d854bde309895ca5eb14f438b52f38c2a4b42978c6ab05fa14f438e52ef8b861854976c1290bd54bae2e78644a5d31ecc10252e78f9a1f02972c65f0c594b8e17e841aa3db16248f652e18d5e1e2296fc6ad05fa1c6296ec5d50cf2191a96dc7910f694b660dd8416a5af175432252d584b211ea969c3670eb54b462e185ea9d07079c74152cf85fa1052966c789051e10aa965c089067e2022964c6e509d54b1e2a985590c9a4892962c08b0b16220a961c34d043e43727f9c6870cc93dfe7bf8ff30d163df27bfc6870d1a3dfa960c0ff25254afe07f92bd844e0372187c35306560a0418752bb8092020a95cc70d0e12327295bc7030e0e1bfc64b46c78e121b1a95ac4ef00594aa603292a8a3f317348fc52b38d561b12958c7830ded4abe2af855d1cb54ab61b7845aa3cb479427252ab9cc60614724486990d2005a954c0690c194a9e2ce87bca54b03dc73052a38b0614348a884eaa5431d4c7f7c7151fdd4a7e0298158a50b00ec942529d8b86406a94dc59b01b94a6688780908e771c5439d529786ba0372084c1050212392a94ac11903bd4a4e11280dca15b0174856529180ae00b2947c7cb0f794a363e89062a5171ad43c44839867e0dcc41c8302a5130cfc13c831b06094a1e2c886df09cd4a162af8321012a43341ba526d8b2a49b2863c20f218e059a941c2f908490cc619880f901594a0623d81fd0f6949fe21c927d875e109293dc65b014e082293cc55d0d1d49de35486c2a4eb0e1423f527382820f32938c2af079549be32887b4a04b19442fa415d821a075a0abc15d0036055a3e9c5cf211d102e3e9840b204949b624884fca4d702140449269853a0c9a933c71f0ed9138604580850ad1135e26b801f09c149962069024a4c7))) (q (ReplayFast.packedGroup 6 0x20ae3ba86308493233c47d88c30ab602b40268045015e078405980030176021c0458085011220ac7dc8f431c563b9c0fa8f5d030e01b43f9882304921a2c2b3482b8ab602b400e905306220d4c2ad80ad008a013c17844e19126232c19888cf1186156c3d9882b019e03d42aa85530056007c24584970922190447d890f016207dc2fd88d71126230c2ad80b10e3e0b04270482b919e230c2ad87b3130220ac05780ad003a007c022804f12b2154c06d85950622138446b48cd839e19043c3842a89c3230c3d987ab010e022438f84e1119a3ccc7ca8f9103ea1a847a8868b12da12ac4a148cd8a5e233449284a5128d233614e88cc930323ec467c0850112233a4bec0870112440a4acc01f009a49742ab490f819a033c18888d38056154a198c8cb112602140448331119f2644467871f24d225f2198c89311960214044890f12b226041988293064e234a198c087011602247a1822d010a3a6438f88c311f6156c7c78e7f01f20cc47dd8fb7105600640228fb31c56146435f89250a5e0e0494d4e7f8112022c3d58e798ed61cb438d498192b2224c465890f11f6414c4c080cd06220c4c14083951cdb1c7c3d58087011602147368e751d161084739c93301f60bc2736c0f505e1260644988cb11f6414c4ac890f0e3e003405e808b010a26047488e731d4a39b414082c106223af4024805706be383475a8ebf23d21b848e44e73810e02140458e75045a414c748875f06a63af475f83110dc2008c14788ab22c2452a736c0850116021c73a822d05e2018c3b3859f06be0372499c08b010a3acc7528e7f08fa116449988c49303414c461855b015a0074022804f06220d4c17849599126232c46188fb0ab602cc0078003017e021c04580850112165c2a985550056007c2458499092218ec4ac8e6f1e7e3d0405680f51e8a388428080710fda216c273895f8d5a1c724acc087010a414c18880cd06be02b449dce791ce639b437286fb1155243e46188fb0ab6235e46b872b0116021404483270ad21c74149849d0d4e1b52469c8fb11ae1c7c90388d291f71c9c39188eda40e2602467c9910e462352465c89311f6232c04388cf11861ecc3d58085241225c4352823704c207b445e48cd89562332475c29d268d233e465865f1186021c0458085119e23ac90485690c5e25c424e84ab12be50e44a548cf921e232c32f88c3010e022c042925b11da48242b4862f12e2127425588cf28722332487c8cb121d24ce14e890a91f7224c46588c311f648244b84905870a11f247dc7b30f561a6a476c8d511d71c9c4be48d1823e0f12465c8c311961eac0458089240e1c6c38e872d0eea1ef4468865f20362564904866b12d923463d587bd0cbe1c9c80d88cf241219ac46848cb8116022438d808b010a022419287530acd230e3d5808b010a022447587270e3e1c9449b893b11961c6c38e872d0eee1efc192842d06de241496788c291d723ac3d58085011224cc394872111a626044be832506de242c043808b01121c6c38e872d0eee1efc20d843d11f523ae93588ed0e5223aa47bc3af07c923b690388d491d7481c49b48c3887a23da449c8931185239e384879e9127022c04285671126239c47687530116022438d88ea91bb19e43de48c391ba1c944614893912623b4473c71f118723ac90388e69127224c3d5808b010a022447588c3287a22ac38d92070e3a1cb447386a70f7a1c9c37a86f30f7e0b44829859b046603747d780f91d3d50f6475808b265d230e0428089287a239c39388c2a87b1eac384906311e5230e19288c2a8771eac83154398b9e4092a1bc43d0f7d50d622187bea867042c00d802909ba4ee426d51eba3d60b1aa18c7850ded50be0c09122a85b03ac3ee542b8f0e0fa2a14c3a9084d509e2cc835f0e951f768f587dca84b175433c8606a44b19e491254238f961f02a10c05302b53006384870318013a0e25592b29cef39dc7418f30a83f19442fb541d81fe1a729e2c70b0e0a1c3c699503fa78a40faa0dc42b0656412a444d3c51c8a222472353d996da31cc0978a88a78b4f649e2541999ea12ac66754178dfa1c2c3848c9ea56f326495b8c928c73046c31c48119022059aa0ac277069a0b0a8f0c0f523c1504e2e78640a82308b40ae540f8f1245eca06c6b70059502e3098798a8131f5c3b45053850e414aa03d20d062d407e02185170d7e12d276dc2590f9a11ea42eceeb1c260b9c76d4825868603cc3f5c755203d12ce3f5882c890714542b1803d01ce160c241937d10ba217c412886d096618542dc54058f261e6aa01c8a10c26248445853798dca4de2413c65b04111ff63fe88270545500632b85faa7ff07d405553fd8e4a1e348bb53fb8f921ef2748c08501163a4273bc1e903c639da9fcd2b10c154fde3c383eca22f09dc1a093f7222e1ff29fbc32101214fd632c85fca7e70dbc23153f18436448a9f7c64d0af14fb632c923ca7d71e0c2fd53e9864202529f3c71f267111c623887b4a7cb09dc16153e3847e1a529f0c0eb0682220c85687ed000a01b29e5d3cb1fb6149c7ee53cb8a3a4f2a9edc5070a2614447f14e41a7b639029efc27d213d4f7614e83c4a1b30d1c86c53dba7b201a49e253d98a1a144c2888ff49c8301a4031903f1c8201a4031903f1c8e01a4031903f0a1239129ebc7eb10814f5672085031c75) (q (ReplayFast.packedGroup 6 0x109aa68c52b009614caa67c2b30669533639690a0a997112c21254c98856109411581d8a98f02348ff547f819a033ca3f54c5847e08ec51554c38b9a181aa60c1cb040d52a632b94a8a97f1c243868b72a97b1c243868a8ea97708f434a54b9826e45928f1d1e314f552dea5a8c890c4628aaa5ac61d0c4227faa59c0a50af952c60858608a95f1c243858ca291fb195c26888fca95b0fd41f551d7a3ae1a7aa55c7c70f8152a626785f4925f390449754a7823e4412a52c1b32205528e014801f02b15286311879ca93f184c3cf549d898a233a06ac02501a9526e16983e4a933175c016549785f247eaa4ac129220d524e08f83c0a69f09843ec934e849b093406e549185a61be206ac0d50ab1523e24c8558a91b1f343de548b885a1f12a44c6530faa1a6aa43c12f220952162cc835f28fd20ae415871ca9074d0420d546b893251aa877c35321dd520614782810da551fe18b802b0ab151f6381879aa8f7176401654538736514aa3cc6130c2e3232a3bc70326b951d63098617191d51ce2e186130bd551c62629338a8df0f9ca36c22902260762a35c48b0da14b9e21e92e6a8d31c243ac546783b2109aa32c1730c19518e9e3879aa8c306cc892545f889a1f12a2ec59928b725942ac5459889a1f02a2bc5c326d55156262926aa8a706cc2135451825e513e11f81f0a89b1e0c303544b8d521bf43605449825e511e2e185eca88b00b41db903f8bb21e22444d03f1111510e2ec81750c1d510611f8690a87f03cc89c543d8f5a1db2a1cc127220d50d63e487c0a81313dca1253e98046034c18b53db81ae09ca9e5c7c90f854ebe14086d6a74b0e1419d5377898e15f29b5c12f0bd54d7e269935b857a1b5a9a6c77707814cde567812f19f54b261c69408a587134c2be52c185260f1295cc12f07814a8e3838d1aa18f0174863529b8d4e1c72943c12f078949ae15986d8a4b72a443848a8ea45718443098c98a44f18443098ca2a41312a495951e3847a27ba8e4c31706be1d9a8d1c4f70df1467e09785eea32b390448d51818e164d528b0c5b50d29449611f81eaa22b090c4cd50ef86be1d92867c0cd01960c5c01381d6a07708fc62e5017870e0cea7f9d1dd0c113ee611b842d08f93ece2f58f958ef20f027c8c34301e620fa7aec6110c262dd27a8c6130c2a2762799c0ed26d53afe32a93769d7b18843cf4eb9856a46520e0c217038101ce07680729d6b042c8c04eb381ca433a752c599258d3a8637f940490c303b44304e978baa48ba74ac4a7266d3a4e02f92c29d2316147f94e7f81da4a8a73cc349224939ce3c284269cdb00ec9f44e2ba7b64f2a605c219181538363c7935a9c1716449644acb8dfe4ae24c8c0e7234526061ab92c092871f2c910493b8faa1db2499c7210ed923ee078911491db03bc87748d7843e40ea467c65b24b1232e37e92769187193c913488b81c2222a449c7cd286922361d484248c7308b431c414182824d323b5c7c926bd18f611686a289c71f1c3df433186b6405a124c04f0581012646588931186156c467804911ae1c9c47640498492021c042808b0c7a39d40448e9906621eac39190531d22012406d831308421f0c04580850e82167475e88ab0dc63ae2024c2490c7a012404282490112022c31e8e990e46414c38f80871cea224c3d580cd06220c4c14084211d160e547394049810a022c75d80491d721c8c0448e9911261eac2718e8b05020c441af83530ed5138e03480850112022c74c872320a63a440438e750f5602ec4998ebf1d7a1dac370835322964dec189822b1062103c75990b315950126042808901163a6439190531d221c7c44980b3001e02fc05d80bd09c623ec745828106220b041af804923c638348fa888c91f7138c748808b010a23ec70680631266478c37c88aa92671c7c3918087010a022c73a80891d321eac3af901906be108406e8221126523ee05980bf017a022c042850d233e1f7231ec8931196233c461855b130218f446b48c98aaa154c2e7848b0bf518f644988cb13020924461855b010a022438f863d019e243c2a9802b003e122c24882c11d2a3a5c7428e9b0a024224464463d9126232c19889810492230c2ad87b3010a022431e88fb127616642ca8e97010a02247508e9b132202cc0078003010a022428680710fda216c9438e9e927709240448085010e1ecc44988c30ab60cc446589810c7a23ec73793af119e1eac2aa81c901ba0e0404580891cf123ee043808520a623ec06d85990b2a0c44189802b051e155c0e7893a91f715542a9802b092e48ac18a463d91f6224c12480850112230c2ad8e9b0c7a007c4a185528c7b092404280891d36224c46589811186156c31e89438b32165474b89431323382c749895985d61d9a4a1c0b3000614344a180708c7b02140448e9b010e39bc38f88930f6615542a9863d005600a4245849105823a5474b8e850a02232429780811d3e054c35f8e530bf622e2464c925053a23224a1c00f017e4e9247dc8931196260482988cf1186156c4a180db06be154c24888fa9287414c461855b062200ac2a985990b2a23ee04580890df2257c45544e18dca1f72124c89311960cc446788c30ab6138447d88d704921ecc3d580f70d4203e446788fb0116022438f89431f723edc7ae868b240e25b24a1c0cd20a60c4418982811cd9) (ReplayFast.packedGroup 6 0x1e34ae995ff2b9a06ccb2782f90c5a5944660865f184a3ff4a2c95fd05261eac9874b2f965e32fa623c65f0f812cbe59785c30f1a574caff95cd0366593c17c91f70c5a5944694865f188e0dbca2f83250e5a157c3ad4b1b8e3e4f02585cb1b161533de38f86d896375924b13878d2ba657fcae681b305f2414cb2796512c8e33dc58d86af2649598620381b096175924b138b0b0f1a57fcae696512c9e308c658817306de281cb2fc24308c55926b1395d32b9a06cc17c9648ac235844315565d8cbe1daab2dccc32c6634148048d2aacb3080c10380f70159595e66e8cf9196614f4af4d5d32bd25732b2ac5c32011594e00e802b09b1594693f83af0f1a57fc9a588932c9e1a04300835f25c21d2a069c0d50f1a57fcae6964f089a414cb1380d30f5651643df860520b6167c1af86f70e95593e22683af0f9251643df964da0b618043c440d3ab9a414c1d7878d091a52043c483110d620d4c06982b90db2592e02582f0ac9332a466a8ce32c8f14f441556458c26590e3ce87710bd15906b1a904b0da54b863c692e0ac7f14f42b2563d85721b62b1dc6791185035606a95d2ac7312fc36b40d58e4a4b0c06a84bf271a0ebc226960f29021092b1bd6372c5d48c630986170c3627f206ac1cf25861c9432d80d52b4248c4b0752c38cb61c9405192c2ac6f185430c8c90ac6b1e143599048ac6358c461756339a0a170c6734f5d9eba2dd45d4861117253d76b198f5d0c3a2d9ab19cb6b0c2e2e22b18c61d182558be5198a050c222872b16ce411139034ea4080d2ac57583421240d381a6583ab14c09d01b9035606a8572ac4f579c26a84c10b9a57e49c6960eac4b18744e356238b5e16d45b256218c462daaad9c5550b2e1664ad9561f8d5a1cbc38c561d8e1e1c145db561b80c601a429740d381a60c42b0ccb9516f640245d256178e1e2dbab0acbb90e1e2dc2b09d60d084d584632f92e6ac1f583401681cb209158361da83b70059582e2da8ffeac13080c10380f704e5581e21687c0ac0b0074056560385721b52830c7cd087a4184214960186be1efaaffc3af089a566c1f655fd875e517c22695fb884a416c3c453af8f0e517c226842506be1e1c3e084250f564ebaafcc78d076a1acc3c455f78e1e1e7aafac61f126957ce32c81430bf957c612e847cabdf0b4c35786f4abdb0e6c1df52d3a5a611f2af5c1b32011550636895410db157a60d982f91055557eaaf83beabcf19648e355e5823e4b02a38c72528e1578e3c695e18e4a4072aefc1b30c6157763bb83beabb710e4a94d52924fd57661b79546abaf023410355d58366574e1d7844d084d57467fe95cf85f257361d7844d0849572e2f3879eab931c3c3ae55c7811e513aae2c72d0eb1570e1b79542ab831c0ca0255bf8b5e023c2b34caf86de1d6a58dcb1b186a32bc678836f0b5e1c0c3ae55bd8d5e1b52ac9d593005956ee2d793e2ab73023c0f7552da4fe10e4a9655b786420f12adac48b0aad56ce3e387bc9a6b34d4384870f192934d669a870d194156c63d985f48d8f0a7436355af899e56b639286d0ab570a741e295a9823e48f2ad3c23d03d556967508bb2ab4718743cf55a18d661b42acfc6ad1a65567635b8788ab37414c21255958f065652a64d4c9021a10aa824c42b2092109aaccc78f0e42195c4b755978cae133c8e3559585aa1beaac9c3b5281d525ea4b842aab23047c9e3558f8a42146c2878fd8ab1b1c1c3cd558b875e3832ac4c05509b5561e35982a90da556162e7864b0be94f1e9e3879c831f090c0c755838d660aac3695581893a4acaabfc08f23fd55f61fc9566aaf70ebc2248424aaf3015c02985faaaef047c2fb546b8e3e51aa9d7d3af06214b2639192c8aaeb0d9ca935573894e1b02840c65b21014ebe35993aeaae312ac2f4556f80ae1372ab6c7930f3955ae2528611276155a60d99508aacf0b4c47b55658c26558e14e9002aac3184c63e555f87361092aaec12912b9556e0f38568aab312ac2f65557804e0c42aaac3110849554e14e92f8a9930ebca6455518efa1bcaaa7c72d0ecd55361ca876caa97184c5d1554788c6551c19451fd8db21b4c26991fcaa9310b483e554783d20f12aa2c39308f1550e11f8462a22344443b655418f0a412aa9fc3af07d154f614986d2aa77035c1355539811a0ca2a9bc129133d54d61ca80dcaa670374a98c3950ecd54be14e9286aa5b414c47b5529a0a654a2a95c3c507821de43b985ed0d7e1e6aa94c3f511ed549e11b8462aa4b0d7c212515b872a456aa91c4f70c0d54863869354aa3f08fc11d89ceaa3b42843968762aa370b4c8a75519847e47fc18e845eaa2f42843969490aa2b1cb41b38766aa27179c9595511895647ec2b4831f1d05233632788ccaa1f0a4c9e0550d8efe1ed2a85c3670ed954261d78439084d541e08f895ca1df43bc1885505811e0c9aa81c08f0ad1540602780aaa9ff0d9c19a5223a4461c5aa7ec6ff26b953ee16986f6a9f30e24a6754f7847e10ac21281b3085a47fc22f808d06ce0cdaa7ac4ab29e704bc7ca54f186ce117aa77c4990d7153b62cc8762a5374a6c36b54eb885a116aa74c12f25ed539e14983bea9cb478419d54e38bba075432054e1811a0ceaa6fc7c928b13e567ca85eca9bb535430354db825e2572a6cc23f29af16ac34a54d5892216542a954d38f0e)))) (q (q (ReplayFast.packedGroup 6 0x1aac44682f903c21c6439687bf0f920a7c68185c313710a7e8fd86ab0e321634a90870906de3ff490c93530eba0a7c073899109561ffc2dc4c49911a1e449d795ff13da593c30d88e718914b4e35a802ca1e3576c0c78b15186e30bcb5d8b89053a1134ae682f91ffa33948488ea119c130deb1d818f12423414b19844d124234ac3558969aba625a4ae649b9a85222344b4c1b305f2253e31696c30e31063eb1d894f2d76063c4b4844d0c2630dc4ae812916c24ebc4dc4c378c2653f43cf8adb0e12424456f4b618c26400c9d886bf0f3d25a64a7818f0c265aec22695db12d2558c309963b16c2574cae681b305f241d4473865f186e1f043e48bb896c353f45cc909111ce2e724b4c6132d7658ec4b48b6129fa4bbc9d789f12122239c4f94b61ad76184ca7e879f16ba1c248488b6092d32d5c9d7955d13d5063e4a796bb2c7624840c78ae116524bbc9d789c0831f1134490894f2d76063c2e192d312d25744a8890f12bfa4bbc9d795d3148a06cc97294deabfb2ef45c287c92d6e1f043c0865f2cae109aae8cbbb25de57f2878d0f12a730a74ae850f1aa220dbc5c284630cb60dbc2e182372a7217ac878811f2c9a3ffa969c94f089a063c2e190612ce24b9a4b4c18f12425aec5b192ef275e27d20c7c9212c765aec5cf829d12d231049d795ff1452057c0948615031d25a6b1d8d170d5625a483087cd25ce46cc0e3865f0d021cb4b598d1925a6286474190a10eaa32e429b83292d7e1b12b47c7c90e7e1d8ab26c2030d16595aa9cc2370b861a2434690750c5632bc0d987152d1e0812878c5eb0bd2047c35f9539104d30de3098c350e5a1f143df865f0f921a4483a8243275e289a578c2f91869286697c8759063630d24a7d63b01a6253cb5d95db089a28647508b1921222c744738621275e26da50ccaf1275e574cae681b305f230dc3968c35171e286414e90f0986f1f143df865f0f925b14b264af195e21bfc3848c33212230dab62c62d0ee21e743cd86210e12286ab61c65f2d831cb43e256bd81e61d4c1a2883e929f58ec4908b1f19f2253c66e96bb17260a74b5e90610f9a10f497381c70f7e197c340872d2d6633ecaa990a125a614dc29e8755256632cc19496bf893a196c0468574ad7b0a7461c92b3093a5734af482f90a6e14f49348ffd1966023467d865b0e4215eab5dc44d07e2566ab5bc7c92d6d5ae617c872d0e315ade390901cad6b16bc49a56b38e8a0e0cb58d5f101b95abe25584a918d55ab625584a918c5566e1d7959b11ed5aae0518826ad5306cc101519780a6465ab53c55d0d81514e2169452aa2314f4a8856a589ee5242b51c7ad238d5a862d78694ad3f0dbc657868b08c55a76b2f8a14ab0356048e3569ba39a25942eb917b0d6a126ab4cc61502523ecab4bc42d25595a5614983caad2704a41e2569183e63db2b47c08d24315a361b7965ead17127436252cda59a4122969c693046e4b4ab44c7c708121e8a61ac6ab0e312bc65788c34ad0f167c3e056858d0213cc306515f80d2457ab41c29d077d5a063809276a5d719640e792eaacff1a1c2b24af198622d54aa98af0880b10143d2567d89564d4ab3dc203040a59e60268158acef187c63d5675887a2234b3b831081a759d406942ad8bae0ab2b3bc35f236559d615b83f1206559ce39687beace306cc972566f85a60fc447b566d875249ce2019272acd7100493956698c2a5942b33c5970aa9599615b86d4acb7175c3c45657836641d2b28c2430d2152ae21694aaac9b2844b2f8cdb06de2c4ab1ad6592c4f014410355f58b5657d2b0cc5af0eb5550699586d0a61f0dbc3ac5053893a17a2271c4cd0da9034e069878d0f8e0ebc22695ff2b9a5164b2684e2997f17043224b798736539a478c1290781237e3d5847e81a7034c0e783af20921754afc48558baa1e2206ac5970aa5034e06a80d310aa237c5bc8b9f2ca22e54b138b870c262b5c3c68b572bfe5734b278b9d0b5e0dbca3b875b2cae2e6246fd62710aa237c5c985c3177603545c2853d1752034c478961116c523c65dd853d15c223c48fb81b32c6a414c5de85af265e0dbc5db8cbf0eb5237e06a885501a65944aa096272c324c3c46f56418a7a57548fb48df96ee237c56a8b550a7a59045c885af06de4cbc3ad8b8d2caf1cb4b24c6af1849590629e87c920a606cc804862f0eea488e32f9222ac33589c9878b8eaa83589c5c485c32baa5862829c71f2c8255041da83b7265528963a1876290ab589c06a8855144a337468290530c2a4ebc5145053944a32e4682878d2ca21134aff95cd1882593c8298d1911ee16bc34a824307f228a2587c4f70a65289651285c3161e5924b2b86152cb5598e16686f6acb7574c0d99009275e283ab2bd6272baa596ab24cd2b0c2a57f652193af82e657fa597c3f921052c3e5978a25ac4e595a42ac855161e4ebc30983af089a573417c9053278e04a4512879d0ede1dc43b987190bd20efc396849d05261efc3d586d8944b453c51253af961e589c589878d089a57fcae696512c9e414c6168cdb11ee0dbc231824307f22842587d62719aa57fc0b98a1f1617186caae485581aa034c5878b0a8fb71f6c42a84b4961f2c3c987c613165f1e34ae981b32762127483a865f275e57f2587cb2f0b862c3c660d5d5201132fe3968c2589ee1bca587c5c3161e) (q (ReplayFast.packedGroup 6 0x5e063e584450f7e0d6487d577f8cd61a82bbec651239d5dee040977982e606b2b01c3b307624e1c35784f12656580cb775777a8f231dc30e8ce29c633bd4718817d1e495dd6028805504015dce9368572aee305d49df576f82ea182cb928608aedb05d41f450f3a1e60f9abb5d6ef207d5da60b583e8aecf05cc91797658f0e0f9a849c71f0fae424ab9dd76500ce0fe4b9d5765ac1a00b409981cb0bb24592bb1c0f501595d8635884c10da15bae32796eaaebf1c7cbaec4d52c795d6e35982a905960ec4148575987d60b64babc6d32eab1e141f357538d660aa41658290aea3205c3f7574f87f25be2ba6c26123cd009600c802509b15d2e0b9860aadd75bac3228677045a0372921d24301a55d260b881aea7b703349ed57478442077aba2c209040a043494f574380aa0562ba0c30f23915cfe3598f9aae7b00b40e596128937175c24d573b875e420a1bec33906760df418b573985fa440ab9bc62119513e7e7cf8eb1063e3ec298cc4cf0af93eb617c81b308313eae26085d10bf53e6e38f86d29f1b3eac98c8f8c9f27077c1024ea78466109a74ece8d1f5a3a9c18f8f9a9d1b3a3418d83211d393a36746831d1f255cd6b778854adcb0734b72499186a60c4a01ec03d13215cce1d483ccae630bf4191572f8456077ab96c48b00595c46b888bd30c2e2f9ab88c6132e213b1e2af85ca9c3b387476b8e1503023b1ab95c1610016220a78dc61313b938767138e1d030e3c6a713c17b02fa389a7f2c58b1fc95c36b868ae0855b1e34b91878d207e0ab2b94c06500595c9e93680d50c0d5c962cd84fcae470e9c3c45721a1be1d9ab8dc64f2e355c7e2ec811cae3717740e6971b2e3b0354322571b8c9e5bac3208553039a0a120e4c1c90c8139fe01a8e7eae332fac4028b92ae2f5bbc3c4571589125c1ab89c39d259d5c4630e8bceae1f0fa408b8788ae1b2d4417e8bba9c5b142c2928e2cae1704e4016570995fe184c57d570787560eb401656ef87625bbab82cb091666184458f57038baa5baab77c3b3005959deb3b89f90c4231c2b3bc61b0c2627f29f0c05f27c158deb779608ac5f58dcb17967719cd5206a408316ae0317641d98788adff1964802802d027617da921c65524855bf60b9922f0c1a175c27e56fb814e4c12b7cc17307d55bde3c383e4ac6358c46108c390c22312ab18d6310c2e184c60b56f5821e04443c456f3819e0364139424d84ae0932b78c22d2ddf089c10156ed8cb6476ab75c64f0c7d5ba60868204adcf026c1024ebfa43a037404d8ebeadcb177432056e382ee183ab70cb830b562dcab6fc09b066d4d6632a9358adbb026c1c58336adb7176c2a956d988121e9a985c7092aa540a60b983f92615152681491ef0a9240c2b6bc9cb0c462d9ab6ad6d50c2e186c4d956d595f6188c4db56d389de14cab68c6ff0e122ed29bfc2cb26fd5b3617c96ccad9f073c32256cd8a6e1c72b65cb39053a2edab64c571040d5b1e32a91cead8b2ef43858b74ad7f1c0469f53698fb2098421c9368ad77113484855358ed61cfc84886730ece113ca9a56b38ffe0f2aaffc4ab2bfd5a7e337876aad3b096c4a1568b887a46eab3ad4cd22e959c616b80dc918719a4461566b967a0a745de566389ee127429556578cbe1a72b27c1b901a559363379458ac1f034cb00c7d904c21954352552786de549a0e3c451038e109aaffc4a918d955162559544abfb113c3a287beaba319cc3e155458952318290fc7cb0caa487aa90c6fd0e5e2862a89c44f2c021092a49c6590bed50a63568718a81b188450a40d3875e034a835c4bd20d50a7e12c829ea71b524c91e52738f1247e635a940ca1e31adcb314d2981020bca624c65923f130de25e85fa928b047c4a24b178dfe49da4dcd591247926368388b8e92d30fd4147c7d72a89034e069938d1c1a173432c878f2b9a4fb4147814d0bea45ecb074947853a251a4a7c65f0d21251e1e283bf023e1ddcb4585fa928b12742fe488d889a566a3ffc2a7056a00b2278c2d30d6a13c437b471386ca0d8437c429f880e26320c8c1cf2a11063e27b852a82bf1c842be40d3831e034c0af829f19be06445d0963b19fa4ebca4a8a2a83230ea40698d1d2c7633f42e192731456186c3ce876f089a26e20afd5db053e034c0c7815f0c265aecb1d8191175a257409493af146d0646309844d2ba657fcae6959b03660f7417c879d0ede1dc43c98719129e1cb468387c50c0a1be20afcb1719d630c44a389452c76335cae995ff2b9a06cc0af82f9105614f42a093af142a5a741218621126a41cc1b7836d06d21a440c8879f043e149489c429f831e24840698cef01a6248414f8bb11a4258ec68692ef275e28ea14fc0d3124234841d4829f20c210f4b3581cf111a28ec686967505020f4408f92f2853f1e440698921166e34dc6908c532c7634342e1829f285222340d982f92caa47dc83a894f19921c4cb5b969f1a710a7e1d4842d08ba090c9398a3a831f576c8788c37031e0a7c3ff8ad92a5604a49d789ba8fff063c14f90f1186e58ec22687ff174a0a74801861b275e28ba3ffc6ab0ffe2e542e189688fff0a749ee951320050a7e8788c37031e1e4414f93af2bfe57344dd964f0c36239c598429fa1e230dcb1d818f089a50a40d98c49053e34042e1862d0cbe1f043e287c90e5a34a4384930e853f) (ReplayFast.packedGroup 6 0x28c44908a330e12273c98582d313766114360849d0f3e610c8d189fcb0af1cb461a585581360ceac22d53314624794c258a2b0e5a51a4517949b86ce5ca28e8c78f23a118a63149844a3030bf47fe4637892e18dc2ac4629945e613ca4d89cf13be18a44dd984b14561aaca998a310e121b6c361829305320b4cc2a83e907ca114c8c089fd05de3e9c1c391bd0afe13d486d8fcaa3031c249a9849d094e46045048a131c1a1e0ca539400b0ab1aac16987090d860a4c3c286f50e5a51a41b382eea2a71efc3e0872d0e8e1d2411891532e5148163e684432409526e31489bb074e49c2314d84b14561aaca998a310e126154aa992f9139e0a4c81989df05fa47eca4d87990c520e6c1e54629893a1dec20d85e10c52284cac28a1ea9371dcc20a842d074e526ac2ad84b145654cc76b8a30b09f1134ab35411a82218fac22c7a514654796c278729137654cc518984b14562484519870923ca4b4c1f889cea6371cb498d51e5b09628aca998a31124228cc384984f0e5226ec8f289cf25a70a749a251e591420b4c3d79835074e41ec15382b507d2042c96991e4b087610c30b9844b09f1eacc2790631465613ec258a2b2a6628c43848a2f309628ac504984f2cfa284ac27c5cd309d614e185842ab09f54cc518984b145656c4a1d8a330e121274c275851874e0f42c27d353145d466600e9198b09b01340585533a1221dac119873f11420b4c22986f90b3654cac25d84b0d5e1c9436884cf1426134c25f849d28e21e34c2688a124624ec4b9a8a1eb0971abca7d9799146227f4c25870f309b2484519584b8d5e61244dd8a092f3228c44fe85ad309628cc8328fff13d9612e5049799146227f42d686af13fa1e344508ff52462610c5098789209e135426096eeb0930accc23c7270da561162fa8a12aed75dac01657858b3e5e12c21c6170b9a284ac20c6830f813a9e1168ea6b07f2b6c5a582fd1765008e0158023003a58aaa5cc5cf075e0754a5c583d8e122af2be9d7d308861efc23b826313115f5e2e6974a90cf1e3c32587b48a8f1964beb44b5890a151c43384b4aec70114bb1583b8b9a48bac18d23f0ca25e8602a85f4a7331c9cbd04e71b0624e6473858398e4a1b62c1bc6590bf560d61f891beb0671ec4101583183d239c2c17c34d05916036371980c9e9302240438f48b05b43c435a802c89c3164427053a9806e12142b093a9305703840385687ad0e1d2ac14c7cd2f061f0276bc70926a53b3e7318ecf03ca3b5a738ce7d03c639c29ccc1e71e591ff601d83210ffa39b2792d399031a06047925827804e054ac12c62503b141569069054b0471eec37d5821890e1624273581f811e2702c0cc01b30312bae56f910515d5607642388ecb03702240438e6e907309e418d8838b03300a426d4821841e20840b0417b82f6395ac0bc7270da1605655c89a7048629f2c09c0fb044609ca8cec0f12339410e0239042b023011c0ac580f81f609ca9bdcd1b19d2184c699487b8dc24dec41a887b0e2160368fa84e7213f003c00a909eb017122c06a52518e3e4942c04c7ab0669601e96c82ecb00b1c8c19a58038c9219ac32058018c964892bffc2672f455ff60b981aeaff703ac8908070aff31cfc379516780ae459c16057f78d6a5bbc84157f58d5e53eabf9c5810b755fc6303860b04620374bf7c07f0a6553ee27b94faafdb015c1605671ace21be2bf5d707005a5fa609a83ccafcf020458746b58d6a13e437b57e5829e41eabf1c7830c82191424c80d4afc31e1c30457ddafba26ec30989b6afbf2c7c599861513815f76310861b16295f6e16982eeafb316b47e957d7a00a17d2beac2f923495f4e129844108ed5f462ec860aaf9f0a6c40257cd87de41eabe5c3ef237d5ca635597290d855f263eb847caf8f015cb9657038cf25c0aa55d4ab08b95f160329613022600b2be1c6e50dc23f2aa16c34128595f0618480d283ff07fc3da515581e64552899c05b22655efe07983750b7621c442457bd8aba407a9bec58326f95eee1ad80dc8387162424384e4820f041c10681c2af7308740b45549aa921da2bdbc5af0d25504e3259412af6b1c8c81e57b3885a311abd8c0eb00e15ebe217845aaf5b0a4c17954d3839e534abd5c0f308c5486e32c921a92eb4f4c0694953873a105a4a0c4c92755239620381ae914324844ba806900ce019400c8023277e182c9ce877f0f0e17544a091e512a60fe41f888a1292a23920bec17d02f638a2bd4c06700ca5e9e3c283e8af4b1f243df5729986a0a4c17c8334ae1f1c9c9f586d6addb155439091eea1a31ebc8684e79842e39e27f2c65f1fc957f63e495fcadcb029cb7656cf8c9e5b3aadbc71f2c794d7e394935ea4d71c9c935523b8e4a48ea736c0e51cd9560e32796e4a76f1c9cac147d18fa2499288bc0e1222d15de02f93b68aeb15dc3d98574a3cb5c3c1f4965b2e51218600382c480270604430850d206a058c009800523c942be04390ae871756dc231437b87160dec06e577f8f961924bbf57a38cde1a72908d2110f795e8615993c0af3f0abc19d579d8e921efabcdc2d10de95e6638f968eaf2f1b44ac3932aaf2b015426c57938f7e0d7ca89842902320762bc8c2692f055e3e1b7845eaf1b0e74bc5c125078126263a18988af1325ec8dd57878a9618fabc2c359257d5e0e223844501b9))) (q (ReplayFast.packedGroup 6 0x626e3c6879131275b445d58703175d62462558b84b11713cc305581381da03ac6e656b1a2861bd2163c277058d54ce1bd96b0813302643d8878d0f52622cc0985e72a6604a4c4886133126626c34d8a2ab137624cc0980993116179ca9981293122184c30b87b10f52626cc34869b1d4228b2c4dc78f312a59dac49d8130132622c2f395330252624430998930cde625e3148a2cb127604c04c988b0bce54cc09498910c261e343378ea1145562463c5878d14764d4c52155338f1a1e2c3c898912a662ec4c349335176d62463c8878d0c2e186c4e3989113a1604ec4b988b01321e2c3c7981331262872c09c09902fe06240c58ddf312e1a14c4580991b2a368c6ae83f5302562662d79320b12f62543c7988b0f16339c50986232cee61a4670878d1d42337ac39c3891265201ec35880704be61cac4ac7b1239d624e30e89f930d2501450b58738f621ea4c3980dcb1231e443c589d930d2623e75089d2b11b37b402b8deab1170fe404c8ddeb113027c19d58878ada137ac42c0ff067562062af8f32b0ef04bc548586f8efe1822c31c98922e960ce3408d14afe32aec0978ce6aef31e443c5878f1eba1e34b82829d2cc333bc9158d20a2b3185cb3046f387f25de20d5cc89245631ca0ced72915f5026604c819d0de6047c3d487af0eda0e540d5902d8f521ebc3b1911130ba1dfc816915901b906ae0b89863100e0bac0d556618c3a337a379c0990de606743c796612cee4906c2e9240acc31e343c7861731011bce0ce86f30a1e1484293851b0f1a1e3c6f38d5b1be24796025917ea2a70fe40d54deb8f1a1e3c8bf46f3823e1e2c3c7879118f62dd4097812915222814c30985d0f521ebc3bf86f31bd6181c2ce87629bd703643d487af20591bcec2e87810f521ebc379983307021d941b28363229d1bce3bf922e833b617408f878d0f161e443bf97f122a661bc2f39877194a2dd464c9417025e2a44c428c911bd61bcc32f86890d0e18246cf819d1bb537ae3d8878d0f161e3c06680cb019e01ec12b91e52cc20824b18809b013a5c1426b836f1b951bcec2e87b10f1a1e3c3bf86f30c0e18246f584f909f605c426e80dd00ea014402b82d10412067417946f3b0ba1df4c43983309f6167c3795833849a03741169832b10f1df43c082d10dee1bd4302836507d962163c587b10f52096c34f98330cbe19a40d99075190d61de8a9986f0bc65fc408f87b10f1a1ea43c587910c2261dc5d88d21025e2b0c12d869f3066197c33481b320ea3432c3bd86f023e1ec43d4878b0f221c2c5de8d2d025e2b3c12d869f3066197c33481b30c5a3462c37c78d0f161e3cc3751538f1a1e3c8a998770e1a1c3c6765153afe205e408f878d0f1e1e442f186170c26621464493d922a6096c32f8669306631fc0d9862cb10b047c3d887a90f2252fc384812f151e323c12d869f3066197c33481b30c5a3212bf8c78d2fe2621430b861b14061c244ff58858f1a1e3cc3b98818c461c3450a58778f1a1e3cc22cc730e1231e2bf8c78d0f161e3cbf8984530df33bc67d870b18f561160949532afe31e343c58a3b148a1c2c50255338f161e444ec861916e90266c2e878d0f161e44c339869281a026490e986f2a6548763c6878b0f1e61c204cc0990f521ebc888511987ea0f9204cd85d30d2503404c921d30ee6184c22985d0efe0364bf887813102181488c5881b0c261143bf985b82ee1822403c77f100d6116c2e984501b94876c2e87b10f524904c2d986b243a61ce336869ab0d71ec43d486a481336174c34940d023e1ec43c087a90efe61cc27982cb013205d4304811d045a0374c30985b30ee4874352540d8f1a503430d9881248261ac51a98838e0628e2c40c61b0c2661e437f8a2aa81b1e343c79865248261fc37f940d19bd61fe6708621142d61bec378bb10dfa2ef2c3ec9d9053a28ea04cd87309e613bcc34985d0efe00b404c80dd02ee61ee3418608b0f3184c30d8a2c8133047c3d8878d30c2616c04c8209243a61dcc32986b0c36184c51558778f1a1e2c3c798710f161e44c378f511751616e3c6878b0f1e1e4445c986b30b626b4c3acaab025229aac35d8650e121bfcc3558738efe181c305823130ba14cc03f868101b928c6309861b146161c66778cfb0dfa33d2c37c78d0f1654cc0948a450dfa28eac36c9ad1556185455d586b8c3628fac34c77d29f5619e08f977aacc30964b30577b87f25deac32c78d0f1e6194381870919d161963c6878f19da1bfc67958638efe05c43048227035161863d487af2a99617e2798532b0bb1dfc03280690c15616e3c5878f0f22616c37e8cfb025e2ef2c2dc78b0f1e1e4467a812f176d616656486fd159d612e1c082cf05e949063d887a90f5e4902922d7850ec5490649d9245248161163d487af0efe033c279902d0c0d610e0948a44aa671e2c3c88a4102522eda8f2c7b1049a03748d1c0f90411454e3d8878d0f521e3c3c889ff19124f6412d869e945f089c97349ed884618f4afd46298c5228bc1fa89ec945f28bc1f88628945f468c3d6984b145654cc518892114661c248f288a1139e4b4c16989bb3086277c22683af07da454c5175843b09628ac4908a332a6628c4384934505264b4c4dd91a30f5a4794c2287bf085a4694c21845aa34728bc31483f12345610e17c94fea347612c51586ab2a66) (q (ReplayFast.packedGroup 6 0x82c117822b1c9204240b04377868a0dda21ad8fd1c9e446c43d8e07006a03ac03687ed2186426c72b83dd1c92430421a991d1c95426e112822f0456393484d8e48b293646c72c59478b0a44cac93ce63255606341118e4cb22f0634731538190f6381a88dc8851ca910d64428434a137446c72544359c0e39641058e55068610d2442c2df1cad10d60748459213610d21bbc75106ed1ce603480dd252e0d841ab8e531ca23954044827d110a03ac39c9380b1731494730473d869e15fc39e51eb8a261b8c8f5516981fe45a29ebc363267f16743a552cb85c2649472a4a9b904a21ee1718e56904b398c73092cb10f6394473380fb00c6209472e859d1536394c99f80dd044a088472c882f1c954cfe43d8e511cce0d6472a80f30eaa645c13e83471cb6393cc5c8043063664849eb82a290f721ec965d9271cc6012c73380fb010614a473088251cb921ee7338e511cd2396c9658e630a36645c43d52cb9cce1d44c96487b9c9e62e443d51a7a34e059a8c2c4ff0a3e13f42448e5a9537167407d8063267e0d7c72c80dd22d20d341108e491c962a6c40990a327ca64fa442c6e30dc239748c28e6890ef39a43a9858701e61b6c19e80db09ee2214724805d04360044728835b1ca621dc96540118436017489390dd0fc643b4008512780160034893488589f22212a1fc753287d651672483e31cb1650e73085830b0a644c72e50a7a14e01c29c1c035270601b2896c585225951fe0c6911e9003108403482330b364a5c06f88011caa03f41878e071c9e0604a3f91c11ca151fe1c38330a19f395c16d8e4e900310842cd8233252e200472f863b28fd20062cd8233252e398c02e8421030620040f090ceb2831b84733593fb22e393a008c01105895cae436886b21925caac9ec50d326a47aa8abc06322ad64ee2888e628593429c1645291a2f64a42c9cce57326f0f7472444e789ce64d63718e66b26700d4c9759318b0e39a2c97c0ed00e1649e0d28e56904b03ecc9180630b060184c97800f090e397cc9899270b3264cc3718e5106c603741058227044a399472c8687104a64b2c99d9230b0613aac97d92f326339a4c80992cb25f648c2c184e5324f03ecc9180630b06218c42f90a310da64bcc958e55324e64a2c97c85f10da648c2c1859f1cca1a1cc94992d9caa64ae1758e56b25303cc3aa85bcb24f1a1c732822701ba0cf41af83631ca6394413e86e305896496c808e66b2471424731592186360dd2c8fc3dd1cad18de2cb8636b23b0884726591b87b2395a9efc08927bd6466372859110be43b4273801526f16446079834f0a1a138239cc6e121b220d442987390e2a644472f47398e7263b62c38e60a6471b8499198ecb22f0ba472b59119cc2640472e9045322e644472c5917843e085c732863b1c95644673099011cba644472582150432645672499138c0a3992c88c63b1cca0874724990f87b6395ac86ce4d020208448158e58a647000c0069322b217022c2c09148b213181472459079c92641695590aab207116472c59018ea60d1436f850b0b0613ac431887790ee1cf2c7fce55068a03cc28684e11ca239fe73f98fd85b6395a73fce670dbe39fc72758fb9cc6143c73358a3a6f23972442c3510b0e13f430286db1cca398c10f873d1d22215c44257df8136082299ec721267959de3e489890ed158beb178e390a1a3f7ab17c5010a0e390a918d62f134759dc91886230c3a284a4d0c9a11346184c4d657dd879641ec02981549ddb186c3108cde9dcb1c8c1c498a29d9b310c3098c309ce339c47664edd9dba3b9418d8eec9e333db471181851e313b0e0c2818b031a3b0a56acc3914fe04bc5b14a4dafba5f7a523d6ef07cd26de4db8ad5149a04a45234ad5824a049c56a49b7936e266409789ae8393193c0e458f98f926102c7bc65b0ae53bae7758e711da53bae22c8e711dd563d69578efc9e0f63d478385611cc163d62b1855d1cbd463e076918f2fe563cea0c8d32b1e319cc68a58ef80ae137ac43c0510f1a1e3cc43415b80aa056ac43c48b310d5fce2ae97f2b1db0d3c8a4512b81da148c2de912b00dd1cee1a5873a84ab095434e58eb934e2a940948a64b1d308b431a81dab1cf04640eb58e596d644145e958e38a2e3fa2c70c6ad25e9637e11f907eaa5704bca9554e7a9ce4f02c6ec2d305e9636e32d8204b1b30a4cc1a58d785260fcc1e958d5a5ee634e08f98c8b1a3193c96b57f98f065fe2c67c65f3075633616996f8b19708ec0f558c987e241ea767c1bb1e5d39de73b8eceb18f04949e358c58caa45b2c61c65f269563061c482c0b17f13248e358bd8f921c843b152fb85fa30d280ec72920393ca61f883a724253b4614983329d974bec7654e7b9cf63ca40f38ed0b1770ba436958b99c9e1afc72d58b785a61bdcc5ac78507c962ce2ea8646a3fb1c948fe58b185a60e2439182ef05e20fe496c833a835b04dc0b681aca7d7195c26793eb24754fa619c833b27d2452ac57c4c30af962b6c55830b2c5562ae01681d52c254d6e39384d526b562a619c80f90155629e35982ab247562962118788b1470abc19a4121874204841e0589d9aba62746fd510f946616bc507488ba21e222ac48d8911725610e3c5878f0f222ef4c218cfab11b143428c988cb1430a4c17b589f8f521ebc3b6588db11a37d2c4ec50d1be9) (ReplayFast.packedGroup 6 0x85c0668087016e040c00885911012070442381e106ee115c22c8e4d236e395a1bbc0ef06ee399a2c9c1131c9616f42708e5106c239641ad8e530822396454d8e4d08b203bc41c82dd1c9d138607782170226392c04384e11cca164c4088e07328203bc9da993e9023085c84b93231ccd1386331805f01de085c2de81131c96021c05b8809108e428c2708e591022381c54d8e4d11da1d447334811842e017c0898e4b010e02dc86e86051cba64ecc8c44e186ba394c13e93791021085e2de80cd0226392c05b8021016a086410682171cca393472c902b15360d847348e071ca2181472e993b09c12246c9184e11c0d16f62de8859b21e3962429c1c50b12208631285591cbd16f60898e4b022a2084859842d004e16f473c8e52908b15642a9864d0c81208639e81131c96085cc8f8e5100be021c05b9943018d20463028e5c90031614730473d8aee3982376ce651cc63a447304663822a044c2c985911cca411c72e45bd884e0c5a2dcc6ef0f1102de05b88851caa0d0cca444e78842392a1a6c169206e070a1a3c3950e95045e3768788816f02dc19e81030052006c0108027002239441a7834d06820d1c7348e591caa394c73084e71302455c7268e070b72103cb0684211c960c44a0d91471c9e1eec3a580351cca1a2c2de81170bba39242ac81811cbe4474ba88c0a8b7b1b6c06280b71ac21e243758e5d1cce14348f68f331cbe156c9b745b99ca20cf41a390d51ca5139e72883471ca60cf40138317069e39a42cc8e5f0b3a3974243859f1cca39841a38e53069a39640628103081e10847258c0b1032217cc9184e68b4b087c1ed8e5889031b841a782c5106a214c39e443587625654ace43518b0e0d4486e422f90f2219472d822f26fa3972117c4ff0d1a15dc1258e650b0a084c2dc855b045e1a5a125c4ff0d1a399cc948587049639a2195c5771cbe3c1c2c085b8849708dc034836706566434125432b9cce01a41958e5900fe40aa195c7550d1a15dc22c88ed108a208c9e89908849708dc1b38e0702020634815990300e508c62ce801106b2455a117c6250cc5082e074818d00dd042673381090922397c2448e5b090239842ba8f070b02398428b857715363934731868d18c616e44368859203e393c1738e550eaa31ac3ea911b0d4904262cd8a9b1c9a5c943028e631c92042472886f11cd2399c1178e610b0e082a117c011067a0d14117420b841e01742bb868d0e9e1484b9585bc82130424730859b15363934008820b067a0d04117d1571ca9082eb9286db0c0a392410780131cb215dc9ef90af1ca620047254109953639343028e49041e5c9436d80c5234d004e408982e8023082c21a8e511cc215dc195909b1c0e2a6c72680111cca08c4119822d1c9239647258109069a021c00990ad0b4a2082009c0111cca08c4724909b1c0e2a6c7498e4c8023426c703832b09fe3984065801102f2020c0258e5b0a2e399a008ce612136381c54d8e4d0d1616142bb84351ca2017c10580111c9208bc1148e591c960d3404380c71046224412540119cc2161484d8e071536393419584ff0aee004c72e84351ca242a41158e59069a004436d926d1cbe022c86350a9a136381c21a8e5121520d04c9650a99c9639842c28577215d426e19590979cc220962928e66865739842bb832b0b0a3994412942f1c0d20967318e610656161473282331cb208c472482271c9a08b408485770d1a060c410c89110410cae730820b104a39341958e59045e08ac1198e49021239947498e6302c2205443c8e909d27060c731432b9cc215dc195801091231164c964011886a394473085770022082c1a690e4802339842bb84351ca2021c05e8e4b045208ac72480111cb120967308577065610d4728820b104a08841128e071c963964043834d229115de07680f121810cae36d80131cba398421a8e511d26381c54d8e4d0aee14a47338e5b1cc61b843468e691122004c72e8e61086a394402f820b0656425c063888310ae21ac2dc855b0d2e189433d86631cc9425e0098e5d092210d4728834d1cb208ac1198ea48657398421a8e5100be082c06b8e5f1e0e12142dc886d10d6216444197bd068e0d047278e531caa0a0419583108aef2a6c72680131cba398421a8e5101b2032c27e926d003e12242498e5f0aea020c04592af02f205c472485771cb208ac1198e4b0c8e39943138c609d273a4c21a909b1ca13a4e73199271cce3a4c00190969123022404580871ca6397c7259427045663e2009ce610b06004c72482291c96021c10584351ca2017c1118e4d01e208bc72c834d018e215c1188e651d22398a009ce61112239340788583086a394402f820b325639641158e4b010e651c00990dd10be648c2754013886a39441a08e551cc22244726858301e2004c8545947886a64d4728592b9cc22244726858301e210d4728834d326a0042448ce610b0610d47288825044208947038e4b1cb203b444850a9b256381a84dc34d1cb2651c84d90a9223d651e112822f1c9a06047244e93886a3944a178e650a4e447c3f687f121863a4c84d8e58a12f649c21a8e5100be082c84b80871c9608a4c835323869e4c8aa17c4351ca2082c1188233044e392472c942f1c9964762929946886b10d49c0511b8f661db221ad927086903be07780eb2183393454d8e06a137))))) (q (q (q (ReplayFast.packedGroup 6 0x92c13e8e510df208648a580dd1ca6004c1ab90d91cb220c485e90b310ae1fb405a805f3172381a13ec2d3049707141178e6900be381c008834f0432452c06e8e5300260d5c86c8e59106242f485988570fda09f472e8591049509f602f8e07230a017c70380b5a23e02d49554219869e017c703857f0e7a092c72e859b0b2a39847328e5f0e9e1494c8584810432087c13e8e4b1cb2394c210830f04ee393a125c5130fb908be02f8e0700220d6473080dd0aee15fc2ce85991cba397c89d8863214647b401a8e4f05b2394402f91eb1c0d042601684890922396c72f85172fe5017ec96805f1cc102e611781d680bf02e473387551536393402f8e49068e042472e824b109221c4731852111f6644a125ca9b1c9a23b442c41098682160c28586e3325221b442f90ed2355017e1a080ef1cce2a6c726820f00be39742c1850b3019017e1a38e6306a22a6c726820f0682017c733875501de018c290912d1cca042403f83770b0e39a4815824b1cb2607443743778682017c3f5435195363934107834100be03bc73380bf1cc614840c1972b32510d1e54d8e4d0d1a398a195c5830a02461a0eace550eaa03bc2ce85951cd2397c0ea827f050e393c7f78e5283ab165472f859b1cca167473480ef000e08c49c0852503a908c610e821f3289075602d808b068a15fca1f9133255e00bc24482848383221473185230b36019c02d80111caa181472492ab03821fc411881d501b908c62bb836106b60d8c72c8e531cd2086c0448350845f103c21941d583aa395c11783dd255508bec9b87ed07b23964861821b02cd0756867817b806a037c038416586821fc4876830682c764a473341199c92086cc8340139c0e03bc72a835906aa0d4c7348e511ca61b8486c883510ca004c72e85131c15004e70380ef1caa0d5472883591cd21b841a98e5321b220c442b90b306ae396400980b5800e00443028e651792235c417840f0c4a0462009ce49255603bc72a83551ca20d5c72c83591cd21b8405a80128233077c72541158022019cbdd8e530fda220406e914306c6395473487510b1a1cea05bc2132589003ec8d8e50800f00a40038e5d02ca392c007857f0b1e16247328e5f0c761562007ce610e7a046472880071cba045472480b7001e39341078216801f001c72e81191ca2648c01081631cd2003c73297851caa2a6c70399352859058e73080071cba046472886e50e7a045472480b702d2083c7268a9b1121046608c835b1ca6022405b83551caa03bc08a8e4900ba0d8472c821b21ba432408181d51c9a42b40b1817b05c6381a0eaca9b1c0e04641aa8e5501de045472483611cb2086c1ad8e53011202dc08192ab2159046608a8e49016e040c39e81191cd207543f1821b3291046673081191c0e001c73f8e5c8233001c9658e5c801f08bc728800f022a392410e81651c9602dc081873d0fc6022472984212219003e007811502ca392c08c83e6801f001c72e8103022a3924bdc881510ca08bc728821d016e0b7c1188e5509ca03bc00787e284630b8c73385131c0d08be39e822e83ab05947258029004e02240458e5303aa397a117c1151c9208740038e5d016e085ec9a816883ab166418b81d50ab105a68fa909f09d905960d9811507665c7a05cc87b1ca101be01b8577231e16ec72f855b12c5001e08a8e49016e040c003857f0b3616547328e5f1cc2087404585770fc5001e7308029000e13f436d81151c9202dc2bb81691cca398c0848e07042e059495585231caa204c81a80b921461fcc728886100dd042654d81090306393210bce63022a059481a92ab0a461fcc0e041698aee00a400384fd0db6176408a8e49016e040c6b0821d0b0a1f8c04391271c96394408c85b8800f045427f8169206a1fcc1178e07000e394405c8e5525560706077911e8173004410b8355228663b40e04007845e381c0b490350fe6204c85184ff016e0c1c0038e550172085a117c169102a21c427f8a9b0a5239347308e5b1cc61a34195822f1caa085c1189930800f13fc05b800700e10c1ebd88007800e0b0a0b4c1151c9205a41078e4d1536381c0b2c1151c92040c955816482d30454724810302d1085e08a8e4900ba02dc081821706ae0d4c72c8e530436022489e873d21b9085e08a8e49016e040c010801101ba455c06f80ff1cc2381c7268181041e0584856903500061fcc412806e838b221472841c19cd21bc41a34115816e040c01481131c96021c2de8217022a39a41ac836506be0d8c72a8e591ca63944077841100be070472e86051cca3a9472f8c0b0b1642da0e0c5bd022a39a41b18e5106be394c13e80b7038264d416241c18b7a045473483631ca2017c0898e4b06ca39641af8e5308220d6472a80ef042e036c04380b7020600a441690ed102e214c86e4115838a20b42de81c11caa0d5472883531ca609f4c5185bd038239540898357022a1cb482387c4838b044c72585bd038239541ab8e5906a6394c20883551ca209f410b80db016e040c01490e3102e0c1c0e28715104107064088e5d09c239442c98e0700b6044c72585bd06c239641ad8e5301de085c06d80cd010e02dc081802900220b4433184fd101243740e0816d09fe211c3f881e11cc6447c1bb818d08ae09ac726481189c239442c98e0700b6044c72585bd06c239641ad8e5301de) (q (ReplayFast.packedGroup 6 0x4661ce829d2e720bf493481e70785045626193c281df13242fc87832755030e39386d68183023408040b9893a0a4c959406f857605441e8406d8e525bea02fc585043e220a009c3652525003e2b695b48017002c7d7831f1f39002e190831d1f2d00263d68208800f4adc56594171949001600581c51cae001c0048e4900be381c0078e4d0302001406f80131c9e44743f690c30182059a009c00706820b9472a400f800a03fc005ce55000e0d0c72c8341001d001e003800b1ca2030c0048e49000a037c02f99051c0d002e06180091c92001406f805f1c0e63f4727800b254a39340c093828017002c72e805f1c0e16140e0400b8b063982003c0071ca2646c005401187520f42003c0071c9e09dc8c580071c9e017c70380350012392400280df00da01c40c08e4d104a4a92003c0130022395400580091c92001402f8e07017203bc10e820f1cca393495281150fee21c40038e5d32221eec7344007800a0024724820f1c9a4a9410e8e65042a392c064805f1c0e001c6b085ff0232058472d806f0eaa399a0b0c057091241da08cc005001239241078e4d254a017c4128e06822b00140048e49041e393495280df00be381c412911e81df004472a80091c92017c9f08e0681730024724800501be017c70380bb215500460048e49000a037c02f8e0701fe4eec726400b8012392472c821b000a037c064805f1c0e001c0778e51022a0224045800b1ca6397c14380111cb65f1c72780b9254a39340c091728173002c00180091c9202e43f690c3127102e602f8e07000a037c41280708023045400580030012392410d800501be017c70380111caa03fc7308e4d0a3206044064011822a021c725808b1cbe0224729800b0012392410d800500be381c003801102324a94726818108b20584123881303c2214405c4119800a037c02f8e070a3204643fa87f7108e21c473387550b760dd42ad8319121d046602f827d1c0d04560048e490436001406f805f1c0e016c44187ed1cc2045413e8e5a822b0024724821b00be381c00280df0192001c6b08e5707aa04547278035104a44ca08ac27f252103be0048e491cb2086c00280df00be381c891801380be381c9558009800a017c703800901fe3934c8b9943002642f400280091cc2037c02f8e071ac2647c7288387229a03bc72983af022a0d3c734905b0f1264f43018e5c822b647c7288013217a45347298005001203bcca180ff1c9a037c02f8e0700b647041618e4f001a0b9444188f7041a139a077d91f1ca2004c85e914d1ca621cc002800901fe393473080df00be381c1878e4f23825054ca180c1069e396473487bb1cca0056345866480271fb4002800901fe393473080df00be381c731852328fd0026731805f1c0e00242938e668013002472e86051cca398c02f8e071caa647c728816510da39842c2868702c5002672a991f1ca20d0400487ed10b642f4c7d9935058a0054274400980be381c72a991f1ca2001406f80c9000e35840048e650c02398c288817b00e2393c01b823105064a4472d40098682017c70380050b1e004c1098e4d254a648c10c83070012472c41a4013800a037c10b4005822a397407780050b3607547324005849639640778119022a3974034805f1c0e00440028e49043a3994815822f1cd100167308119022a39740028e510026017c70386051cc63994291868702ca21b40b1424b81de04541258e5c81df398408c8013000a39441a0805f1c0e03bc1638e5b006e146413e91330fda00348c442c785a2394c7308119022a39740348013000a39441a0805f1c0e03bc02d801109120b1c86e808b1cbe165494b80dd1cb20d7c7348877000a3944ca088aa858f0b447298e61022a3974034801300220b1c19e84fd252e037472c835f10ed0cf600980051ca20d04077805f1c0e016c08c81151cba165472f808b101621e42cd86ec85a3046400980051ca203bc85242c780be381c00980051ca213fc0b2427d806e1464c97424b8436087cc8a423187ae395a117c7391ccd046673088011cca004c0028e51068203bc02f8e07045e046472c81151cba01a42c3902b1cd108be08a8e5d0c0a200473241159cc2004c0028e510682017c70380ef0a1a160cc9a87dc821318d40ec400580260d9c02f8e07000a0d8c7348e61021263fc72e4109821200141b18e69002639841b08e5906b6394c19e80ef00be381c7338525045e0b44727926d0229042600283631cd2004c73087530b0e0d6c729808906c2396419e806701de017c70384ff045e393c13f99251cba399c08481c183823992084c05f1c0e016c003821f323a220c017886b021108be044805b006a0c6c13c80710fda1fd441b884725120c0c125837308621cc4441411584fe004c02f8e07000a0d6c72983631cd2036c03380071cbe1c5408a91e91cb6015c01684891cba144c36f82d1193500160028e6083ab08bc72b400580ce004c1b3805f1c0e0044733852501ba075472e99011cd2167c2cc8e651cbe08c4c9c834d0386001443287f70431092e19f9920845f169410e8e488027004c72a42198a1a64ba009ce67038a004c00886e10dc639a472e835922bd004e02f8e070026019c034873d1ca239742898e5705ca393c13b803500e21fb442d90bd058a031427540b5858e00d48534013845e39a402f8e070022) (ReplayFast.packedGroup 6 0x102c5dd4e3f80fa026c0804e318e0e5a3c5d94c0b97721c246059614865721941954e1b828e132c2fc440b88162752709c2d50521382e25c85f49c0f0b3c169874a9ac3574c1d7844d28dd343e0dd862c92b719bc4ad4d018b864b443168cb5823e5aa2658c3f524692a6e5dc81630e122a6a4adc7cb12b5329e16994ac987713dca614c0ba8e22eb25f6c7290f692f26328869a95971e349d1495b8d36256c34e4a9f82c61d5a54dd3991759256e11b8a9b13aa099c5af895b29562eea4adca9f11d2256c554d1bb002645d24adc95b104a2ecc0b19404953719445c786490ca6256c54d95b30aaa2eec412861b02c64d745d94a9b8ca219545338b8f024e08dc54d808d03e12a6e328865502f2055c5338b8f024e19245cd85c30ca62a6c5c04a9f8ca22e3c3248b9b0b86194c5c0865514ce033c13280f70aaa27540ab812715373c1c2f6495b92b624845dd495b8cde1f544ad869a94bf1dacab68bb292c7581c22e495b92b62dc432886530c922e3c5c08b9b0c2e44fa4adc66f0faa256c3d9869a92b71e843ea866f0d3619245cd865514ce19445c7869d12761d8c88880ff17761a74474943913aa095406e859d0a66066c30645778f1e15da4abc7d50ca61a8249cc49d2665059e0b38fe8923f1c9c1c294ce921f04bc0f5467b853a49da0e4c67b039123ee047832891ef1adc18b48d7898a4eaa448d2450ed9221632b85f491030fe41f8815690f703fc1394879873a0f0a43bc6a9261121ce22183d490df204c3e0448f8b9a48f42fa805509b6123c244860b07ae3832156c3a7055921ae21c83af2471218e21e881325cd21862d7875c88c3522c230485b8eba1a3423148598cf23a5a429c72d0ea64c843e24851abba1b0a41cc3832f9120deb578c79094e32c2418c7ab0d491d863b0875f0f6920be12386b920ba00740a9482daf0663e44c448258ce620863a387bc902f1314c1c48158c12181c0ba92b490271f3423d84792f0a1efa408c597225d203603497149017023418e8f8c90130334a9d4139829604e48fc480180aa46b23f8c3c9253d1faec7587eb024e04bc4e947eb942e04945c647e381ee02ba3eec57d0c9a15642ba473b87ee4b52283c5070e751cf6102804d04051cee8a881c28e730b2c84146ed85fa587a372c1112931199613190868cc70fe4167843f2df1180e39188668bff504496b45bd821a07622d2c0f7015701340554007800e4f142d2870d0e0e34c22d2d3c51a721aec9e296be8b2b1f3c93245938e464cf22c8c8bb0da916362d787568aef1f5493742bb82960aea276c4392a12044c87a44ebaf2e561c45d932b2c7913a63eb8723071a1db2273c6d50f0a0f42272c4d12801138e35784e2879f5f2c02997cc828b0e9c1f98145079d13861d383f324710b1e2e6923d2fae17d40a3813709f25bbca0742c389c21e4c2198cff058e0b4cb528c7d0586188cba78628858710cc3c98cff058e138484882c32bde239c67e44e188660b1c4498c3b0f2633fcaf78cfd2d4a31f4386842d08ba08dc3cf8433058e1e4c67f96a518fa0b4c45086170c463354314817307f25f5c0d7908309f201d4b774433858e45d21b0c38705e10d6e386879e86af0e9c1f99082869b0e24391893a867b188c3cf42c78e5a0b1c19e87490e8e1cfc161834d1a020d5c63e843306c21eac3e6835b187510ce4508455088610cc06e4481855e60d21b0c33d0e920b1c39f82c3069a22843a3984101ba0d5c63e8d010e5a0d84219cc3b0eae1d642d6836706de32d4590809f273233f41b983778e520cea1b0d84106ed0d5e19e873f05860b1c1a68d010e8e1d2439683570f761edc341836106ee30ea1eac3a72f960fbc87f847886ef228406e87730ede1c643ac82f906ce49fc5f682fd164254cc23e8479155a098c1f78a1f2f162e521b0cd010ede0d8438b87570eb20dbc59087290e4e32d4b538cfc86e70a4c97c436186b6340215dc2bb00210d5e163833d0e7e0b0c1a68d010e5a4d2c61d83570f821eac1adc75906ce0dbc5909729273233f21abc35706790d363a48747069a19bcbbe91bb08aa0d5c48f8c6f01ba0d6c1a789fa86b7186c3cf435789ee0d46306860707c64ac21a7c2650d390d368e786530ca21cb43ab85ad069a329a19ec2c70f2633fc687977d237633641b2833d0e960d1c640834d8c2e1e7a1a3c0cf23761154337934b0f961a6c34e96850caa05cc135433d8f2619bc3e5945917e246ec22a842d12b61dcc19e9862858f1e4c3b982c705861cfc3a287c90e8633fc4ad8d0f0cde46eca2c842d08aa2fc406e833da59e2c94183c38f05a31c8c3b642c78f261d34384870f058e0b4463e97f519f90b46384830705a20c3e33a845528450c1e9c3895685a31d1c3a4870f0f2e19bc3e580dd26da5df43b8869d04ca03ec58789fb18de4dd454242c799fe320433787cb23764d2c1b2874b0d3613ccb4286550d3a40bc29942c3825a340a125c6832dc5091e014801f02a508c61188127025229a2118caa9024a2e42117c22f153e04945c3422f824e04a452f4219b0f261fa10bc5972579002e0058ea91d1e0c6c74f4215959e04945de420d8f5611e20f3d7650c1d075611681de838b0ebc94a41c19c620704762818b1c3507060c2817f1c2505ee5038a090c26283a0b3d62f0a3238fa0b1cbb30e062ee20b0cf251e31))) (q (ReplayFast.packedGroup 6 0x461e107919ca30b0444a1051838d4a089c34d51798f561134ae696b90f7d459603d82650201455e60f8a8f047e323a8aac331213a0f928a9c08722f102de2c080f1016e460a20fc22b083e639a890c0eb224247a28a8c55d0e2d452e37f9352a2931e3c8d85077a0ee409a8a1c6170c262bfa7eac29d10093e9e7ea97c31f4d44fe11889ab025e275a7fbc587287d3ef67fb87511f7944f659c8b3d0dfa2cda45ac7cd11690fbe9a5844307de204a823c727208e4edc99551318af244c42b94ccd8b32333289dc66b2845165e0d986452826165c464512d8cbe406a891c4532f3944762e98152a22752a43c1923aa1ff0ecc8b250eda036439629e967ea1c70494c6f50dd87f63b4a86cc22d03b543562e181bb20ea17ac344907ea19f1854308899ea18f173486350cd891239fc27e50c78bea5f5c863983a9da3023476850c981025ff2736c17307f20f9a3f4ce6d219a1fa2863c4892e4943062e6923d2fae39e485fc4890be942de3c98b98a1670894c2050a78d4e429a857ca77024a279a855c243215641ca856c6af018542aebd98690a15308dc8a950a7893a030a537cb432ef629ba852c599225d428e1c49266a13f19c4c2d509b82e64032707c1831c1d411e82386d0a13305d408e50978ee2406a843c2c30f3541deb9293bea0b706ec487504791760af436c5037adde40da821c2a5056200b281dd04d02b540de85f8a46845f08bc508812f139940d681a8a6f138540d609281271685407e2e690249fdf03dc1354fe99fd261d4093812517253fa650e89ad025e27627ecc6210d213ebe08e91f8842b08545224f9da1063e5e3c286f49f0f52fcb624f65894a16ac30885ef0d2a07a42b548f1873a23c276cced902fa3c727afcf651ebe1d447c34f658eaa1d3c7b24f3bb1ce417c0eb4f2b8f0a0eccaa04f158c365cda710cf3b1e563cdc78a888f1c413cce696861519f528265048c630c2a27da504c6110c322822792c4a9233d29be7928a6f02522672792c12f024a277278cc5d50cf23fcc9124ec5b03217ea75ad2630baa5f5c305810b14bd3aa6696903b159d3a964cf8a7704862a1a74fc29310093a5e9b7863e9d272b045d78ced29b634e25f4c66923ad24362ea8679300224348ee94d50c1d2d265a48be917ee29cca748c049d231e043c394069d1f52f45604e7f8d024a9a73cc137028e00b2276c3b309d9199620386649cd3083c8894bad8b0e45522c4c027175915162c485449ccf1494c994e658e525152301c7d70c0510ce34284329cc71ca49d34e618de24f5a61bc657186d397e0cb90429cab0fd49024e53b0ca487271ec38d300938d6018982a820f078c08348258f962092486c64b121916960fd85a49c630214c0d4e278b9a60c2114c2292131113e227979297770a04ba04bb98baa5baa1bec72306f92ece2c396bc81cb03949424bad80365c6a039c18d00e52e9600d8eb4973705fc7134b8f8f225c8a5b8c6530d4928963e48a2496bf1c9ca7c4b4d87625672249c489092617ea54dc0f727fd299e029907694bf054c0ab80552b0907e6028848b0ada136a084c22d021a07e4084446b88d61ed2288c63b2061059e0b3962f0a2214242818e3682cf059c52f851d0a2a38f252fcfd90a4638d20b3c1671fb527560a6813b23f126363cd876f0ee61b041e0849d023e17e24adc613081523a637f8c9a8817170c9d892790c55058e47489211776058c5dc898d3066102c38f8bad0e1a1bfc5b88bb309ee1dac39f86832a6259c2205c163177224845dd895b174a5a3c5d987930816492c5c7440b881627544c68163177224845dd88e92d1e38c45d98b710dfe2eb4077813709d5102e4908bbb12b62e94310840b129e256c5d28921177618840b18a5f177126364908bbb12b62e944c695a316e126364908bbb12b62e9454d898d085a24845dd895b174a46bc2e68e5d17362d7c5338ebd13aa48bc226865f169a06ec6878c0b8ef2105a5afc9211776256c5d290711d7a27524c6c163177224845dd9091280a2eca205c98d175a058c5dc892117762d7c5b8840b0dfe2ecc5c0c73f2d49102e20589211ca92d7e4c68bad081624841ad8bba95bb18ac29b98f6931b102c0b18bb915ba5e645d9440b88162d7c4ad8ba5047e299c12189d512422eec309898c95bb2484ab68bba82c7058c4908bbb12b62e947298a9ba93e2e3a39bc36b0e6e1d620b1c95b174a1d344908bbb18162e042d78709175a2a6c56e816308162d7c6578e5b8e5a57ba729c78f0e9a24845dd88e91ca6058cb0a8709175a1abc26495bd05520ae480296030f11394e4ad8ba508162d7c2e68e5313aa41c4533823f1cb62e042d786930cbe48ba72ec6790c965094a6a890c9cb724845dd895b174a46bc5b88e598c3a4582729c9211776256c75e8ba492eb193c4ba4e4d8e464742724d01d01a52a7e1fa886e8817256c5d28e4d1772394c7248b7108162e3c8d78b810b5e41945dd862113aa224c54f8e5789ee5f5a54fc72d153e2ee2205ce5312b62e9430986150815394e7268e5320ca2eec72b8c0b9816058a72bd0651cab1e7c5dd486f8f9a21ba729cb8112b62e947268bb91ca316bcc61868e9c9f0e4c9334e4d9c9a2eb4928874311d220b43eb8e4d175a0e5c9334e4d8f422eec449873f2b49392e3c693069a2b19f468a4e4992b62e9430e861f0817) (q (ReplayFast.packedGroup 6 0x3b5c25184b10dd2319c38492f90526286461a875728d22be417c82ff016e0d9c199808d090207b45b28a8116c20d9463141bd802a150476b84b109461c2448b8913037a06fc407872d22ea527cb56480f8e1230d43ab946906020bfc07987de8fcb1aac456877b0e5a104c61a40158b863b5c25884a30e12245c48990a123f647dc31587310e660c040de81bf082224ac3f2837110ae1d7400a845e8dd31aac384872f0f264c5c374961f074a0e8c407914c922b00641f748cd919a31bc5e7891d18ee31e448c8c7318f614f448a8c1321421cb463c8c7318f61c246378c770a7a52348ba966718e216bc7f849158e1214f476b91fb21421284257830105fe1cb439889151256402431787790cbe24bea458416925706f40df87de922b16cc1b8875c919b2454495892f119a32146508ca51c831aac29e85c3095617a49a9900923f61e5c89448cd922a24ac49784ab119a321c76b8c82919b2454495892f0956233469a853d1c824282466c4ab26a623346514e418e9e1592497cc951932325c63f853d0b86402480d81b30376197c54483651912184ca3996a12406047c11b808d04010d9600c87cb251e2094a11836526d924ae5ec8bd517b62f74384967c92371cb44584915922a12ac48d8ca1194a452c64e491b8956512c64d8ed7193d245663f8c95192e324c29e932e919b4d0c98448b1a2ea5c42456d40b22ea318a454d4d32d9d228e3c396ce80230a4c08f801091431cfc46e489f98f657fc64c489d938e0a744ff489b94b20a745444897889a55f244ad56315fd1b1ec3b8c7a8aef19ac947457180325aca23ac76b17ad11c62218eda88df0be4192446b8cf21822204c019119a48cc18585da87ff1f043de817f885a1cb420a87770e310586ba3820881a327e463a957d179d032622b817908c608ec7529025150501a6390827480cf12f444240658b4a07ec0a981570222423a031c0eb22e5009600c814b2e150086013830b2e8d00662bb801908124b1200cc019273a15dc983802500420ffc0ac40258aee05fc924838501a20324010801900ca0094056974d23d20822012c02500ca6174031857702fe492432d88270ae211c2012c06700ca018c24e857724920e141c99307272e22c445688971136009436388a2804b4e749838065272e227c031802502fe49242bb83850192006426280ad2e9a22a2033d7cd0aed01962bb924900ce0194237932080c7586c012cf790aee05fc0128261256d00962bb83f5125e49242bb8393260e0d9c01288ad113a4e84ae440259c8249242bb8393114205fc01286590f1e019c031892b00d211a42358f23272e16bc0a78915272a0bca034c06700ca0faa012c92f02fe49242bb930700d201940318f79112a22840128161038211a423a811f279e4a049e6816725ee246a012d307112a24bc4d192490aee0e4c7bc817f00d2018c44e93a102ce37e49e680252562196c2358fd6912b4c1cb16817f1ef215dc1309307004200649cb938b02b105fe2bb817f07ff0ffc9c5417f8032008498381530aee05fc45883f500ca018c0e0417fa73a05fc983889f112a4aa20bfd39d249215dc00c8021260e054c0328063112a0704991846f02fd4c8e2bb806500c607042378e1ca64311a41f5525d84ce11ea924c06700c63de417a51958fae499a870c72122913de61fa85769eb31f648704e4b8f1e25fe328916c82ff3b0c707817e929b192c92e49438faa392a481d0bd0fda5ec22bbc06900ce01949fc85771205249e32a89429207018c0348e410a66249a0bfc06500c63b0c70c817f1c2115de03480630a6615dc490892e8aef1e4c750857728fa25322bbd39f0f261e74983962d1206186c2bb901f232915de9d991950aee240e9838e4101a2032403480671142240c13986211eb23de43718f88929b4c1c720806900c622b4495897f0a621324924894ca60f0fe496252db8e5e058a96ac49d2b094b2e0538376a57b1f2c3df48a980d2019c03288b128064af43ce879311520facbd49822a563019c03292b0a58b01a403380652856182a954d2a925ee19bc45052bd80d2019c032942b0c1d4ade0328063256e06bcb1652b780ca018c0b052b58e464b6a958c42d07d54abe3978756a5570974b7352a780aa589a952cc910e1634b294ad78310dd422e203908aa52732549678b00a5130d747484be197c22f342d78bda97c316ac2da8be088031004942c14920f5046e08d9658a4f31cbc8a8d1510ead49be3c695f9288949963c796f50be2299a922c3b31cd9487622a98f8905b20b4bc197a4a40b00a401098c91d7260d2765cd1d05fa2fda0f4c1e91d953f063a787551f8139ee88683349a6b34d469b94af1a8107a673d81e903c639aa8fad1432e0947b6696947519c947a632791e8a3d7023c00251e98402034c0ef51d786363a1a8e5d1c5247a4ee43d993c109b5471626e84d90e4a4f02377c52900961bbc041804b0a520b2c24482d3238a1764b92922e9fdb33fc9d88ce08ddf1224294804b1bd6018c06796ef09fa0b5437791a68a0b1414c714e759fc63fb42808ff48d1702140458e74816f1a2c05b51c18c164efc3c391a6a36f1e743b8862d28820b0a8d8d0050bf546ae255856aa34f596cbb5519d9cf217e28c7c7cb2f39176e2ee85daa317458c2eb947a8bb7176c0164faf8f063eba8c4c72904e9) (ReplayFast.packedGroup 6 0x1a4432f94fd0ed63202646c3a5094760cc91885c30e421f249de8a9f152206ec31684a30cbe1cfcb7e4a9fb06648c42e18613150e343c32f876b2df90e962e187c90e424ef454f8c21152232440dd93b1093a18c41d291fe953f1f2439093bd153e29dc0dd9075160f197c3b594fd18352a7e2e193b1093a53f439087c9277a2a7c0dd8d0f0c62197c29b876b0aea531c6454a9f8f922a2c39f9549212125763908c991912184c2408b6d29d22574544811f0cb6029c1c48207066e28660d982f922052826219879c93ef27dca2b8a9120061e7c35f85e893ef170c5ba8a591a1e197ca7e876b16dd233600a804117aa2f744668bbe9237005c00a49198c364dd2466cbd1002e5c445e9885b16c22d0242dc7210f924ef4536823f08eb1a4432f94fd08e9204e52c8a87219e4bb44cf404192420102373c29d10a106fe83c89da808306fc0208c7918e631ec48a8b670e1239549698afa808306fc02080070dbb110c9a583f5316e181465345b78032110c54f44b197aa1c245ed4041837e0104258891516ea39545849553194512c600c81bf008224542588c8516e6110c9a5881307ee525450144b18f9a110c449872d0eb20d9c9b3847907ee0f4691888e687472bf45b483a3150906f6b8888e6808306fc00a8c7f17aa326464b85c3124a248c64a81bd0ede4d2c449866f0cbe1cb464490750c561d5c3ac87190c2651cc2db85430a820cfc18093b1008224aa1d1c791203906fe00a81bf18f2304c6398c7b0e1231dc97c829307462bec985983516cd0e8e63d870918ee4be4149872909022d9c4738ea128c631d404c82d322ee31c4918885b07f2420c1b396f925120cd20e1c0750de506fe00a83a3037e31fc6428c87182a320c38488b126a64be45b4849d0526070c57e836f05fa0c948fd83a5811a14dc2ba41c3874e1e44394917707a24bfc63e41bf874600542e181bf074a34d400387e50d56070c65282d309622c241b782fd2e621c6414986bf053a1cb42f68b751f2e047c1e844b185a6170c2408f8709623e5c48d8c912d322cbc50244b180321d1c3a488050d7e17b408f81290d8e49ec1268a048387006400386ab0e120b4c2588f87074e0fc424083e5160e10b417e84190e3206ec39681c31d1d12c62e1839d16c21dec0968c8e874b00541d181bf0ab623344968ca51842328c9a992f909620a4c1d286dd0f561ca43df8b09085a4c3c1b782fd2f1e106439887330b960c9236ecca519464be41498c21074a4d4c24e86dd12322dd4373891d8bce0f0248dc0190f96209494787bf0cbe19d42298d0f1d7e2a42373c5c30dce17aa48cc5c3094661441d387cb023e0f2c64892f307e62812489c729014e0ce2466c015074606fc4668913183d245ea4d87589227239c00b9630919b23343cd879f025a51d2466c3a3002a06fc2e188b1119a1eac39489130e5a1efc3de842d0cbe18ac39688e7122e1c549a08414922f45d4a3c4913a61e2b4c58298d925f1233645888cd1226239c8ba8f5c92270e9c473861322ea323491892f907e65a52466c8b10e5a4c3c3ac8367119a058cb948ad2916322c4474c9290f352336396875906ce1e4447388cd25f230d414982f9221245dc8fa48cd89022c12458d4630bce239a456c65f1a1d06fe2e18c99192e306464a880f000e0b4c42b81bf1f2e17ac08f886516da2c2c59789fe90cb12041f883d316020a4c8c0485780320b4c3a3874902fe2db41ce8b0b100a4ae41e089ff05262a2408f83f9049a0bbc179927b01fa0e620bfc2d3192a0e9c24083f116020f9417e817e901f326442b930f101e1ca4580485799321cb40df879e901f06f498787590ede2c041b3871905f2120419a8e9f16d90e8e00a8bd517b62f745df8bd90e12203c3948ae307464c3a407c709177e203c1d1c72d0745203e97c8293186a4c3c3ac82f929fe2b8a3f2cc1f0e123082374d63111cd1b9e149811f30a22dd414e86c7119e2c2236ec5c307360e745ba84a30f9646fc1e88c9107e6047c9798a0489471ef49de865f1a1e2a421d2c72d261e1d64584836725960ddc548808d090206ec90a8b74874722c447341bda816322400bc653239d005600b87a10029005e00a81bd18be006463085c318ca2f3400b873f0ed6424432f842d046631a43558d0f15020e8c3b98415259e0be457c845330661c8c8a396df01b90e8e00c877b073a2d9416981c3b19204e437a401798da170c63289171226319c35486ff0f2631a497c9353262e22b43f2804309460e941d1872d002e18c437388650385104e85c833686cb3a8463a41bd802a06f463f8c6f190e551464193530dfe3204b4f964518f906f60de801506ca104c63b8c7b0a7a1aac38e82fd15f63a84391968f18e9104e209876b0cbe170c80d876b0cbe328c4ad969f1919104e2e186e9101e328c64f86ab0a7a1c74850900908261b743bd480f9c8223a2374c4ab26a64cd464d43ef8a7a42821b2c1bd002a31cc64c85c3192a14f4804901b0cbe1dac64987930d5a44a44af41bfa45645d464441bd97aa2f745e88bcf09562f6429e93b11236428200ac921003223346308c6d179a31ac6348c5f18ca170c00a8c110f9a02dc0dd8a8108860fbc39d91bb16ca27dc50492ec816f630c83a40158e1200540de80b70e5a1c544568773083502de2e181bd20ea197c00a8913122e)))) (q (q (ReplayFast.packedGroup 6 0x22c638488e7116248c47ae8af9889a138242bc95d10ad0aee00a963b0576196c32a8bcf0576196c32a8af9179a0aec32d8af9002a58ec47388372762321215dca9f17c20aec374cc1f0dd2308215dcbe1153e005457d8b61194a0aec605d23109470ebc2268e6c85770054b1d8c870b86128c15d8b7496c32f8454f8bcd17c22a7c00a8afb2c76239c6478c8518162d845b94c0b802a0aeeb27879107520aec8d6925897c32a7c00a8afb2c76257463f85c3002a4ec42f5849d023e32340694afb953e0054b1d8af915f62f3e6528c6d113e324464388870a7a328a57dcafb179b51d43848bcd11623d725e6c14124612bee00a963b11ce31ac6478c8512362d840038b73089a59ba57cc0152c76319463f85c31982325254fc7cb1143593400a485b88065cca42bcc971832322454495bb18c9128e2f4849d119e54e458443a587f2358209cc3df0c1d010633598032db6190a00ac1390f420054020864d1e32005409c85d50cf25c0c3b5819da4da181a020c01902721f240208015074a31cc63d84a310b631dc33c983311ba60a43b5872d072e31d478c8c350dfe1ecc17e819c894731ec609885b150609d4638823f10ae128a42dc7c918ee237442d9702874b0e9409c87c90082005454f8af915f6175433c88dd0ed61cb43a28f190f661ec4a0388a107120cd497e950101963cec30394d50c8d22863b588a1179a4bec6514bcd90ae53f469a4a8189565ab4a208a8095f71f2460c8c89151208fc33c87c1085a3c6422f87b32a152be654f80150c923c6254fc015125f175433c94dd2e05233600c921e91432c2457c8b05160612ac8a54139924204e220cd519083105fe87486428273010400a813902fe228446686790c9a24bc54f8add8e5240f2497c64d0efe18fca46885b1945233661088cd0cf2324442b892f153f2c2432685d50c7e328c29b82fd23f524be63d864d0baa489431f8ca3036614dc35587170e5a1f1421684170ef217a424e842d119e41bc548492983664892466c66b1842508c21684ad2efd228600a86790082228400a817f0c9a04e446687730baa489431f8ca1036614dc850872d125d2336450817f002a31e4466924b191d216e396885a914324a400a8857114127de396948a92af0dbc2408afe925300540bf88cd8c9a473a450c8e70271216e29b90a082ff0e9409c801502fe31e463d870904ea215c3cf417f827205fc407885b194a219641b94752c85216e00a885b18da227c64888870b5e14dcb818a9110ae4f8a42dc8e710af2164918480f982230843f2891b182d05fe13a8014827300540de817f18e6010409c8b6d1932306458589ff192e203c00382d307f2215c7ce413998320054639804110b632244ae80191932325c1d3879128ee324c24083f105a62c041f283e90baa0dbc21691a9192a117c432823f02722a22407c80f1929216e00a817f18e6010464b866b18323264450800710ae4a3a0bfcc9718e6010400a8c6502fe306442d8c8912ba39420bfcc65193205fc5b68b0b10b227fa0bfcc9702fe32244ae85af2d424f8c1218a89028227fa0bfcc970cd62284003817f251d22862bb872d261e06fe2408b00808301045e7801504ea2f4c2028b412d3206fa13ac649239d01065e78bd5002a2f74020827510b62f4c221909117ae1bfc3c9940a90b719ac9a5427597ba2f3c5df88a1179a09d45e9971110b62d04a748a6d06ba558c571427580323454390866b119a15dc4ab9423093a1d1422a91f304e922863e48bcf095623345e9891b0dfe22845eb491b895624a4a0548cd8cd61dac5eb914b17b1010602083a5802a06f633c934a80832f545ed8bdd09622f3c02088b1168101065df8bd517b62f7400a8041037a19ac3e594231cc610b4571978f046e5dfa020cbdd09620054020848115c501065ed836f261e1d743968be10aee2f4a00ac0150f4201021d1d8c31a1d00562db801500821c843e483a318de2f3c6398c7b074a2bec7ea8b67277a2a0c1b2889583761dac848865f085a302c31643a58032005402083a3179e304c1ae8a83074a005cc198c71246231bc0dd87c90e42449404c91ff0f6a023490e914706764bf4149910d100a0d5c5b343a598de06ec1d244a38d22197ca7e876b18e90e9663d956d236e597463a43a380820054466891b074622541d284a32ac2321a251ca9f19222a4486a86c709462dd21d2c3a518fe321c60a8c7d194e2a121d2c5c313ee0e946108a77160e343a1d2cadd19222a4486a86c7074a2dd256ec5c329fa2b7469a865f28822d841d28a589a6b1dac9fd8b0319361cb497d4add950e322cb2e8d0e93ef1f245808a89037641d432f876b19261ef439692df192922561d1891b002a010439087c9277a225463f8c8716d22bf4ab28c7c912b005402087210f924ef446683a3123622547ae91f51faa25769158c88912b257439087c9277a22545ba8fd5161122562e193b1093a53f44fb8b61112927de39087c9277a2dbcb2e8adc92bb1c8464c956d2d1e324a1d1c91b119a010400a895d07460d744fb8c8716d231f4a748a8493ef27dc7ae8a9f19221b1c86a8a9086bb1f241c492cb265a0a0418b913506ba1efa4fbc5c31a6a196c4fb4d358b864ec42f5849d023e27dc646c0a72dca081c29b95de8747257418c87c9077232346438c1518fa0e8c3098ca7847e) (q (ReplayFast.packedGroup 6 0x1964ae995cd03960c2c915923d0b9a05342fa84bd005948ae416844d075e004432c878f247a173424783e7029a17d48bd97c4a43f047c897482d924220b242dc453231d20b637480112456216c90f882d24e64962940c639100949ce7c3839d0cb24e32937c709140618846475259802241c46448c1913fe090c6448c99296a253a90fc01120e200442e6885b0022524c08f921f00221ba442d92590f3e49969328621131a271a932c98d16d5496642d80110cb232648fe8b6ca4934fcc584522b802241c400886590f1e48f42e686070c1204ec0a685f509123c8c5338b4d0512437c3e283db12b5487e5ee910516e947f6ad49462a25f49ecaba92caa0332dd44a38b089dcb1e7c64c4c73a03242743e24af9a0e2004231cc63916e9228617988a105dd256e17982ef0096228607e808290b73124008482d89622f72374d77d002118e614e8b088287196490d814304b61a7c31c82028d8f1184a9b43d1872e1f341e845e3b06620b21e8c38313125742008c5b700210d961c8912e81a32a444738a8e802b19ac9734011924200446098c7301a2005463d836518e23a8463a90912d1e10b4391906f01a62a0a1b2cc7b06ca1dac33a8ee4837f03e40574011914206fc1e88c17184200445a985e329d229da2f1c0d107a200540df8c191842178c57c8c108bc7305c48d86ff2d76306a008c3d1037e58c460c80d10f9200543c8801118221c8472487b50c9a30542e18a7726ea17ac42d89e6802312ac60e86ab00210f4645083d0802317bc00886c487a306fc068801507a2178c7ae86e91922256c57c8a910d8e449495c945320dd006600c9264a36300648d851c1803247028fcc0192529176e00c85da9f5f00647d751a78032469a8cec0192339462e00c918aa3eb006493750c180324302533c01914cd410e00c90429cf3006473c50478032411a81bc019206d3cae00c8f2a9553006455449d580322752437c01910dd218e00c886291230064448515b8032456a163c019058d164600c8590842f006410b46e580321b928f9c01923f147c600c9272902b006440a51e980325fda41cc019107120b600c882ca36f006494851ad80325f1a009c0190025291e00c8a46a2f30064b3b5173803254ca8aec0193159452e00c9716a28f0064c5548bb803222ea403c019100d44be00c915ca2530064be950ed803260a22a3c0190a8d43a600c982ca19f0064b15508180325032815c01930c50dee00c837aa00b0064bc14ff180325e427ebc0192fd5262600c898889d700642754f9d80325cf2126c01904992ee600c8bb89ef30064b964f3b80325cd2156c01905593c8e00c96fe9dcb0064a9a4edb80325c1a76bc0192ddd1ffe00c87fe9d7f0064b064eb98032584a747c0192b25398e00c91fc9ca30064a074e4180324caa660c019257d329e00c9296930300644c04ca18032451a631c01923e5302e00c91f097c3006475c4bcf803240aa1c1c0190705037600c80dc805b0064016495d803240124adc6e9002a227c4ad94f31521256e6488c6d2c76321c2e190ed19451ba64ae80150c263a845b045e387a206fc06887c9002a178c6488b7512b62be4548823f0dd1256e00a889f0bde4ec4363963b190d178e1e8801501a257f4c1981bf0f92178c4ad8bcf15f3006439095fd30661f24724963b0cb61e040e380dd013a4204897857892b700646448b6d29d22c2c97b8a8913fe047c724865b049a1e0410481c72c51178e00a85e3179e58eca7e94df0cbe1134ae99091036641d464045e3991231945b694e9151258ec63f895b0cbe537a1e8c1bf07a2005457c923087a30f4406887c90f2200540df8e490bc63244548823f12c71a4432f89628bc7005406881bf0f221f241e88e490e421ed432685e3179f53f4a6f865f16c25104b5d8a8a96c35aec6454a9f8dfe2a06b478a8a8bc731fca6f865f2baa41d21e8c1bf01a2005426b8a812462257454f8be123ea2d846488c6d15220f4411f808f0bc607c25b0d1f52462184c5438c632d5a023c2019033056a02c47554a9f953e48c2540c1bf01a200545b08bcf0f221f24a6f865f0cf22a0432e93b10bd21ed4641877522f12f861d487910f924ad432e86790baa23743e0878926de191c2108ee4979f00546448a89047e2f364a794de96c306fc00a80d30032034400a83a9038e60cc8a387232bfa037404d979e95f71c8cb4748a18f4203421e8c01507a2216e08f885a901f1954b4e43d1913e17b20dfc0d10f922282068c1bf101e248400a8c7318f60f440bc840f1d4211340684a9facda00521e8cc7907a231ea407c1bf002a5b1c40782750749203e609880f150522c60929462901f0aec4fc41bf924206fa374c69109c3197ca2c4461825e049c4e342bb84765e220dfca9f037e1ba40df880f05762a7c00a84e1194a3244605846090af113491c4461952208fc9f186910cbe118442b8b750d8e243c96881b3190e2196326922490af08fc1d493f316121ca4a7b82f9186a328a230c72d0ea61182270c2bb153e005442b8a8f191e53a45b9844d2ba613840d98a03024e632a42bc1bf153e22c400a41bf9832326415d8a89153e3224a748b6d047e325c9f981be901f2a7c15d8857101e0aec54f8857002a21946528c6d113e2a4464885af27c64ccc9188b0915f653cc7ae4afb8752100c938486590ca) (ReplayFast.packedGroup 6 0x1274500c11f2499258e39187c910ce258c75089fb0e461f24726889d100a4414149811f07121bcc9dc94e493f72f4c5eb897fa63a41ba4b1c7c91c9a1c8c54f934505263a84c588a8a919300443c7806f0e4625fa44ecb69112a2dba416c41907462db45ea839d002220b45808af915121ba46449543100a0f04190811f23fe498c0dd8c7e905b2f541ce806f0f9200447268a890dd2322483783c1085a047c84897a5249a4634beb441987460324037801113fe276c41689b30f9239344cf977d083120b64e3889d10090e8e15783a30dd201bc06489e713fe10664fe83f3a0de3a84216909114010e8e06486e901a20abe00883f325090346037801101a2267a064c06f00220abc37483a3105a3084648841901922dd2427c38b03e11066648823b0f1e0ea42e687890d4e106422e842d2bf65e9220cc7c90e46219c8a48c8718da1064651482d87460abc374806f105a305c11e8621179920b637482af00de08ec42782af04761ba40bc806f0f9232244988962883314f438e82f929ed0e8e15783a317ba492415786e907463244610823b03c205e4137806f0f9200442408b09105a60cc5ee81e1190e06ec83f91ff023e023490e83f103b6456c775841887470abc374806f074627ec4648b53182e29de0928621278d27ee1578bd52f1a2db2464c23b109f1f2422e842d1d4242443e08c8b0cbe3f621d1c3a3055e1ba4037884f182e08f43108b070d21213e03787c907460abc374823b08ba10b475090910f82322c32f862121090e8e15781e102f21ba4137806f0f92004460c823b07e248741d1882da1c224321d1cbd503c231fc0ed81bb1e590abe0bc806f0dd20abc1d18a7725622a1c3e490aa8747004403787c91c9a19640bc83a3126248f42e6811f203218847508b6131c90e8e008806f0f9239341d1964f0f92393432c85cd119220b44a38b7529fa213a464caef128e2d4a427c7c91c9a1964416894716d62d0412186910cbe34d2416d0ab15fd0e8e03787c9183242ac64442af8dd205e4037801101a24ac41378ea507e23db2068c7c90f1e19640a792b50f6a034c39088c90b9a17ecc0c92592c6901be008806f2d1201bc25882af105a00441d18ca5151e03445b98a03024a631ca31977d24dd0e8e157806f0022213c06883a3140a2dd409283c51caa18e21d1c7090f361dbc3b886c1093a56144fd83a3183e4b9c32f8ee5abaa18b24fdcb69116227ea60fc709131a2d02608d6870f7d213e157882d00222a4492d977d25621e7a157c2af096201ba3f2d08b23f112c622183f710dd0abe4168a89193203445b6806f13fe0494c639463220a24c4b4584b081a32454037c92100de30643f28c2100224adc068801120da4a5c037c06f01a200443c783af089a17348a7983b2fae47342dc9724848341b4008406f9242034441686e9183e01bc6528c8f14061884427406f905a004406886e9183e30440378241055e49bc9528f8701922812157c5cd24ca28145ba8c910193049483983c128a64492037c0d1075220b400886e91822307c3c782410b9a1e24064800724de4a9411f93f3161201bc157933123e1032635385cd0f1e177c36086c3093a0a4c442924d266205448f880c918da328c93c8c9e81933a840648a00983f3044137925b1d4a4ac47c44c11992e24c477240d1a15e41e485780d1183e30640088c210fca1ba460b8c11256f2d4c4c6c5cd131930460a49263182a4ee49268c11093a221c29e8c1ca15f03445df882d256e2d4c8579104a56f1014068929793ce307c60c801118425df460b862111cd455e2e691f081a324840684c6b92ba17da068c82d002203443748c6b17ba32946488a912a860d9c1b78b0909022dd41ce880507820a4c08f9263190e06ec8ff8957011a1ecc19d4c6ba52e20b406886e900224adc95f8bdb22ae323c6358c85258b192c78c4c6b802206ecc1d89570cbe195c635869323fe157c31752bf8b9a1c244c6879b0ede1b0424e924d2b0a047c0a48b6b1682637c5b452b7a4b617343cd898d0ede2964361814931ad4a5e41680d10dd22a24644823f192e0044c1d865f12ae195cbdb8c6492af1e3c16390c681a320b4374826f01a2325c6529157191e280c54786211eda1e7c1f8929716e50346374882d002203442e689312562255c5ee8a0504764fcc58484812491255e93785df0f361dbc360849d0bf2561408f92650192276c4fe98df13f50326310895701914ac6548899f0c422a1a498cc99296a3222068c6e9105a3b9406888e72562281411d848112613b965448ee5255232225f4c6510f96173c9318be930054ac64738bdd140a4926bc68b749263239c924492dab9e30d2427cc8f194a41bcc63879f085a2dccb3780068483103c4738931125a2814648823b27c64214837824108c616a410f8343109d4aa6954954281a320b40688a88a5531d549f152978e12631c501529586f20e1c06e529181060bc2811c0cd20453f3e06780d904d53f0e34080dc9d5f0e1445a4ead8cb2498c2fb85d302c13aae7578ead0abe15747554ead9f86158c7564eaf9d5e3f3c2b08fc4a51f5cbc0ef8675284549ce04e934f0ce619d406e900506fe43ea410c681104105860b08206a4b35cbcc2081de905b16dc41648c9829e1964b8188dd0b322322915c49d27e920b6416922b0dd2034a915c82d0022))) (q (q (ReplayFast.packedGroup 6 0x180a1ddc3bb175e17261f885c887770eec44dc3f90c0729dc51c43bbaace10b421c906f18a106de23a8703036e2af4c2783f10e1e2a243818abd309e0fd453d83f9134a298c3109003278e0eec30141b788ea1c0c0db83f10902172444d489da04640820dbc4750e0606dc5d588c707f22272463c857113b29dc51a4857875e215a0dbc4750e1e22741fc81b705a60ebc22683ed089a0ebc0ba81772812519a0dbc795036e2db244ed84f08e9172681982b509021e441d782d307d22e942b891f3239a1bda23ac475158229cc55b8abf0e1e1c0c5448abd09e20b4c2e48a7b113a0e9c1f8848107d2294c8aa876105fa09bc4d282431eb5227655b8a63073a180e53183c1023e5dec4d288b90c42090c8d796a11529172623a8ac10e062af4169870f15120fd4a7d96a50f0662d43dd952288eb11d42e48d1f0e06346a2e4c79508ea001c3018d310f2617243ce86130c4233b451c81492ef5180e3818c010c062eac240889b966a2454ae18c4c8c07441408f81252ef628d223ac2d30dba180c68f8c51047e20b423a8baf0b92325c30e98c70d22633c51c482d874e0fc44bd83e48b93172460146038e1e004436e82d309e220b45fb8c430c062e841d383f109020fa459591550ec23b2c1378a2b04763d6a301c39d0782180c09283f91455180e1ce880507820a4c0928602905b20b4439c3f105a60e9c1f484f1112a0bcc0ba87fe905b1b74416887307f2226c5ad89d10c424aa244dc805220a0a4c08f9363024a27bc11f954329f65a9491e93f306ce1adc3d989bd226a0cd2416c795178a2d2441692a890e721cc44ac4f509e20b4c03c807f1dae0f941f48453237921ce16998dd05e60d9c1499543100a2d6a416c6211cae278227ac4f50e8e52423b0c081028a1ba40b5802c8dd30b2c15382f2828b0ad40a2463999121c3c68f46039a5228aa20cc41919d117265d7839d2f1628e42a1d867078111d65608ced29d22eba20ccbab29d22af21f9c5d723e10f560868154855f101c15743a38faa2dc21c1c0a731b50db639093bc85f70e14c0393a4855f1f6498642418cb6323208cd20d062903461d7822d084d0056a3683ec802301bc3d0806f00221e3c06480d1023200540a1c0d30257418421e934b0256224a068c0d102862a4408c8b0917ba326403787c90022438463682410c72328c04782fd064d090606881191612050c5488c6d011e1ba46488bdd019200442008a05121a08f464381bb03d9050e0a180c881a3032403787c900221e3c068843d02320054090934b11265424095c9ed24fd0056acc843d0f1e19448b6801520c204ac1e890fb200e07642de8ec4825710f43e48675145e1f0c3b0847c82330324274806e81a30344064806f0f921ba40958443269639541ea814305f60904157867916d2046464142afa69619e457e424197a20abc12042fb80de0324221909115162a1437f8793055e4ac43cc424197a6276c310823d08e904ae06880c900de1f2409584432696224c848865f0e5a395412088730376343c3bc862f0836022c17d92e302c6326c14e8b1685f71dd44638b0516060c0497a86ff266a172402186c28483032472a88930e5a050c52592fb1519050e037889308861f24008878f0cb21d84880412b81a20324037844317b242445eb86ff122a2d04aa98e5515c503465ea80c900de03445b686e902562c040a18a89036e090463f82af8f924d2c1fb8d150cfe0e0c894424183765ce464a41b793fe24c4c63414382562c041ce806f0f9200443c786590f6a1c8464a8c6505fa440c94981b3085a4244649879312be1ab429b853d0ef632fc63f412b873a01bc3e480110c061c8c1c68e4d18fe452454481bb22060be420b8e3d066e10b4a8080f708f9034648a80c98192034464c806f0f9211343df872d125a328a072c53d299a5e92064c0d1193201bc00886e901922dd45ee928116ea1f247268c2117ba3244548823f0f921d34aa1880520de0a4c216842f31621efc3e08c9f19461cb432f86a921421c64349841101ca47fa064c0c901a20abc50240d181a2050c06489e718323a8444b8c1a8243393406940d182860324374812101a201bc008812b04820bec75081b716c241bc216909116060a741df839b1cd90bee008806f0482034c7508897151509063e487231c9a219c8a48ea115022d84837842d2122320463397a50e5a0fbc64d41b796d625fc5b7412b93fa06dc069812a836f1f24726812b87e6267a068c14302421ba4064801120da01bc4fe83f301a104863748143019201bc3e48923124a27fc644824116da0e8c58080d3151208fc8378463085a0d0c1b690912f4a04846498c950e5a1f0435687190e2e197c33c831d05f61a4c63f91ff03e216042a181b702561f7a1d1c06f0f9200443918e4d10ce45245448c7f18ca41bc21690912f4a324c64a872d31c1050e03783a3028630645a98bbf073a3a8460d9091085a5a3c3918c1d259e2bba0a1c82d08320e8c008806f1192050c44a8ea113f6226c402829d15fe25fc581489b93f60784962889c912b225444d8805053a41c4525489ba0e2296244aca6d0cb2258a0a1c8c9105a10641d1801100de1f24328814317d2226c7508963113a201414e8afd112a2c0a4b1cb412b562b8a44dca59149629b444d8804919320b420c83a3002201bc4648962950f) (ReplayFast.packedGroup 6 0x4174b8049bd87721fac9e349b98e1a0044037892d0c070fe404087c9243a60ccbfe827122b661848b7896305ee24cc301916692ff3bb44bf499f945625fe3098a1492f712e479149698c921ed222fc6912f66117a4b1c72312c332843b6494f887225a2498c01b015924b6221896900dd07262ea81c88bff173c32585fe924b06ec80449198996246429a49238f1e25748a54919808e17e2464c24d01ba328471f48c38f5a15ca297c9610a5d1126224844b01b911ee0a8847a912b195c44a85f70bea12f473c48958cae17444ae8e7909a217f20dbc659036d215ebd085f6905b1f54a0e8761a2361a6a374c61b0c2e271a332c06f0cc71cfc84884553066456c3b346399c4e136c80f45df94ce17ea238c0572c950f3e11d884e83230bf47ad406f8f2a01bc238800703221bfc38483cf2efa33ca1e7c6ff0e12226c51f96c70c36049c56341918f2a11c4003806f0e121bfc692863907ea198c51f81910c4233cc2e685df158e08f4c6396d12f960f3c153894f1029177e32c97e5247a5644b68419180de1bfc38484710f2a001c31c8663147e0fd469285df0c260644563823d29d25b441d397cd2fba00a408689190d22170c32f8d11288662cc27992c6832311c403786ff0e1234943098795000e18e43318a3f07ea0644b68989b074e5f2cbe692050ae2047c33292d11a21199615382930c9e46dc4b28d3b25ae3a0c0fb857520810646a4a88f11a220644603466387ea05cc04086630cca5ff412987608c731bfc3848d2518ae18e467981ad147e188412186e9158e09bcc638f6d07e25b42374c659247a047c0a793c72da106b62e683f901025f5c838983b035a386cbfe84f309de00b48118cc105960bd231cc7090dfe18e469241278f3a049c9a8460387e205cc04081450c061ba427791c08c73184c38486ff0c7228fcaae98d52da118e6a83977a88e301bc386801129f61e0c16984f7286261a4bb894d123e10d469a5859f11250b5e1fb8470843f558c348869508c6117410f85851f2101d6169889505e501be3ca806f05ae01d400383510c722b023b0c0dd09e641a231cd77d237619bc8ba827519da342ca1c869d068e28e4009c26500250d46b63806e80eb0b5c0378351192e01d431c8a390c462b0416987952efa46ec2218c51047620b4749463985a605cc1fc8b2f07d63e5c3dd97e080eb0b4c16b806f10ae18e45d78ced00ea28e4094910711e2342c4618c0280eb0fe412d807485af01bc9b387030ec2232451a806f05ae313411d87032efa46ec13a8ce9089a341c093907f180123263b0806f0f2a001c44dc17307f20204bfe82652d0a2aa23b0c3510e1e0042338c17523810b5e381806f05ae5b1c55e466db1a62eaa16bc79500de1c3c38182d706a22a244ff82d310ae2db431c9845292a23c463f88c317a918e635a878f0b9a48fc71389d522950d4603784f7237619bc1a842d782e60b5c0038abd07f2020412d81ae85af00440b9916309ee1e0ca3286f70ce219b416b80dd00fa2c3a301c3f901021ba40a28761005a04d4994447b827a00b212bc43908f505ae1d9976880df05ac0378d1f0c721c0c68d82d310ae2e84a7d86030f0a337c5978b0b145501be0b5806f04ae1e441d3814114726324c1a811f17c2053c67691071a162594b814857b19260d416986b517c113d62cf917284af01bc5d7816b0f2a095c00384f514721884aae8ced0cb226e227ac06f02d613d4309907119d913d6037816b20e25deca838cec84af01bc0b582570c26187442b8ced1cae325a12bc06f175e16dc169806f02d6314412b8a390d6a5574676878f0b9a2d343018c9709ea23f479144f5abea331a12bc2d307f201d4b7c908304ae3e5ca18859d002511d63a4874701b9092e1858f9c80df05ac03781410e066324240983517c2069c59a8915146a5a3462641a785a61ad2037c5b700dd01d6169817323d204fc03a81a680df11d4381816b00de30045d5824b146a441408f812927da33a2125c795000e1c0c838977b25fe33a2037c4750e1e05ac169806f09ea226c4648bc516b627bc62794fb09ee5a943c187850e92092c06e892307da1eec307492380fe53ec35b87850f0613dcc34839d09e20b4c0ba91f312460bc48b4838715ea14bc97181b32ee9248e14991b714ce5a4cc1b8c30919305ac387885700de13d416988c9085a115422980dd124641cc4e8492380fe400c149907d05e12326387806f05a653ec27b878507da05d4a6891f2918f0a4c801489b8e1e5f9c03745c993025ff223ac5b708ea1c0c3ca83f90b92001c5d58c4d146a18841218b0b19d246bcb5090408b9305ac1d7870f05a601bc27a95cd2ba6071c27885c890af1e5430989310c422854301c659036e53ea2e4c0d32f82072c82180dd06c301fc1b0447582d61c0cc278bab189a215c51a86210486574c5858ce90cb21734b4885f6836f275491e416b88ea06dc68f86390e06346c1dd85c902d50eee21c83f52acd05ae5d087031a3605ac1fc8a2b07763bb42e684f71d6a182ca3695d287772adcc638a2a82d7310c5d082d309e22adc1d7956707d210b40b58a2b04de08ec0928ed30216397c8ea815282d702040b582f320864ab459541b7836e2b0423a83bb1a621e4c30183f1113648b451c489ba0ce492c6764603836e2b045d7889b08ea06dc5d78ac110ae)) (q (ReplayFast.packedGroup 6 0x29dec19915b24cd1c1e2ef870714e700a44a4c5d92edd1c1e53687b3239e29b42db806f0e4e1c943d987ab0bbe25243ca8a7713da29cc36a92310f065c9c1b48a4b02ee1c1c9e34a7780de1e3400f86b12cb62de42c84a7380de27b45394707823e1c1cb0480d324b11c1e1dc87eb0e0e1c0c3638c7894a7294c3034a7380de1b542ef817306d129b603786d10db21ac44f685df0f065dba529d0df0f79252638f87c9243a60cc67b93ab2b6e456c3c286b111761d94b90817528861eec879481388a61d14bd245df80de1e343579701102617345a681a7924656f40d385de92471304491481380de1e3435797012f320ee43ca82d32bde4e649c286b50e9226f44f687ab0f661c94ade91c50b6e594ca6a979500960144238831114960bcc81095cd24b20fe4b3d922124621e744a48e770ee21c3c4098a8292930ee49e38e771291292e33c91de944713245114a3d947a1c0cb0b4a3d96e61c1c5da44e7856e139a2e9c97f0ba617d2518c95d0be928be0d9973890ff19643929255307204ec43f4a2d8992493caf2897e944740944bf85d38ba2174c4f64a1787ea0e147ac4a15946233943108a1a93ff2e0c0b1853d173927f64fe87030e1e322c64089ff18e927f64fe8c85191e31e44ffc5c30c2617a24fec7071a4a33cc688861d276127b615c82a9005926f69e09587057200b248cc95d123126e62ec81750c1526ae088974290634f043d98830934f1754b67497f8daa1b643c195b092f3133472088bb276e0a44069909c89cf1b5427386b10d6611ea4a4c2311355177e3c686d10f66177a491c6af09aa248a496c61d23d9246673c941e914f0434213487faec21e3436887830bbd21f63ea8e4e90db02041fc82f68f2f0094c64477bafea01ba3b3c4c92be51c461fb844102df05bc1f5466d81aa537a332d501066d117e36c84bf1cc510663598e7886d31ac483b42d1819e0364138421fa0ba5bd2072c4550cea1f02037c0e500de06b690e902b0cde20b20cec38905a10396332806f0f9203940ce81ad0cb231247268121043e346c68e8ba117ee1ab41ce87930ef60f042e09576843f1bfc5d18b2d1faa2fe20d6c06f033a0da43328d1b0f26087c00880e5306606b420c436980de067433286ff19c2087c00880e53066229c0d68cbd04322524ab8421f8e1a4a8a0cec0e500de067410f87c91c9a312432c878f243a60cc2e691c722b6215c25c91911e460b2c178876700fe262210fc21f033a03940379833035a25fcab68665043e01bc674879526f606740729833035a28d4aae866d25ed087e37f819d01ca01bc3329833114e06b41b48219043e33c451e8ccb2aba12ac0b198c9023e17ba10fc6650dfe01bc3e4845f2156285c506821f13a5117e37f90ab2006285c35f964286d301bc072819d306606b433286ff114e24b46198c551852184c4f884ab1d0617bc1498129306a2d720d6c3f90102612c12697fc833b0394037892d0cca00443868707189a067483888a7146a57d4662419d8cca0044386806f0e0e03946748011114e3314ab58d072e0619e42ea819c81cb01bc496866501ca0da422f8d1b0e0e004468e8ab718861e3c90e9833035a46bc4ed8e5d145609bc65d81d919fa155411d95d30a7a3b3c5fb45bb8e5a4d9222fc0e50cca117c55e8707002201bc55f85bb06d224b4c1981ad235e39742aa826f134a2a545578621048627f2301c72d2f49117e38886210f2e039449685bb0c06004411f83690f1e01bc332921d306606b48d789db1cba09bc51a845f141628840ec85550a7a574c837895f1e5e10444f0471181ca24b42dd8603002208fc1b4806f0cca60cc0d691af04de39742aa8f7d2ada439c6974603847e01bc33287070c3a24622ddc0e5125a01bc3328c4d0e0e00446278a7b06d260cc0d691af1cba09bc4f78c27187a1554310823d13f90da61b480e500de199468d8707002224b43c98603083328ac776879c86d301bc1b4870700221e4c49680e50c06492c20c445fa45a28da20cd22d14290da6072892d00de1f24332874d0f2a31344bc8abd26f6106411f8481166a2464388887d10fe21b4348869508be03cc1b485850b76454cabf4919a9ae3314453c72103231f2490e983322b61db2072c92d0cca1bfc386801101ca348c6228ab9114e33844de8a2d04de08ec48c8ba307e20e9c2408b2d111a45540c88bf892331bfc332892d01ca311455c870d002201bc4538ce1137a28b411d81250f1e2ae490e91af13b639740ec8cff2ba641fc5fc48a78dfe19940378d232a562e8c1f88481165a22345fc82fd186a1cb4c5e8cbd043f636474140e5925a27b413789b90e1a004437f866500de60cc8d78e5d0aaa03944d39815152e2ac4562862113f9039633286ff0e1a00448d7806f3066487472e878f13b607642aa89ff047e039410f8621141a28f451189d30a7a0fc47b4421f847e46bcc19921d22b63974ae985550b9a1f247be8f611e621a4432f862712c6246440a8c7317322c9405882a71d1903963a6821f20de18842168a0d147a0394511421f847e22acc6388a7043d27fe38680110dfe01bc496866513e229f4310823d306646bc6148c551cba30fc2aa89fd8a7a3df24f6c9b90e1a00444dec92d035926e633286ff137208644de89ed0f220fc44fdc3a713b65f724f6cb8d13a61fac9a8922c93b7) (ReplayFast.packedGroup 6 0x14047e949e9ae12450c30e8b1493cf27a430d861713cd27a64f4862318252f5e39286d297ab1ca404f9016979b05443bd437986760ce41bc8316918f1e1c4639802977f45ec5d2c05509bd21ce794887287570eac909492d8f2a24b25c8c6170c46286a5bcc5d523e121ce439977d0f220e9cb4d83f105a6420c1f4817517225f72439c87300220fc416983a721062de25c8c3f100492de65a486298c3a188c3144b6182ea15c25a4c06f0f3d2d06037879a965746cc3409004962f0dfc2329554960f10f4608480d9f823ef23f2c2610caa5ba4ba6411b8f661e24b7a811a85230b341484241893a0902201c403010245bc83496d3101a3f5c0138570875b1f343f243ab8f0a0eac1d68e412cc92b1e32f8c3a95832b04381983c84d309a48c780dc85230c2c1484ac1958e1bfc5604b058c9662fa157c385055d2c0e8dd921722e92c065d3861317212bfe264926a835f06c408581ae95f3132467b4aef92ba2bbc0a9802d097246c2577c5f71c1639e2575c4f721d12b8e0e5802c958b2e843098b8a9563074c55886430f0e3a9a558c1d30c891d7e73d82f083a31144014801b219e3ae418481d101b9164e06e91bd30f5093e3e480cb088e093c2c9847d045a1d7c9e548d78e2e1c6429e82fd17811f763e4984113125e92197c71f102e131446b8933065e1ac43ee4a81a1665d22536c45131f1291e6758d1d29d22afa4cfc2190dfe0f3220fd54b17190f36776899e82bb107c115815d079928f61e684cb09723b6a4b7c71f0f1a25ba012ca3d056a0a9c0124a3d87960f4c0a58eda804b009476d83cc945b186c55049ff8c2e1294b2149f3893a540a43fc4cf10fd27c63e490a2823b192408e46658cca0cd24dec72d24a125e607b83368bff17fc93149398e524522463c66b083e508a461c6af2b5d1e762d589388ef71e3c8ab4747a5b20bc23a0ce2d1c5e144c7e446cb885a21ba364c1570009177e2528cc68b2347cc37a44e78e8213ec37c41c585ba0ba41f441a7838a0fb208ec7830cd63a5c2bb40e5897e56b2037c06f01ca04742e681a715021644264924f235e49ac2738a471cba413c08f8163089a1e74353871d307e1c0c57582fd169d1646540806f023a1b240d3c5cd0f1a1abc5a69701034d0476072806f0f1a177c5408591056e0aa451e811d0d9a5c04720411d9502177c03780e50b220adc51e82a90572291c08e878d02ea0f7c0adc02d1176596a08ec06f1502177c0728591056e28f4523845305520ae43c6811d02b61eac3659701234e00b43c384ef0936294c536415b823a01bc54085df01ca164415b8a3d0ef6291c226845302b627cc15984eb0da2176435387470a6e1e7433c8a4b0f5a29b23cec16313fe1c0c5bf853d173104760378a810bbe03942c882b7147a1dec523844d08a60aa40ad89f305661c94ad684eb1e561e0c35386b1023a1d1c536853711851d1e0b1871d2ada60fa2c8c06f1e520394540806f0e8e177c3bd815b13e6164424e879d0f26590c5c647479502177c03786c981ca3ca451e45df80de03943c687950d5e5e6416995ef27325c04a7d86b50e921d1c4de89ed0f561ecc39295bd238a3ca42db85532ca65e54025805108e2292c18882f3073203fcae683f90196488410481df246239dc534870f14b10f8e30083ec81cb01bc0728a2d01ca0ee403785df1502056c3bd89f31562133425d8ed7158a231c364817507c625e457146c9958a1134229806f01ca177c540877b1562133425d8ed70f1a27c457787ab0e4e1b24536909d26fe469a577d0270da527c62ef8a8100de0ee4072815b158a110c3bd845508a610b44f9868101ba01fc54f836708b61e744f887932aba30ca562c06f01ca177c540877b1562133425d8ed7158a1e340ba84eb11761eac3c486010f812b1603780e50bbe2a043bd8ab1099a12ec76b870707da1eac2758ac50f8a3984a214ac580de03942ef8a810ef62ac4262849d0772056c4f9865f0cf22b12571c3b9278e55b43f54ac58f3a1e4cb218cf31fda4c4c6564ab181ca01bc1dc8a8102b6177c4f988c70b23291c558817507b60f8c2c8807905e527ce10c8703142927c64f8870313e5047633c868120621f742b998f722fa63a408e4ab1948e115422986d50db21e0c3d58a6d0d020374554c07f0a692a7e17b83d905e129b63de933f0c1d291e523817509d61eac3e086050a55291e52382b9055243cc3c28f2b1dae56b43d584ef0f82126c529c6792ccd291e36a86d90f0a1eac383415b8f1a0fe40b980812ef606bcb42916f099a12ec523903713020934436815b13fb1b34b80477ba37645d422983470e951a861ca92668bbf1dec072c06f0bbe03942e686a1129313542608ed71c1a5dbc45d470787da0b3c60846a180de039453687b30ba51236525936f11b9039603785df07721e3438389490f9646ec8ba93670cde03948668453089a510ca32974313fa1d2c2cc91d9251e123415489ed236e175c09c448da8ca510c22f8a530c1e1e0c24698490f661a84b1a8fce94a70f6c1f1895a93fb1f2c53b49498e0e127403785df0f1a2a044a482b905521b348d38ed7091227f24a4c49d00de252454f86d30d62294a54fc49d0f5643344fed42513f9294e037848d2e4e27f433c8a4b0f5a294a4a4c4bf1292117a545c2cf2041117e392845e950301bc53ec7c9243a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2054363807f1c7d0bbe1d38a3d027a11ec3ff82cb07ca10b4a7882ee947b173451e85f887a705549628edb07e20e9c70686a707a63b6400880072ae6334c6618ccf183e33421e9c2b70d621acc23d83d29db70fc43e5977d0cde2c0c73f94652886305a5dccbb919a53ade76d8eb731e6232c6a08cd31d0633ea76dcd371a7234cc65f961e9db3332469b8c051586343465f81bb2c8d3b4e18798f122b6459406e4cbf997e34da722ce4514753b263a787169d6f1b1495986a91a7931464fa89c1141e26b4ae38a32978b33bc30a8d2095eb31746298eb718b128c68cc917b0d71180630083db0f8127ee0ed822b045a1f020aac48102a921ce01686e529610556794815487ab5d2c1ea47418f9243822b8c79113f5112e361844a82ab21cc76983f102aa5f945a4806f074e24543c8977d1c1a1a9cc1a8293054e3b2472e89db0d7222348db91cd20f61d0408f86c307ca112c216845d178a314457a43cb827a05443c8802d22f628c20aac873074e0fc40aa801b003e15c20aaced302aa2d241d383f107960a9c149806f0f2200948d391cd0d4e513433786c30799055676983f10f22055483d4ed387e20e9c39c83f116923b4c0a283a700de1e44016917b239a3b643a090829db31e441d383f11da6051401691cd07a61b94ba54ed3874e5fa2765c4531d951d0616e87411d9f14c40084ecb859e0f92528c24314a1398e42a94ef2e0512d62da84b4895b12b434e4a51847629422d8c24304762aea2d0c5b10b4220fa53fce6314fe090c55d4ec98b9a019c23d93b88b7b412476485bc94ff27d47318a7e9d93035c18894ca9d8b328c636853d190d3ade62d952115ed3ad604783249c9b291495689f49a7739344d6417d9a7605f470b4ea585ce1db273ac04b2a9a020a518c151146132fe60282fd166d20de0b080ad0196077a2efc8370bbd245e67c8cbf17d5179637e89168a2b17bc2f285e88a0b0d641cc41ab83564564b3045038a0a563c2818fe10a123f72282ce750a0a3f7c2858fda8a0714542818fea9d1b62a419a4e7b9cf63a346774e9799ba06ec5554e939cf65a049598d3c9d1b12942548cc89cf7129c2548cb29a4b3fec6924e7785ce14d2422c6410c8e1ecca7688449cc708f411d8c4a9c9f1bf45224e4d946608fc4fa4d239a461c3c3868a3888cf119c7114e47a142567c38b4e3f897238fa722cd0d1a424bcc6774e439e6629125dcc4ab19f5153e0e4854f177138fe27785309c77501c1994e39a39a182a075c0eb0a0d177e2ef8cec9c6f337c2528cba9c5f129c2548ca89c5b407c24486389c572cdc3858b3c9c371ac486f4d3b9db2061c0c08ec8911322248cd8d0f9a76343c293851b0a4238da1f9d03f07e600b2705cf0731ea3bea69dcd0f1a76147428a8e449a7738ec2918fe09a6b00a426e4d2f8bea1ecc36b4d0f9a1e34bc28b85191c8d34be721851f1fe934966528c6d0b5e32420bec17d1c3d153e2a780dc9a4729143858a3a8dc3348c37086e31f99348e7d186df1f51347e7c48e4703023c9a687cfe31fbe149471c4cff80aa1372233c4671ed533c62d684a5011e3ada665c0cd01ae09b2663c033006200123a0ce2b27a914363a0850c901b20347fc8fbf0ea63fd2286ce331fa614347e54cbf85fa2c7a65ec5ab19a5119e28c8f6684d31f3441286a52306119c1344c9b86b21d2a64ac7cd104a21bc7f886a4992716d4a5d4c8d8952322e2f487750d8124b6a3a892d18f11f4e33788cc8aef193c56540a991763b5c706404fa7d6133c32b87251f5615f402791b1314e02a4067855920a1067e32987d50746322c8c18fee82ff1f2c261908f0fa60454809819e80830c3c3248c8d0cd615dc0bf85990aa6010401481d6991b113489d4c8b8a925222628ca7b037630f2245c5cf18a2122c32247478e461d1a1a9d2cb12260d4ca034799a6a21e623a3c38905a61d1c19d4c89a7d648ec09b8147117532161499344990712742b54c7f8b5e3ffa63ac64922d911ae2ea846a98cf132436b87830bf1319632781cf2fc530ce9f584cf314e0af48d84241a5a24ec408f824094db184c61944238c9a292a126c367299d0806393983314da57f462b82bd05561e34650824d01ba5cec04d86b12cb60804211833698af3284c2a80dc833f194c3e58b710d3642540cf866b18ae15d2463c8c70f11315e822852c98ab133c4a64c518b9e5c74a0947d38f96194408a87d3211e130c8a485d11792460c35290d1206215d2623c0d317cd280e5c88a029887272c30989ce987f12749e14af3847a2bca61bc6af1c1930b62c481cf2cf530a681894de984f053409d88ba95eb29ec57a95b9184d308e4678f7900d9087e3e48c4682ab087c0aa4a1b984614f46164231a27e08c450d4c1f8b6a4aba1b6c7c906d929663e493d28d8f1a0c7e1446188c21b1c52c4c079012318a5ecd51f17b12f863e48e4c88972f84a6291e318850da6357836881a3112c0684c03817a301a4d5c4ff180517c62f889aa983b193c92b458980521622072c6b101c91a2e043868a883b10749444c1b8ba230da163c78f058d30660189116982f0e9cbee4c13868a3fda227c0d7089d141e01b850690170d9c4054c078176449a601c525311927a64f49704896712cc1514c0192265b34b724be98cbe27da5f0ca7b134a090c55b4bd9a22a2982280cfc71f96) (q (ReplayFast.packedGroup 6 0x2392055c04d01550e962e6919c829317c408d802500de1bc40a4885910620e949358727097613347468ed7221a453c2299480906321640b9872706d2030cb29903b07f21bcc6b091e106f11bc64f885f18be2046c03786f1029305243e946f18de217c403787d28de3046c3ea85f11f361e0c84f86a104d65e8a2f8c6f10236009403785f10e761e7c418879b0f26107c41b8cf3195a338463f8b18906f184c51e8ab890631e6c3c98a6d188917c60b9871f1f3633dc3e487850d62409c26692670ec617c416f93ac8de3046c012806f0de21cec3ca81730f3e3d74496963113d2518c9f9811f21511cee3e58b030cde39fca3246f182e60da47cd45f18f0605cc81390c9311640dc660886c89c702044368a8b05e50b5e1d78e6c8237009416b86f1109a1abcade84e32782611c41880d30be2427464684bb0f1a3b5c08d8e4088ff0fdc12c847e8be31ecc3d584bb0d5e1e3439d914b1dae17c408d963516f220da418c261106126463c18c27306d213637882d707ea2134393926b123e4edc60f8b8f18a9213622183f50de20b5c147884d06fe2642426c3f5246a034c17b884d041a01e436984eb2eaa162408582292cb126463e68c10834f08a40d349318f5613aa378c2d702ba0b5cbfa86f105ae01bc3e98c9310d91bc622182d702ba26dc1c28025136e24c403781bf2a5226441fa81571f3e1bc24dbc7d9220124c63ec83f724b91bc64db8ef885af1e545a486f105ae58049188659238e48f409d8e448de3224c22187cd12621e545a4844311260d449b38e631cf600943788ccb18a20fd442646f187ee5f5c69786f12df139ee91883f71ceb381cb7c4e639126110c3e68931232925262e689489c8b135471fc4c1015134be2e6983b2fae05ccb928369098234ba0cdc3f7033524c61ac839319965a1a0b0c659003605340b047e592621f92709c2610caa4cea665c2d307ea56f4b7c895a992b5d5436a4c938f9a110c449835907265a1a646c3b11c25183e1f9802d0f0e13e43074c55a21a611c9db90d3316931462e6923d10ae091cbb78152983f10fc21c948085db10e4869419b83360bb23f2c2610caa1f947c94c1782e60da20cdc3f708ee066ca56486f888621ba5dfd0712c4a273a5c8c7cd23a12e3e26684bb1f392dbe11b808d00112d8632c80c3184e5c3a57ac67925cd28f60979462945b03f419d4799825e1e62501cba70c3a2dca4f9c9f3203d26865bd861d16c923965b7861d174505c60b888e49117222c8da40ab9d1a02ac066831692ff0054213489f94062e4430d8c78824f186c093488d8fb225a2434c1671d9d1f4e3e9879e901345ec29547ff885a5e923e9d4050431052633781488c035bdc30083ec8f2f2f8c29e8bf48e8b035c22a8c1082931f2c0a4869c8e831cfc61245db945214f450745bd9a1e00422d8d00728da18222bdccc91a1a14f469b45719856316c29e8c408a8b109c08487c08a570a0c8e94487890e21a42a2451585fa1206967931b0e3111ee3108f1a888b1c8c62b44058f9a1114bce44038c36277a1f8ccc31966185450743d593421884516436d8f0a3eba134c2691929013e62a804e86af3484561823f18a50cbe38f87c9144a0cba15acccb08f90a9e67384ab1985009601283a70f220fc416983e92d362d820aac4a90a29052e3858c8c828b01441bc4025880a0554012814506da0ad432d8791074e0504c648f29306a276c08f814b05260a9c73191cf0f2e46dc8d391cd0d4e3914361852b000d0ad66248145804a051439087c907e20ad4794857106ae60d416c876c87a725942bd42b58e8200920a2c3f10f220ad41d38357028a05cc165907b026a1b9471c802c856b0fc479482b50ae108d606e86c708aa08d215ac1551e520e9c01291af2efa60d47068011000e0a4c35386c3158628ec69c82b51a410f2e625861518710ea61b394e082933f3c0a442b79cea0bc215ac61f19250526404874b0f7900961f88025075249c4446402589020fc43d2814907e205543c883a71d963ca4c648c49306a2efc1498eb7056a4874c19802501ba13bc84442b5829260d414982b502aa3124c6483f1074e45543c88f29177e05040a892311f6a11ec65f42b582921e44c628f290fa61caa0a4c3f10f2205241d490332e6649c415382b7056a0f4c2ed91a720961ae48e683d502920fc41d49033054e0f4cb99864b07950f4e1f8814920660a9cb9983a924e216f21d5c2dd07d50576264897e82a339ec44f414989020fc40a887c93066052433c85d50f820574c5992c709322e3a0a4c79102a260cc1f88a7d02920e9c765921d13b603748ad83ab00fe0bdc15a8403182d0eae0a8983302aa1e44202921d22b60fc41d38ecb01ba63240a48a7d177e047c48a83ab1db2004473d83d30b6201ecc50847a8b6309bc9188c510b623dd223dce9300210eae0a881490f2229f41f891750e8a6324c2689db1da6305a0a4c15114fa60cc1f889152efa63240a4984d04de0e9c765921d22b603741d5801100fe04021d5c3a71c1a1a9c48a977d319205240aa8151080a047c6288a7d1db20f4c1d58701199e57d469343d398b23a5461543abaae6330c54e8be331be32e2177c7dd08aa03720a8c3f10f4a05540a88f2931b23ada0a8c1551db624541f885cd07a60eac57a8a3d023e05240a88c510b620e9c76582ef0056) (ReplayFast.packedGroup 6 0x183c27c98228fcb1e1c42b471180625fea0b7c45502dd016605082b100f2132c0a680588de725ec2a346bda11e447408a467b89ba33fcb55446d814e196c93d846d0409028e32d80a326ed16c60e5842a8ac338cc4458eb08a8b019c79144f58b9e19f4bc3447f8f9a10f40e3951325ce13d43df447b870a11fa236c10d2e851016ba1857c8807310c30d8621171105ee3ca8f1502f50f5623d840317cd0eb68828cb512a50e46236967a83bf384c3f281de86a30a74191434f893a23a2147c02903b1066e24e924c824f4664bf640c9990a004e01280ab0236004c5be806f152a032465d94e919561e6ca31879f0f26049430e8cc51416395c00840c9804a046c00980ab16fa2a540379463023e04bc91f8caa815700940648127051e02ac08d806f0026066ca318125069e41bc216811f0f361e7c3b887930c3a3974926923d00221ecc3d687c10f7e197c396858d06a205ccbeb8e570a5234c444881a886a328dc80d8a20869f01bc68e8a2b307621643cd865f212e33f20cdc0130236066a147c1270026046cbbe8ba100de25243cf8c1f0c3a395c5b64235b13260ea0cdc06f156e1e7c3cd86210c3a1e4c4d28a891cae2af2093c12700de004c08d8795046a518c52388b903361e7c3cd8a3d03561dc43c98ce910b213dc66b912d28c908d60378ac50f3d049e03780130236049c3cd876f046a28f43888cea846b1dbc009811b0e222afa093ca63171627fc5b6889b024d066e009811b00de2adca4f8aa2824f2e2c09389d081930094064819b0236004c53d806f189e0a3c11a434785962cba147d83b0cbe216461e90970f3508d65ad88b113dd02ae91f811f01550326012811b0336004c53d8c3116b604bc055c06f28c501ee0558378808311548ad4013804a0324020801300de26340378b7b0f361e7c3c9862116fe0a3c4e44041aefa004e0128013019201bc47483510082518c08f8125025e281c654879f0c3a5dec62f404196ee527c5bd40138192004c037804128c6047c092812f140e0c3c7508cad0de6209442d807b01b9010654c835126a5004e0378a5b16ee058c9aa830f00822d9409389c9237645d433783470b62004c1a7845304690d4652d8a932b96518a064c02500de23a424e8351019211341d791c7249a1eb42a24351872201bc064844d075e066ca3188e909561adc213842503660be41ea81b906a247ec750856103da0eb450d853d047e33521eacaa7186a3a8439696a515490e4603788e9093a1adc3cd8793031e2132064c3910cf603221c8c0c900de4d14a3188e9023e12ac35e86b707221e6c3cf8ea10ee20d44388840528120f54492811f2ef608ba1eac7952ef60f52388c7710d0a1f2c02082c30a7a488c80d4351823e5dec4d440c980de066c08d81630e2220c4037879526a61e6c3cf849d094e1dc43c980c92b0a2684bbe8351118e2e543108e57139926865a28b4b118f2b1c80d4831a6a61e6c25586b70ee21e4c5a18a5d109a50244928b868e23058c037819b02361c445aa879526a61e6c24e84a70ee21e4c0648b5d2b0a30ec8968b568e23058c037967c823b1e3c2e7811d118d19ee037898c880b01bc3cf977b04310eb6a04806f0f3e216410c439180de518c08f8a6e86a356143c98a6517462e64926811f31bd0a3e4d086131cae2dda0cdc28f080a0eb4169844306a21c440cd839101b90eb608d9367051e01bc33d879e851f4d9c08d83ad00de0fd422188930e5a0a3ca0289b6875b4d9c08d8b49075a0fd416984432df219ee22183f505a662d431494fb00210eb672a806f09620eb45a4802511261cb46138621185a20c4506867b136920c62c68830985b275c2c689c8984f4d9c61392d31d422cb2613d367004a50145d143ad984e60cc1d64c2787261f349b383f508864d2c1068477044e55341364c1f93a218845d04c17880e0e1498f4b8f85a634a25bcc29d011e3a22418ca3f0cf626fa374c6e92dad1ade35d88308917192c24542918d6e0a425b0c6b71919019e2e880669257021c49543ad880e0eb2581c02523210ed63c785b885230ed414848a7876e229a032c04d00c92ae60f09034845f07841174a8b961e16f2536c209021a5cba4dbcd1b1a62163466249458ca225124a4c79b0f262eaa491c64f1859227e29b9202909b2dfc2558b8c906f1f5c0904831894e00423afce2f1c6d046e0a493990292046c378c6af0f1a56f4b808e448a0b1e342e79585169a248a08dc1490d5e53ec28281491636046c037879f0f2a48c4b6a889f13ce45d41b795c4827321542ea81388a0b046c0a483f901fb2c6cbed82d32bde0bcc07e8504836326dc9294149836249ac0a481b10e4e1bc4275875f308d05260d881490de2411c0e595d28ebf05d4bb89685204e14a4341883089c70e245af875f290231541af895883631bc40ae86f1106e046c012806f14fa1e7c3cd87d30f26107ca31811f07f2020427181b085df204c17746f182922134378894916c11bc64268795106e2d243789230936f1b1c472c453059e5be2426c149109a19648e38949109b20dc3ca884d169248c40b983690da9213641b814901a61e540379653062a1e7c4f497772e2248c417e83f91f6120deb63814890634a543af46f1982e611a2f8c3af089a1efca928c10829305245a4815d2efa00940378949249a047ca31879b0f26))) (q (ReplayFast.packedGroup 6 0x2222135d4890faa1a6c3d986550446004c7528d0e84cb1f545e4869b0caa0704111948900260a4c13b8a7700de4be49ec4223844609ac132427782c631dc0978a8c84d71f5434d87b30eda0b943d3426583821f5434d86490caa2f24a4482650d7605441358277153a32e4a248cb284ef09ac3ea8bc92912070413286bb02a2088c149869b0caa0e0413b8e8314c50e0613b93572ab109de9598cf884d709943ea869b0c922f24a448b9f170a2e4c13585c32ab1099611187d50d361954a44869d046e09945d88a6b170a09ac9b082b315c109aea448b850faa2f245c981c116ea129434d8649173e170c32a8a6b02c614f4aad900884cb1f545e482230d36195434e92c11fd2095432a8fe904ca2622111c1c10faa1a6c3d9822319ee1b4c9e0918d2899088e94687d50d361954a44869d0ec20e243f181c11792135c32481510446167434b915b04aa055c7f48f011dfe3bf4705852118d9088e2818cf716ea32646368a91161205445bc41c18faa1a6c34e81c104ca09543d9893b070232ea0e0c7d50d3619543d9869d038224ec1ca83930a6a09ac81782e105d608941f541c18faa1a6c32a8bc902ae522443e801309fe1ecc49d8367038214cc03582e105d61e9c7f48ef310ba3b8c77b8ef90b1e09dc37190da83831a743ea869b0caa1ecc49d8395072609ac1128223069a52245e4815710fa004c2949063015e070416f93f70c1121f63ea869b0caa1ecc5e494890d3a1d84a0e8c9d198a0b9c299848931de21f4172826b04460894bac4cc584aa1d84a0e83591977457c8344ca5806200e470b4c9d9cee1d863ea8760936f26dc5d84c9b8f3e188c20191af00212f6e3c98b40951f0074c1348399072097406e4105a586326a031c10500c511f63ca847c931b1e343e695e088fb26347ae42bf88fa00945b982bf17b63a7c4908ca50022324ca028c9c857f004415f8a8f1242329465d811b197b4ff422695d32b9a072c9618c9b0616034a65dc2bf151e573414095d303960ebc00882b902b71e340ad4cad8566034a64dc725117658e47ce42bf995a11f44908ca503c20afc64bc013191f0a4c63cd0010f3511f6490806f19490afe4908ca5057e31e4a748017191d0afe4908ca500de0afc64b81e1009e047c490946319490afe35d801083ff10f439387bf25ce304464d80cd06be11f419b81ff057d32d630a90aa995b00945b94cab824a08f483f4c938d5e2f5e5eb811a991b2094187885b01b90af632887cb0cd61a6a155c2bd055600b2642c78521fa5d5263fc0f72a0131561a093e4989f0824102810d30210d3e037834e828b015c0a24c45a45623a2621c0d306250d3e2e6834f26e130c60379344830b060c0c28e28985b0a0401282c098034d4c97c849d05263002578ce8305264b2471e872d15e1309e3c0842a983f1c543ad45e58e5e1792605d4a525ad2f362e684c109aa47d25bec7d916f92efea9e832296fb1e345be434793820bf44f24137868e04dc55d43478b9a486c5df413780ce195c2e68857026e00b401293b903c2054c76b8346826f4ee409b8bbf804a2ea42e68885093a4ee4acb8d210cae215c03391af1dae2efc013943314e621cc30582d307da08cc2cd8d2b25660a4c14e8b33252a2f549484bbf804a2ea42e68885093a4ee4acb8d210cae215c033878f02a600b45df8b33208648344894bbf853a4acc6954b9b93b22ea430a8b92970f03cc41f91390632156cbb141899c3a3b0c5c38b9b031238625c3cec31c1e3842551c2091546081a5bfc01b1a692df6392900e96ef0ecc82f4149902e05225b6c38505664b2a5b2d87d13812d6e013801b05812d5616c833696973d7c7c28f8b0ea63d8a55bcab712f240925a1cd052c66406c6954ac7a21e2912562cab70e4e0de255fced7234d2af69db802d057a117a55bc7270d660aac36b49798f064d6c4ae466592f21992552d7d709de39e220ec41d066d2a8e110887a95330be4b0f45f18f9617c254acd370af64cba236c46d119d2a4e328891912ba13042fa48b1876622c2544c4c9204929de3ea830f14ed174e64f8b391a7e333c2d69333093a174a20cc651218102be4e08a0f02ae3fa405791eb135903be38f894101de5d8420c4603873a0bf49678719085a180a53dc1b3181529be36886d300ae469a269c4bf09a63b5a09ec13d1799298e566812f19f1296e67a812f1591291e58f812f14ad28f63c383b10766215c2fb86f302a528de52b8125138128ae0dd8952943748c40a884d713523f7a506c3b32ed9079e0bb822703cd091e1238c1a92cb25942ab42ed866e0cec14082ec94171bcc503c14d099660da4ffc0671e4613440a685fc93df0ecc085900a936f2ef437e8bb6936b434cb7c49a99a4a34b465e8ca4934b483474649a18cae15ca4c6cbbf0c4258824bdc7951eba458c20f494980a60b02463c89500250b560b9916323160b54a1545498e4202742a444158636105245cc4cb24991ce60b9977b026604fc01686e509de182a1ccc3b10e710bce17982f7059e0e6481091a29163176484c48918bae00b2445c2d30d6a228476b976d20852136185802290630b4c0b584f120862e3a27cc781203905868d78657218d02860508160836305cc806866f0c1105be169817307d20ec43c097a702d65be4806816f08a613e45ea81b109f6037227cc2b12086) (q (ReplayFast.packedGroup 6 0x71c564820114b6213c0e38ac90b6e316406c8c0904764ebc520420186be34ccacb8b39004a2edc2db8c59046a0dbc69f835f1a665d7c38f958704025d840e38ac9199e02c404780051cf207c411d8a4084031c7cbb085b718b2071c564811f024a49545208ccf01de24640478c9f1a4e16ac11f820086bf00945db96cb069b0efc1e287770497047c0cd86c4846b00945db8b390b6e31640e38ac9046a34ccb659546846b08d46678657004a2edc39284cf2b42092c14982b911a246c2125c235199e00945db8b390b6e31640e38ac919124fac520811f079d08d60128b390b6e31640e38ac901b230242ad808f11f60a4cb658d33075e118c192823f04760be46938a412ea619440ae8a932ebe174a100d333093a0d7a0e3c0d9181208042db8c59038e34fc59c836f046a34cc0128bb72d960d4422d822385f210b4aaf4201838e08d469985b701b2302462c8025176e0d341008d3d0d5612749a983810d8a001c2168293098e12dc1258912840334f41118d27038e34fc66785af069a12740128bb701b20804604434d804a2edc0e38d3f0446349c06c8c09119e333c1a685af1a7a08062b58887011a14f41008d1319ea307408f8f94869b08d469995e7283108d61118d27038e34fc26c8ccf0b5e0d3406c8c0901a608d417c8d3d0aa258ec68945518a7a58fc853871c89b30d3406c8cbd18110d3606c8c09044632b211ac5b7069a3164a758234869b0364604822301a60936393824c846b036493e8c088403036460485370a7a4bac68941c78446349c06c8c09004a1f245db812119ea071c699878d0e3e578c9c78ccf1a26034cab59699193e290482381330401071e06c8c09046a071c1118d270f92048467a8025176e34f406987232d3229041c4951322f2033c4648c57193e0a4c90442358446349c06c8c090f92048467a87811c92333ca0c8d3d12ea344c2e1901b21ca4ec2111c223260216dc62c865501b2302411a8d13039e0d3469f92ad1672117411b873d0cd610221a6c2351a26195406c8c090b6e31641a68943167234cc14e845d046e23449c94235846a333c26c8d331a7a148629e967489b316dc62c86550f1a250c69f92ad16721c9cc6242358b6e316411a8d3f255a2ce41c0c45d08b608dc1b3927b2bca4b2a11ac0d918120d34b2741618caa04761c0845c81b303645648d3d004a2edc1ce8161199e0f0408f8a5b046a349c08e941f1a2609ae2e08924846b00945db80d9073a05841358d3f0782296c564840f046a2434689426b82c2333c06c8ac904d60c642db8c59131622ac3a6834d1a4e08fc8379543085a10bc21894350cbe1684349416181b22b240128bb7073a4ae41e08cf5024a058206cc26b004a2edc1ce85b718b2036440283c10526487a06cc5b718b209ac0128bb7100a0a4c06c845d08b6469411b836705f20eb43d9833481b310b48dd826b0a4234f46678025176e0e742db8c591a7e0f0408f842d01b210c44028293081e22ac69385af0aa2033406d857f0f5613649f4823704e6023434984632406162c1b893b507f20b3c7d2457f885a1f043df865f0e5a1a4c22c875a89b300945db839d0782047c3d587ad09b115462908d3f199e349c2d7826b1a7a00945db839d0782047c21680d9100a0a4c60887ab0f5a154406e857f09b30024101808d0366480c881871505f213622bfc57f0b6e31642188025176e2014149826b081e22ac11b96f308c60d9c1b893b507f20cd48868fa48aa31eb43d5809b310a5f7a06cc0d701b21d143a587ad2de21f12290c26b004a2edc2db8c59102620141498503085a5e943a1921d0889140e402829308b646941b382f9300913661358025176e20141498913066a333c1c9c3672c3108d62db8c59047e00945db90e314820e4c11a8cce872700945db85b718b2438c0b0426b804a2edc1358d332d962012135c4d904d62ce42db8c591a7e0bce98092ac84d72ce40128bb7073a16dc62c8d270a06333c40283c10526047c1c98d3f04d64ab42d793f3085a32bc11b82430e5a29043df83f90f5a0024bb182f2872700945db8f9b072634f2281cb390a0634fc26ccb39004a13645db45038b6e349c0128bb718b24ab4402842d05264fcc1218a41248a117a26ccd3d090720141498f9b07271a9c3014381846e0eb2051c7290146308a1afca0103e109de1fa927484d734fc667839d1592349c2d783c12666047c0cd8a5a84cb0d7c608416182c2290212ad34d0e31088e0128bb6838300941c0826b04ca1a74a4487d50d361954111801318fe1ecc752864917921a14888882d0eda07041c9825501ba167413b91850c0d095634d8655179209540ab82e51de90e4e2cc936f0aa24eac015801f318107063ea869b0c9252240e085990aa9070611181c100de0e4a0e0c7d50d361ecc1c0826b038200449f38e1b0da10e4e34e94890faa2f2434d86550c92070411187b300263a9463f826b04ca0e04416874d0d0a0e4c0ab825513110e4e0028f011c163c2c7878e17194a3c146308c690a82120c895438184d6099434e94890faa1a6c32a8223002631fc3d981c11d4a19245e4874d0d0a40ec02b8ccd09b20014244827700de3c147858f0f1c2e32942c1855f2256186c62f4277800a3c447868e151e123f94663988084d71f5434d87b303821954a44822300263a945e4826b00ae) (ReplayFast.packedGroup 6 0x1a7e328869e8ebf0ebc4bf46e18f2e303233bc05302a518de35886d68a97283cc0f89ac82bf1f240af428d8dc23e9a0afc54b02be193439094df0c76309c3da415f8a96057c31d94de82bf1c840af854b21de0a342a6864d0c6e1c843b187bb084d18dea8688448a971c8432687b50e424fbc3bf96cf02be193439091372261082e6d68d751b2e35246d48daf1b6200cc10884590415057e2a5815f0c9a1d845588637013e55ec06e463782be193433b454b82be19343b08ab1013e0c2433b80dc82bf537c390864d0c76152c0af875f0c6e1ed23afc78107123a9c213842b194e027c3af46378712057c2a6872120860b5619d9809014a0c2c016415f8f4e537c31b854d0a9618ec3268721004e006c1db91471d4e10ac6538ca1013e0cec0af893305aa05d408082e905ba54fa16ac7d70faa09bc87f83b700361ea43eb826f29723cec0d086cd0a560b5440047a7a9be152c31d87210706089c65087c90ed91d8639093ee8ebf1c8419b833b02be0c2c8d6473d914610aa364cfe90d911bfebb18c4e8da74b646274697848a5eac34a46718ce201bc096879a8ce301bc00c8b010f3d19ae184843b085118b62168cb08573184c5a440198c5a19ac009829300de00649a28bae803318b43358013056619ac534862d17062b7c009829305520ae44ae8019057e058ca8282f905fa493c5828b4f24521e14a6440198cd629a43168b8315be023c009914100de00645d385ab1d8119ae0378019174e41c475e89d6803300645d7901f093a058c0379352803319ac316811b0d5e407c91f84c1003119ae5da87930cd6288cac68b728cd71e545da879302de1e6a316c66b0c5a2d22335d77d174d18b634291af1405180e30189d683ef013408681f702a5180e3d089d90e425a3c5ed89d28813276444989c5138626bc44c8163081217743b989d70ffe4b3a204cb4113b10b064e589cf12423d444ec806f05810d463d089d685831e7c4ec42418b860902128c65b014e0944489402b8056007c160416fb12626da07ec0fd0f8e418c07ecce700de338c07e8be7089a574cae681b305f21e6c3cf876f0ee21e4c38c872d08121f149728cd481fb0d44673806f0f3620143c9829319c2324c673806f19c61e6c3c98ce10f3e180c07e8b1519be4d4cb528c7124621d7c1fc816e8c07338c673806f01fa2c54396802517121e6c3cf88050ede1e4c14987190e2e338417c873f0812339466a87590a7a0d9c8848ca887fb3a7c08d40fd99c6180c67383fd19ca01bc07e8c2f0f361dbc3b9891511262e2439683bf0e320c6c3ac460381fa419461743fd81fa30bc8328ce7004a2e2467180fd185e01bcaa9909319bd03f607e8ce286a300945c440fd87fa03f41a88ce700de1e6c012876f0c062e221a8c7a101fb0ff417e8457063224fc672836f0bba339c01283fb171220141a8961f0526337c07e8ce08bbb0dbc17e806f0eb20c8c3cd875d0e621ccc3b7877327e61c74192841b00763b1a1fec319188e2a843358ce506de0ff467395c100de1d6422d8ce10f361e7c396842d004a0a143b8877327e61f145c48cd50782197c0f1862c87fb19ac6728319188e2a845f383fd0bba284a335cbe70f42339c037879b089a42443c98ce087fb33941b7831907fa116c216959a8bbb08ec9f945d39942499a2d0c6530caa004a2cec7cd286d163e595948c8b175edc5a14583804e19c21acc0cd06b25ac2210c42121a5156601281528aa31afc9d4448b8b3e03720cbc10b008e065c24544d989b2620c51d44d98dfe393a25bca151c85122e0128158890f122476b420b8d1a0634875820a88c336143da44098f2a21641428218879f01bc96942ed85da11e21afc21700d90a1642c94092461094650c8206846b05cc4bd423188c227e4541812516cd08061598e65273229cc22f406180c2022c24341c784623fa4ae087ea81cb4cdc5de402180420e0c93d810d0566117a010c02101ca029c32d872705664edc55e837902665302072c4bf0d62605a010c021005600a400f8c2280430094010949d273229ca010c0a70e4e4c1407292c30cb6071c2a588cf099e0aac14284051226008410341c784be0944393878d23de4e3c34c958308120aac9f440e580da039455e8b6d2de615645b680a70cb61e340e685dd2b06081c113810f119e21ec3c486cd259503662db8c5901b230240e38ac9046a33d41008d27047e00941af8bb6875308fc23183a9289d080610083cf0e4e1e3411a8cf501b230248bb8c75199e344cb208d3c879f071c564823519ea080469983cf004a2edc52d8f95093a50648c4808d03e208dc3e58b70879f00945db8235038e16dc62c8ac91a4e08fc67a80d918120d7e837890f057b10b40d99236846b5df411a82bd1a7d08d62db8d27038e2b2411a8d130f1e080462c8a590f92195c6678d3d0a7a41bc21697a50f821cb432f87170eea18aa15ec2bd199e16dc69381c71592316406c8c0920de10b41af81b3224a047c9dc435f80ce195c21387e51d710af63a685b718b2071c5648d27047e08d406c8c09040216bc8378693085a197c2e687c50c0e18242ce946d08520c243a542358b6e31640e38ac9046a498cac282bd023e349c89281b3091508d62db8c590402036460481c715921ca47258d2720de10b42e7864b00ce215c8ae4201804a2edc59c85b718b2)))) (q (q (ReplayFast.packedGroup 6 0x60cc17748c993ca00941a888c911a3228c08d48c980de1e6c3cf879313c6565ca3889dd0c2e08c2456c247099e180c4d041d78cf2292cb8198b30f5a1d1446e94592422075c3a58e7f2885228e149887d80de31e21f7c45b100a0d9c14997d5066908c649083ef0462281403780110f3e31e4a318293023e046c92a898d004248c443e89e684632814037802506a2004463c9463052608c444cd113023521f64d98a7705e60afa33bc3c90ced1e8e91e87ad0f451f1e32a8aca8cdb1844a6c422184421f1a301c6030cd9160e00d858290d7132455b41e7844a079a42ec65913fd1f3e1fc88e48f330fe45c741499926052227ac64d09e90e661fc839887ef0fdc4354291854a0a42338c6711779067e390819e8c031e1c30043f18bae38e20bdc17b07e11dae7768bc48df3471c91846cf8642513a351c1252b4d1a7e57190488bc31e3415486cf0d9a29ba2d6d42901b111f601a890318a911e6610836f161110d6b8089ec84030acc100811a858f1c7cac38b5f071247220cac12f250e3e54149849d307102ae2e687d9247e1a7c713934f032a182203ac92108fa2e8c0b186f9174e0b1c03a8ba900de02ac3b542c78b5a11e49a187950d462e8416391af086a0ab43ca86a3174211f45d180750d821e6c3cf849d0ee2100c142817309ee2e54467860d115a298221ac7950d462e8423e8ba32ba657340b181b305f210d48d780fd0e321b043cf872d050a1784a2f92e5172910d63518ba10f2a0b1e1638b6b0df22e9c7ae84348ed74e645d042c78f3e195c5b5847d1746188c16389ce8df301d423e8afb17451a8e23e8ba3273201d223ec47d0b5b01bc23c44819532109223ec921280a2ea203ac07508f110d60a580fc80eb01d45ed8ba280eb0b4c03a873f21221dac40986f908aa166ca9880dc80eb2e9c56c85b716b201d4069889717b24fca03ac4811742058c5d38ad900de16dc5ac80ab055a10d48c0829300ea0fe464d835080eb01bc03a847d0f3d1206bcc8ad902c601bc2d680d3055a0bf45d388e30f3617743b7877316b21f3424045adaf322e9c0378ad90d5e1e343ca85ad0f3e04ac5ac930f2b161cb4b248f5c8b5b01bc5308163055a16b40dd8b9505fa1e6c3b787730e3a120429b87ad149516b617e9482886b01bc5308ad902c60ab417e8ba123f61e6c29b8773041a106c3d681bb14962e52055cb7b0d5602ac1b9d0a12d4e1d5a055c92116f62ea421a8b7b06e602aa21ac72f17461cb435586a30b5a13dc3c784350c311a8e9a48b6a8c33173450545adacfa03f223cc92117510d6e22683af2bf61a8cae9433d853a5762136c63d3149083697d931b259d03de1c2950908720fd4106847908ee4e943ec81f501ee0884435826c855b0d6c037833d004a2d1c2d6811f01fa2c2c4ef977b055916b6037811f27da047c0128b47055a29c409780fd022a325a19ec02528c62d1a156c2ad067a16b45ff9711004a400c5a345ad804a2d1c19e82ad01fa41e4b4989de867b0cf45e982930c322ff42d6870f0e0a2ffc5fc943b2781186614982ad067a2c6c5fc87a117fe5c44ab645ad85262ff42d68bf9067a324c9e0943b17fd16b630c8293055a16b45ff97110f3d16b65e98bfb0e5e41945e1961f261e1d5c17c8ae70b5a244c5ef461990ba29c43cc8bff055a03f45e987cf0c3241e44ef47cf913229c4149879917fe1f3c43e4899855a03f4538812f07720cf45e987270e4a1c7c44c8ae717be40ecc268cf117f91f3e19e8bd32782418c5fc87cf0e0a2ff244cca71055a03f419e8bd30e4e1c9438f8ae717be2ff404784a50b5a00149938efc90fb0ab407e8a71025e3c4c15683b902ae29c43cc907917fd1e6615680fd2e2200940378799168d1c3632b8c32855b24845ff8b49055a0d6e4908bfe855b2f4c31189df067a565c08d829302e60da41568e0d2bda2d1a19ec87d12422ffc19e89df06b65c4432b895686b72fdc4908bff06b62f4a19ecbf712422ffc5e9870d06792226467912f093a047c92f487d90fa2ffc5fb8bd317be1e841fd8bfd0e165f6243ecbd317be2fdc253870d11d121760128b46909f2cec3978b3c8fff01bc0b787eb0ffe0362422c9c115c204a458f47ff825213623f5c06f30e11f1e0fa8c068f4f01bc06c47038e5e34ac62d96b519a11ba696d8bbc8d875e2c55a4629824a2aea301c15f18510fbe012835186a2180c49089d9058227442ad87030f4d0d461a8862913a10d4636183ef13ae5e644e98351280a2762361c6c306a30d441f7c3ef0dd2046c8dd842d26ce27143e3845a8dd31ba43f2c40316911ba637487e48d8701bc4ec462985820fbe49089d885831e5403787eb13a61b0c3ff873f0582275c1f789c9235e271c314879e87df2764c4789d90e120fbc4e5891b0d86273a1f7c3ef139a276438492d511d10fbe4ec87ff0e5a0fbc0b1482d9da247fa361c9d902c61aac03786c310030a4c2d091ce8fff45d40378163139e1e6c3cf87710c3a100c4e38c3b235e502432f89c9203627323f5cea113b11f9608d82b300de27244e785af1336046c14989af0eae5414adf871502c51ba63748659317e271a374c4ff2bee1ba4bbe847c8f8f0dbc15989ae8f4f271cafb95970dd11c0e4e4947113a61e4c3cd870f0e061c244e389d328e227422edc5db14851e5e5148cdd0c32321a3b0c02516e9) (q (ReplayFast.packedGroup 6 0x37e0ba8377061a08842ec860909fe002c45880290036009c8b184f307961e443d7878f0f521ec48b585110af2082cbf69131131e037c07c81a90d4a627c54f818884171ec43d788b1005214442bc87a9045a05d404f80dd08d6113c4fd41898f221e2c3c7826f0312082c26c87d316c90f2e0ba85d922c60c344ed43778a525f42186c1750036009c3c6830d0a524702186c00b061a5dec01285d902ea131400986090992088424e89210cde3fa4137818906a23e5450e42218442002cbe688b10bb205d4304822d0036009cbe884f30a5213b486c863b06ee10fc06e83cb061a009c8b597ed0e52027c9f743cb86ca2a7a1bbc17505970ecc87a4221801617640ba83b3249e38348b1905c835f59ac1e24135900a0d42005c00b026a00940ab84c9030b1e3c0ba85d922c62dda09bca7f1a75039e1fa89ee8017002c0738175076643ca073c135001605d4be88a73003637ac012815700521764013887307664b8458198190f7224e2005c1350bb205d41d980290036009c01281570f1e17ccbe8887318a2197c4f783fb07ea1bc4c0c86eb030a0bac110808301f625641bb80cd02ae0c44bbe8137031a002c0738b4b137d04de00881371d3a203459880e70d2104de30f8623026d06161d9802502ae1e3c62881752fa2176401489ef07ea006c01388730b360b4c1f682330dd61bc41fd810d023e0bc44c0929522b64b340c2418d9a4608c20c2c65f0cde00440c6818508124414464418d80de348c09b8a7f0c3e1a420c2cd1f030a063209ac027005239e409a904d16fe06bc39293c114e506be00d8027059504d61d98b2f035e04d4186c78d13f904d60ba80270036462c0d797d120f214a42ec988b0c120c340148e79026a05e408f97ed31de0b6c9229029059e0c642ad823318c603742b083cb30c22dda1e5c3c502dd06be1fc81ae861b0fe414981af876605d41f38a0d0052006c81b80272fa221cc2cd86ef046606bc06e80ff05ed0b2e3c684d30d9a469a0bdce91066d0306357874080fb01f422182a880fb01f4060817b19ee2484ade802524d6052440b86d50db2036435387ab0f6612348e382a9085a1134165845b08ba0d9c11b8a9f00fe1bfc53f80ae8597317457b89f518b60f2c615870311ad0aa60bd80c10db21eac36a87852b7a33dc38387c102ea1814a6888ba80fb05ec060817300fa0fe464a407d82e65a14060845308aa01f406e417b94fa0aa40bd802512420304165844307c65dec18643e382f6114c06080530dca0f8c91786c700fb01f429a43e387c60b2e0bd845301821e3492785cd00a60a0c40a8aa90d8d075e03794630f3e0d44310807482f703043c6817b0f061e1435786b10596075c8e3924f0f5a299c0ba870683af075c1f1c0c1124200942db830d852649ac186835100ea19c43f28b632d1a2b82186c30d01a621f41eacfe907890c36186880507aa400a186d719100a5a4c4f241d782f61e140b990f282f703040bd84ef09361b443d5872514a61f020bdc78d08690306060817b03ae133425d8ed71c8205d42ec83ed0c120b3c36341d7804e075c823878d099a12ec76b86b30f1205ecbad910d07c631ca0ebc3f302f60b2cae68027061a24c46084101909a034a060c3f30b6e248426284c9097605ec165878d019a033c2a9874b1822075c3e287ab00fe197c275970102ea49143668c850182046c2f086910d1e08dc56381012ca202342b845e19686330a1f9c4cd09763b5c3c684f70d5e43c41f942cb8f921a843ee417b899a12ec76b878d089a05ecb8082cb234d15c662585711856480c62e458b8f92499a165d75b208e42720bdc453088610b449084c9099a13143c188bb0d9a05d408d86090cbe19e4363807f153e0d9c22d8c391882316c94e8c2a818348c426285e10236133425d8ed702f61274bfa878d05961e0c35988bb102a160c0ba865f0cf214a41f68c85059e1b1c30087c9096e2d0c2d7858b0ad608dc0604601a4ce1c1a165d231099a12ec76b878d2e021e248d384eb05961eac30045e1899a12ec76b85e08e7f26bc66e4475a46213dc22684748e2713dc87845938f6e48c4a048a29004a2e6c27b842d13621c4c521897530665fe439f95310b2525d651989f5143a170c7268a4d20de25d4c3686890702406c0bd47b7a46213dc23ac4750d0605dc3064475a46213dc23a96a529f61edca264475a46213dc3df97ef08e926c63e688212462401403f8b0e935f28a430a8d0489e713cc448d7d11122182a4cecd7b0f69266e51b8ae08917089c2454999900a23720c6ce1f031a3c7226ec4d709ba01441bb498b86a2441446e41d583aa183235ec6bd30312626a2580d892ff0ccc88682f092eb11744fa4943804a19c249fc3af162e54b2492d105055924660468c829207498c55a48e58b9e25340fc86448fd71364012816f02521fac092811f11ca4fb456048e5a7da616456144d989b228fc51a85498e120362076c2750a91039e0738999136208fc4dd40e794a22bcc52440e181c203b40738e0881c338940708e8091c7015c58148958b5e15fc22d473d839e1cf235ec027112a2dfa129c89523c105c612981708443478402681570d7a4b620fac22103ea3f3a46ec9211193279401283511192278403788dd0f3e5b1c1ea865923f92376618829300de2674009835128c6047c9dc8ab885df) (ReplayFast.packedGroup 6 0x125480f826f01d6009441782470bf625343d987ad01d20b9c95d92d9038a0b7406680cf28da1db4755874b1ce20a3454b40e984de03a40038389021903a67b78e331f963f440748fc681d7038405a878f0b9a0294112807b01ce2484404901f1c1a14ac24a828329de1a9c4ed86770bf60ba4137829305ca04342258f811c523ddc7bd80eb1ec504363d9943d000d03860738915016a01ec11280a50b9a1e3c7068809105e01ec2e685fb27861ecc3d680e081cf01ec15880a501ce043412b93c8821b0294706878f00f6173414180e7021a0b4c0ba83ed0e52195c5068545044a17ec1b68189027a292c0fc82e5066d04f611595cd03b50436052877a81cf1734052878f251601ec05a8225124218e426d810d0bf61be453382250b9a02943c7928b0c720b4c05a89210276039c0ba83ed085a2d24144410d8b9a02943c7928b044a136c05a8659027a04342ac413d8b9a02943c7928b044a136c92640e184ee0fd41c28c7f05d902d605280e1016a5f5c2e6878f0b722cba05ad83b2fae166c3c791cd09f901ee03d80b5027a03860708399154902d605a807b20e205cc05285cd0f1e49342fa81470f663a341f8920d1cf104f605a807b30765f5c2cd8173044a02942e69199303212248608e79005a5c943d983b500a2012c8a7833b130206a205ac07b02e617348d793c923421344139407b844a24842e6878f016a46bc03d80e1023e04f462486590276281caf3849d097205ec016977d17c2397490695cd03ce0234129822103ae036499a8d390af6221c664425380de41040b783c1073a1b842b441e7ab9a0ce419987ab0e8a496443d820482f702d409e95e70972173450380e102761c4c016413d816a03842e6813d0bea215c129413d816a038411280a50be6383409e8167804a20ba09ec5cd22c613dc09e8e5f0a5903868d78225014a17343c7923d030a493470694930f66132c06f877b03cd01ee05a91af044a02942e6878f00f63834070923d030a524c3d981e681c302d4052807b044a3834be5882f0c320a2c1c290d680f702d42e6916302ea5f2c8d780a50f1e4a2c5a680e10c3247c452f946d10ae54243d9807a81c34934265802c816b17340bd8167016a03842fd87b305a60fd417d40e1816a059c16983f512b502d60bd924d02ce1b6c052817b247e24842e6878f05a2195c32c928b04de004c8e5813700a2012c3a382d3135203847c18f851c4a3d547ab852701690b462e6817b0bed0a2609b845d18963084a6b8c2a831305d4458842107d9059e0b385cd02f646820b3c225002205ec11280a50b9a1e3c7068a31306e17ec0b387b3239a079a0b3c0a51c1a05ec11285cd0f1e60dc2fd81670f66062400f81e682f7089449080a50b9a1e3c0bd87231c1a0b44186828906a6001c35c917b002214041718166861b0c341a9c17b0e5208942e680a50f1e4a2cac482d10f56448c434804701064b648f883871c761134453430d844a02940bd8e0d0e520094417814d0f66123c45042d18b9a0294112817b0e521ecc3c791cd2b1217d20bdc225014a17343c7817b061a007400f804d06760de4ac586b905a216e427d83ed070e1122186c17b031209cc11285bc85a305ec9cd40e981d2141a139c0a50b9a182c30484892e4a095e2e6878f1c1a47c44ea800a82f7089405285cd0f1e05d40bd805522f6136c016920d1226094e012820a82f7579c2e6878f04a6221403dc17b00f5094e05295e7203e05dc0ba89210f1e094c8df8e5f02a6013419d9145238e1eb432b864b04ae004c4b281371ece388c7a98f6f1cfa3da4233855084a70f741ed95850ebd08b60ba8558844b2bfc393975d014a383435885cd25c229cc0544221924a01d2105c00b02a5079e35c852b02f700744d240a583ce05ec1d883af0b9a082c052817320e24f241fc97fd0bea094c3d9807b04420b9c20e40a58416079c1d880a5029a151a052c20b074e0ecc1d883af014a054a105d24d03cf079c1d883b3041600b425c84892fae4b6472285cd0c160f5c2868010841717340f383b1076600b4244860b07ae0f7c1f0820b075e12e4beb822505ea020c0668e91066e1eac35a8c10844b17340f383b1076600b4244860b02ee181c340929484170ec41d7837d0e460e245dd833683cf0ec41d780a482f70ec41d7817b014b079c2e68729014a1394029837883cf007c2e688570f6619640a283a5249a0f1c03d417baefa0ec40bd89390b6e079c3d98727218209bc30c93db091e05ec2db81e70e460ec43d990c12de617343c7820b07660ec43c287bd0f821d2c8d4860e84170ec42db81e70f66430413786190e4e0ecc01685cd044e603c00890bf0a19079e2db817b12720ebc8e8826f20460b44c1d8e91198219920bdc5cd02f6407c34c84870c0d05ee76b878f0f5a1eac81e87ad0762430411687ab075e09bc18681e703f605ec06b8177044a3a445aa83ea83cf1eb41d890c104de08b43d583af0b9a306c249820b03ce2a6c0bdc27310f603340bd430d8f5a0ec4860826f0f560ebc2e6878f061908b61d983b1045a00b2186c37906a616940fa8493041508b61d884730f5a4304137861907665a8c25e8e45091d088617483aa841758dcb71960883134b645168082830b12e4926410d804e00a41d2801b0b9a22142fa924d0f6604340c28a731116574c54582e900f5))) (q (ReplayFast.packedGroup 6 0x35e01283510e9a115c72682231ff902fe03d8a1c816723740128134811302cc51d8089017e287406b88c9004a0d44b1d89ad25721de49b5408981ae232407a815f148a09d4b1d807b0112270207ac0d7119202cc51d878d004a0d4407a816910aa0e6c1e0811f179a25320b4cc65135a192c507827514665f8c0d9807b2afe270207aca0f04ea28cc06b88c9016628ec22b8a1d02d203d463289ad010e19b421682a9140905a606b83af119103d60598a3b0f1a215206bc0b3147600941a880d7294e03d206bc02506a2035c88240f584ea28cc325894d093a13242678231141e292c2d585370ac9035e20780b3147600941a88fe90c9e24bc0108a43068e24a488140bf84ea01f491840bdad821d6a059c275004a0d4422b86bb010a00941a8864d0166173c4a3807b138102ce35d802506a202ccb1d88dd038a262c1498b650177047c12840b3804a09d422b89ad026e3fa40f595d51315022e9cc80d88113115c09b93f2810f27d409b845c810b28cc5078a3b14860ee40438a1d29ea12ac7418085135a3e541498b65148a2b1c08f88872356176c046864f03922a8c1048c1d301e25fa043ca3b14860ee4355807b16ca092c1e2408594760ee4741829316ca1c8c1c4833505f2553c61a4049970a29ac0478ae0801f24e40ab80a72e8900363468ffe800703d4001800f001a24dc024806f03ce25c446a891b048d003e0019207001e03d44b8400f809201bc001802502c64b4c46a800f117a53a4123400f809201bc0018253268a0a4c90f9462801b0124006876f1681003604580890e39000e024806f16821e7c3c988ab01ea003400183af112e0124007807d04e5003e4d18c37296d00363ca940910b20a1428294b6800701245a087931156000c169804916821e4c0458089001a08a414587a903aa41147908c031f41003600680bd010e022c04280891cde3d0c79b800f208a0b1479f8f411e8a0cac41a4003a21a000c05980d708a6069a059c229221a0c5c74880272e5e0fb2001d10d050201245a08793115602cc18988f700064114a4286fa80070c640068003017a021c0458f351e7212cc16240b380922d043c988ab016602fc05d80bd010e022c06d84530e921f141468f3918063c5c0b486051e9d0a060248b410f2622ac1448281221a43e485c913521a60cb406b80db034e1a2c146d045291e1bea144c04900de022c044828d0f520a3c14481d58452160c0ea428f809201bc7a4428d809201bc7a4828b809201bc045808904524964be88289a08a3eea07ac04916821e4c455827523760c3c8e786550372216c41281db0b4242ec07a4273914a18844b6425380922d041398253010e022c3b8828b004a0a24470428b92fa01243c988ab04a60eec129877104e6021c04588f905134d2c32f863284e706f41294257a8d6180a129c25704a62314024806f25a6242c13983af009201bc3ca879f0f361e4c22688ab237630dc03e963084a70a2445b8087010a009446d921504a50a26024806f0f3e5b1c03d89090c26241a024c9210091094e03d8906848f01ec4a5422daba618d4a2c4049809208b44608087010a07bc08f9263048d012611688c100922444043808512d648044bb81ef023e3d2c91f8950848f254490a8252845b248412388d9045a01244888085011248644cb8a77130a49a41294247845a09d4490896b12420a22116c921048e25ac11688d90513021c04591f700f62542123c921048e58ec48042479242091a116c921004a23cc116831901a503d622a80dd010e02247188f3d18c603d407c83db07b23882073c0e7235909ce043808911ea440c12bc02511b502ae2d286a480930124b6c8289130a1e3412b8049010e022c446896b04e618bc4a8865f122a02aa144d207132509ce13988c100921f64043808b010a48548fb88f312d61e444b44273932609cc903898484e709cc02487d9010e022c0448577105625aa139c8d9132609cc01288f3010e5ce421e890084e732c4024424792fa094a024c08b010e091c832896b009247dc4a84049a0ca0a244598087010a10040248b91118207b4139824720ca25ac14488b3080201245c887cd0f1e021c04580890c6218bc2e0865f0d1201ec97387c113f641547a34289848e41944b58f4b12a20094139824720ca25ac02488f30f1e2e4403d88c1195604ac4804273a0ca25da12bc0250091094e01288f2848f009483288f315ea08b64be89008457127425595e71625079e1e7806f03cd08963ab96c30d1d079e3cf802503f218841a886bb0c3a004430981e71d420894838841f004a05cc838900d12f508965328e5714b907e601283cf00e9079e0f0806f25a630c4149801311d212749e4802500de1e543cd879f0f263d742019303083d07161e2880513ca04a45f541a988760ad20c4c78f246237720bdc64d15b9059e54e8c2b047e330a0a3c4892b1104f6955866b0a9d04363e692e70cf21a0c340844f06f61b1c13188b481d71cb42c840e9a19e0a3c21440e7a18a0cea070d44b0ce102d608f81252926240a052c02d1d7e614a03dc0e1014a089403d80b501ce17343c782831012458c0ba91b681cf4934af380531c1a059c2e6822d22c50386070807b044a173432c95790f1e029414180e71012151a070c0e7016a01ec1128921014a17343c780e11c1a0a0c295880929de) (q (ReplayFast.packedGroup 6 0x2b44e08a0f143a12742559389147502b650780250116055c7f489ad01120c6404780af0d92033407c9327228202c400e83111dba15747708ef106363ba2045c089143a290c04289f5004a022c0568a450166283c2ed864f12de28ec5b28e828167196c0568a45004a0d4405f808b01a602144fa896f16ca0712056c08b148602fc069834711ba00941a880890a6e287488181b32c3e0364056865b25ae28a431380b3046e080cb3d8d01021604448b19230816700941a880bf1486022c06988dd068e28cc88180890a6e06cc056865b25ae28a4313961f01b2164c34840ad804a0d4405f8a430116034c46e8347220606cc044853731a2176a045c08513ea022429b8025011600842ed85770c9e162448f82f9016623240e783911151022e044853700da02fc0458a4514760c6404280890a6e2874521802506a2283c56385db0956193c05680b3134e2322059c0890a6e00946058350815b1aac0f0853705f21c5439e88dd05fe1b142b582a11d661d6a045ca3b010a27d41c680890a6e28745218af1141e196c05392cb0172476a044c0890116291404284e913e9022e05682f90112290c8fd961f011628ea056c08513ea022450e80bf015a0a4c71e80b314760e148848333141e2b1c04691aa816702144fa891f011102b604480ad010a247c4fa40ad810a27d40448a3b070a290c50e802506a23a0c50783c5265a3fa2044c0bf148600941a889c1011202cc1a3831f015902ce5218025017e287405980cf16ca1c743ba86ad01b256f42c99052819f00941a880cf133102ce0128351017e0a4c0568293016502264e08a4301120a4c06b8347064d035e14980cf804a0d4405f80ad81a60f52044c02506a2270405f8a43010a27d404480d3068e02b4934898d147502b605f8089143a28cc04289f5141e035c07b80ad0aae193c9018a4512de498451d40ad810a27d44e08029003e02b4067825d0aaa193c0ca40f7817e03dc52180d3068e00947428b65017e02144fa9093158e3a6a07bc0d318860c5406d88d281af290c05f808901a60d1c01280d71d163a645b283152e7e2b1c75d40d7948602fc04480d3068e035c7c780bf0112035c52180d3068e00945b280bf010a27d47db9093158d035e0698c43062a0334b024089938200947f481570d92035c04480af016206fc067801f0aa63b7c18d8eee811300947f480f70ada0224c1c8b6481af009436489c101ae03dc2b7856d064e290c012929b16c903de01281571fd202fc76f8b65102e48c478440d7804a055c7f480af01620334067801d003e0c442a98ee6817f009405f80d7026a09d42ed80f71382152c0cf8fe902ae02bc36480cd019e02c407c8555003a3bbc76f831106363b9a0cfc0f71382035c13a85db026a26b44f98a0e81ef01ec09a80251fd202fc04289f506a2441407b88c8832b00941a88a432cf606cc0e7973911b9057eade80d8826b0214b0089f481af02144fa9601017e02144fa80d7119203dc04289f516fa069c012835116ca0f1206bc1a7004a44141a840bf852600941a883c5004a02144fa811f2c020652044c025078a0d42043c0850b6e27d2042c0d7148a1f24012835102be022405f813508ae021404380d7148a1c8c467806d214a1d8a05fc135010e035c52280890faa02fc50780a700da63c4b7640bf9486057c51d80d7148a04d43918089145214f4a8e408782be28ec09a802506a226b40438a0f29ea02fa043c0d7148a021c0448457033d069e012811f032b48fc7f44087826a01ec043416982d20f12043c457004a0d440af89ad010e04dc2318343010a156c51980d7143a3fa494381698fd2513a0afc13501ae27c4522413581ae29145218089004a115c4e0815f141e176c09a8169135a152ca818567093a065453b8257146604dc1378f71289e02c4baf8fe8832b27040128a3b16ca4284a8a88fa82d304d4044815f141e290c4e080d7148a28a4012835101a629dc51d8b650d5654441e286c5128a287209ac08902be176c52180d7148a00941a888dd068e04d4402895f14760a4c58d80d882bf290c4e080d7148a00941a8872102be28ec3c681692486120c46e4169804a0d4406b8a4502be28ec39089ad032a28744569255023e262a0afca43138200941a886ab053a04d4b2789ad2a5e0f143628a1d023e30fa09ac9c1004a0d447ea88dc81af290c012835101ae28ec0af813513822d941b7833d2e6226b4b2788c882bf035c51d8a43011200941a88457010a176cb3a4135804a0d4409a811f02be23744028293225e01ec7f4415f826a047c0128a4301ae28ec3a6815f1fd204540c68c3f26a5057e06b8a3b004a0d4452187290bca03641488135023e1aac3a68c01070244bc0c6842d056213c47ce413581ae28ec044802506a2290c394898b078a0f04149839b0bca0364169844d0ebe109c32d80a7225e072c03d840481af00941a880d7026a00844d6815f078a0a4c393878d075245dc519415f8042047c3868fe8826b035c52180890bb603d6997808a81af290c04489c106de035c46e83472e6203d42ed961f0e36396c06c40d793820dbc3a6802506a2115c06b8a0f01ea3934111832281eb1c9452182932782205c06c82310e5e1c1498740d79382290c3a680891452156c29e932f27e6036411b80d705264f04ade87ab0f6612742b29221158d) (ReplayFast.packedGroup 6 0x52209ac015004a04d40bf87c9089a5e94a1a874301a2456c499417f80de044209ac01501f303e415f947117b6344207cc78d2d6e0cbcbcc8bdb1901005601280f9002a2da44688010802b005408d844d00fa1f2c0ea87be802b0094037844d0222424409a844d212201bc012818d00de4b4c00a4111973a2c9c9698d0a81f303e408881b900de044c6858d03196e045648d807b19b5044e1d7844d0f921c8cbd294350e863a9c4b04111837201f207cc2bf014329f4008405982260284100811301420164064c4331681016602c807b19fa0ae466b40598022248408880f9022a0164473861300f62f9202cc74d0e120524064844d28c623a408f849d00b2239c309862105ae284202cd5cd0616196402c91b081931c240644149ab9a0c2cae9844d004a1ca40a48d610ebe518c474849d023e05fc32b94b3236105fe1fc82d3038d0456384908681f31c24843811100221c249a2829301f2239c3098621220a047c750811519b21e6450840f98e124d14149801311ce184c88288e9023e3a8424e8c45031e3362050c1131242028407c8bf5037210f40bf8d050f9a4b9c3df847f0cbe1cb427c8cb90b5e067e34982370eb60d9c45a4195875e11fa0bfc1b91a0a2ad49a584b10cbe01ec043873f210903e64908111190e03e41ce9105023e05fc66e92b9142e2ad20bfc86b0ca217f46868269093a262207cc11112421f340bf893901f105fe4908111190e341465c85af073a2014149817f0d86305c043417f873a0f0408f840f0f9a05fc66e812908f6021a0bfd3f512323ab207cccdd073a20141e092b90526047c1288ab48143248464381130222028407c8805034d03e668b819f1a1a03e466e8e83250e32e455a880517ea0c2cae981498396028a07cc0f900b21bcc185819481f3067c6868c41156a232c06c8805078a2fd409281488143248468b8111190e067c68686ab1882259c150829901420be461a961f0e3a036407c8cb90a7605fc0dfc07b19b905fe00187330e6259f4255874f0ea23e542b5845b08c6048c10880e30fbd03e668b86ab05261ca407c8c01014e44bc32d86bf315e047c7ca8cdc81f32ad407c8cdd290e2fd422682d30ebd03e6394817f09864f0c07c8d04814324840888c87033e34341498d170d563104ae68bf5073a0f0405080d90dfa4cd4397875922a20d9c8848cb88143047c5fa839d16c21e6404286c30252337432c80a118d5067e68b939901b2587c17c819f034f57345fa419fa732036468b961f05f21cbc393878d073a20141e08293034e00840cf8cb8834f047c55a948718ce33720cfd8c5066a0e4c6824113924216dc0cf811318822ca41798b291a0a034cae18ab48293225c04241138b6e067c08881a711d606fc089872d029230f4037930e829305240ead20b2b99044e1d7844d0f7e1eacae981d5029213ac08990f283ab1f2c4758c3d19fa0dbcb2f84a3144106fe0378c1500224c3c396879b0f2657bc64041a78b6e067c57e806f002b1e6c3c98433164a0ebc22694fb05a639cc0698014833f248408881a7033e06fc0ea829304564d1c591422b91d620145f741bf833e2ca46868bf518820a740df41d5924204440d3819f03aa23ac61e895517de177468441d596462b9438481c5073a23a41e0879f0bce46bc58941c5961a004c11588e8833f067c0a4819f16522fd4620839d02ba345c66e82fd0782587c09480d90f3202120cfc293033e2ca45fa8c41037f0dbcb988d16834f04445e88e9f1242321c008806f280a324c640419f914605220cac80517e9050e0dc8142826b501468341118b6e00944908b9f16d201bc5ab811106de2b5c0378025026a0636a028b98826b01bc09a80250f320b4c1a88361191a3af403a4135804a04d45cb8ea1173213c482194fb09ee5dc209ac2b302910446490802516d22e7c088879317325fd4b528b970e5a51a2088c02512421e6c5cf410988661e6a07cc11f075103de07b831f0642371207bcda7063a36a2074c7f10f1e299a06bcf8d10160c7c7cc40cf813235ea05cc49109321bea056c7f10792465a044c4d9096e267c3b586fd01b1018613a8d208037076c0ec801b01d1010e02180610c96292c29b808880c301842ed8089808602144fa807b0bc602244e08a4300c2010c05f808513ea00941a8808d0a9620dc32c825d11ba28bc1024089804a0224021807b138217345218a3b010a27d43eb8061141e0d449348569068e1274830843d0f82493408485f48113010c04289f5015a01ec04440ad8e3e2e42044c9ad138201845078043017e28cc52180890d4e1ab44a080d904621e749f3408980c2290c38f808513ea1f5c02188670bb626f438b40618086565c012808513ea010c32b878f15ba2d9451d806106a227045219553031a0f1408f811480c302144fa95990087010c4e080ad0ab600941a8808b135a055c7f48089017e28741e2829316ca0a5414d8725102e4f04918936b25a2467c2e38a2900c2127432697731e05010e012835101163fa4960804281671274a234043815a1ca404289f51486010c51d838517aa0cd417c8c350e5a163a021c0ad0ab600940458fe9135a022405f8a1d14660d4445786bb008502be3eb90a28087000c7ca83c525721214021877904f60e849b586110fb502b6012835101163fa4960802506a2022c7f48a1d1f2a))))) (q (q (q (ReplayFast.packedGroup 6 0x483c973865f032a13a40f384750d2201d455d80fd2c664daa0cac195003508c63148074845734e4b3592768433301414e8b5081af3e3406b91d71d45083610290f70411027612e9057013a43dc41342018f82167c3df41f994da08120f3c7cd089e2c1a0ebd56f09b907468bd83d2838f1f3490741b78d9e0f120d8c6b1276e1c9c155802d028a1b620d5c7270f9261243c28a2503621f0422881aa83633a9c0d5cca10b1504b61c79888824318743088cdc810b06cc4874079801a248461c4019885a0eb2006c00d2efa16dc012800d00f60484037879f00f2565c03e812d003201d430e8085036e3ffc569412d80de003403c8c8f113101e6012800d00f61734037879f16821e4c0e2807900221874311989720e20e644634079801a01ec01285cd038a46bc00990712926047c0eb400d80de1e7c5a0876f038e04b400689a300fa13dc1e689b90d8212741698aeb00f214c2006c1c7001a4e640b981c700de1e7c0968b410ee61dbc0f380250f2a3d740fc81aa825b071c0d887cb0cde01bc34d85a1052607440e3802500de1e7c1a88163025a186c97c8b8a838f0094090806f0f3e2d043c981c704021cec0e88b8d1756186c1604201838e00945a087930ee61dbc037879f0f2a086420f937b0a8607e600881f903ab187407e41c784020032096d399001b07540378025001a46ec337842d025a07442568ad0825b46ec2168b410372048409681d500de071c0e8c80118f1071e0128b410ee6058c95692cf167d00360e8802500de1e7c3ca820d04560034201909b038d08ae4f497e7149908360e8812100de1e7c50a97e71259079e8069162801b01bc3cf81d503ce08ac5a087730782083400693f284571e54115420d823e079c0ea8b410f2601bc3cf879501fa186cc4b8173041a08aeb18807d1d9908365a08793312e42a49f941d1804a01bc3cf8b410f2607441068219083e01f40b9836918f20a4c5eb420d83aa2d043c9812100de04b48dd9175037210b4396822b041a2c6457494872d8e2952106c759255a31e418d91a5178d074601281d516821e4c090806f0f3e1dcc3b781d1025a46ec216820d189a4ab459a422b804a2d043c98adb255a2d72106c801268907463ca937b083e07440fcc91d0d8107562589367024201bc3cf8795142a268c012807d08060f344758e55149904860d6806f0f3e2d043c987c914fa04840ea80fd0c2e00445c08d1b03ce0bbc1838b2c83ab4874c198a7d0f9201bc3cf8b410f26184c30e80111702258c0e8c79526f6079c58c41c796821e4c037879f046a100a090ca7d0f920094037879f0f2a173403d81c5038e18743108011235e004c838812129262324a538350838f009403d8a7d168217340e2879300ea071c68d9091089a0ab4b4791050f6656a20e3c7c9069e438400941c58f1e0a0c47189490bf107063929318836f009403e8b52834f07040d381b701fa30e40128b93063233e40698beb122e0e7440292cf220a0a74216811f19de0aa453e8c7b19f616d490c93f316de15fa0e0caab19f2069c61c81b701fa08fcae1845d19f610b423187c92f4a483c84883670e5a337406c98e1126632ca0dbc1a7187219bc8dd9175085a4ab40e08cfa834f4d9c0d3831919f2006c5f5802517260e742f180cb019a60cc3e692cf2e7210b490788391d2d069e012831919f6006c0d381b680371f349739061087a2bd4069844f0d060764aab801a836f33e43e6802517260c645f58917073a4b3c10686ed085a33bc06c91b3241e4f043968cdd0e4a405465941a785265c62001c003272106460018b86831f000c40f405f8006017a0c6c0031825052600187de826b000c899411b80062eca063c003018d045600188028227000c441411180061f9a084c0030fc103be001883e819f033c6ee40c989ae26a40a88fc4810b588cb704059825e0f0a00ac059002a0214060c9211a31021602c8015010a06443d08d0d004a2e7c3918b29053a1c8465c8d17018200945cf872316520a7468b87b32b0103067418cdc816b3414aa18c40810b424c0428921190d021653b8025019203043e487a1173e341406c8b291a2e310435680b5010a03bc66e80f917ea034c1978ab501da32e207cc39d0a2903b60479450816b29dc6828025173e1f2465a8cdd15f225041498783016a0f12064c71f144a1f2482385d3058e032c0e84015802a03b407c8025196e2fcc03781091a16044406481151a05042601283fd173903e601280f916d200441fe8bd081f3009407c8109172e5e645ed8b98821303e40848bef01822f6c5f84109819203e440282930236004c67e806f0f361e7c3c986131a0e335c0db874081f301bc01280f9168a4b4c5728afb1d422fc207cc0c900de03e496993450526004c0e2872317c25a3c88298670fa503e6084802503ce2b5c3cd8afb216d03b600a802501f2004409a872100de03b4b47818c81db46bc03787c901da052496998731626044c527414999ae044c55740ed86ba01bc0768149293e2c4c0f38cd681db204c18788cd31e203b406e414999fa07e45904135804a2e740bf806f00f6336c0898ab30f3e186c3098a27101e340a089d4e9210d00560128015026a044c01093fd02921f24197893916d231f454294e918dd052609a80150226399415f4113826a00543ca80250022044c5ce8d0b00de) (q (ReplayFast.packedGroup 6 0x22040fd81811b35046e73387f710e200d429287552ff60314b4c99288193013cc09805b1ba236cc6f28d95006a0d0c10d811b1c0a509c0648df709fe160409a4249835e013c077981305a61ebc19a82331ba236cc6e3824909fe6274064926d1c0a4a846fb4249809e0b4c3d781af066a08cc6e88dc7067e03bc6d980350f525fec3a98e05059e2a7cb4342338f1a1e2c037913c844706bc02782f6835f03bc169804f05b6372416d8ddf00de26ac13f875504660c6411181af065a37546b583430e2108ce3c5878d1a721ec43c787af0f225fb41248dd70afa2ee20d7c7910f161e340b78293089a06ba111c2db1bbe1d543c5806f0f221e340b782930f1657340d7c805181d03be07782db1aa103be1698d5d00de1e2c3c6804f1a9e356c3aa8d39132a1e440b780f30f5e0bdc6a481af2cd60a7419d98871ab22a7c1ee85811aa6351c1a1821b01dd07e66d782db1bb5075637e8548835f352435f8d5481ef013c07b8d691ac60c6c6b34065834201920c4c04f05e1061e3be932482ef1b8c06c41719afe1b8c6bb41438f1a1e2c27b84d881eb00346d18187010d036e1a082c92f61028628f85171ab5013e0508781009e4464050843908d2119406d817502e61ec43c78791019e055cb3c81bd03f1036e02780a10f020fa423283ec809f0b4c02740a1814205dc02787810efe0b4c1f682330c110286027877d0142036c1ac40a18142013c16984e722b50286027877d014203fc16980dd09f61bda050c04f0f1e61a400880a100de61ac0ea8dfe81431e0402782d3165e61a43d887a90d4a0044027878d0f161e3c0c4923114360bac6d086b5026e19ec687404f81421e343c58171009e0dfc00380f507ea1e2c3c687eb0f621ea43c787af0f2226740ab8807028505c602783f51bbd050e72987910f1a1e2c0b7878f01121fac7d9404f8f62473c3c5800d01b202843c687a90f22050c003816f1ca605c40d78d2118a632d404380811bba026402797ad078906be0b8878b0f521e4437e8d2d18ba32d4043808115023774c2f9295013206ba0b8c78b0f5205c437e822282e31e2c3c687a902e1050e3c5878f001a1e343d48ddf028609ec0b8cd2102e2314a0a1cddf0f1602843c7800d0f52050c67d82239a5a31740b8ccb507f2021a0a1cddf05d61e2c00680d906ce3574a25875d093a1464082c535002103d6040817130be0d92050c395014205dc81640a18f521ebc3b180a10f020fb41ca877f179e1822064cdfb1aba0044c4e918d0a3237b2050c2e105b20d541c482df072a377492087810efe36ac6ef806f2ef2617c06e985b02ee08cc1f3404f85be617c3c687810f161e3c6ef80890b9248e2008c01107f61e9400840238d560dca008c00d0ec2004401180a1009e2a443c680c90e4e03d45ee8805052663144d4892f194631b405082bf190e3b14b1f932f093a42b406c40f581420afc06480231946041476280f4820b013cb1d8a908193028415f80c918422c24a938b0901420afc0278a91194604141448bdc820b032405082bf1612008c23c8105023e050c1498ca3009e2a44636939301a6479c762808d0ad24cbc24e815e8287028415f80c918422014956832304462f72082c285009e2a440118c6d07821de4b1d95d3190e06cc8048ca28047028415f804f15220324610814317ba00440108b0908f24ab49f9842d046e008c08f83c5052632f2011c65b0412080c04681cb24320ca417c8293004604120a1c0110e4a050ca87880482870364651804f152200440108b0901421bb415f404f9946050c1ce80c91842028415f92b918f6013c64895c300f62c22027c143073a4ae463d801103c20f0408f804f18da09d4a0f826b190d050e05082bf17ba573465182f90286587c06c414381420afc0f08bdd0022050c58495d3089a5734651826d06160be41d792e112f231ec097825484db1e34396872f0f8a0364357826c8287032461080a1057e570c0dc8c90819324545ba80c9152209dc63d80110f1a04bc882814317b909de008891516ea0a2c5ee82771612032454880a1057e0a34636808f051e3b148829203023e48fc648428f994624545ba828b17ba0e7413b8b090c96173c1e09739023e165a146d4a7009d0a2e3c7814384ee050a142d10517b909de65180a1057e0a1400840c9802203245ee827701a60084393828b01922bd45ee428b81922f746438ec5172258442e18c7a8193028415f891516ea0324584801119460a261ce83c12e72201408f81b305261bb406c93c12b7a1ecc39296348193328c48a8b75073a028415f82770782201408f829304a20a141fa807b01910a169cc891f1532036213bc91516ea4da45ee82610fb2328c140827716110a061ce862d259d09ee006892119dd09ce0128163001a09cc5318269078a0a7472a8b3a84e74194134c26904e600941348079001a33e455380fd047e055c885826f21b909ce006907919f109a60128163001a24846958c5b159a298c11f802502c60034882890f2baa303212ec57527de12749d88014846b1a3c11a91c284a7328412941d58c2e0752129c7232dbe45e2123c72310260bbcc19921d071e026c2098444846b16a425a41c78d521ab469b4195887a071c0ca826304b210f43e692e70f7e113c2454195ad1606540f3c07b00350656832800d087a08dc3e680250036) (ReplayFast.packedGroup 6 0x38aa025c00d00660004027878b0f1e1ebc3c880fb034a0ba481c808325b20074025833b00be211482c80f680bf1ebc027833b0f621e343d4878b08c235d46bc8d7d000a1afc1908b3680b71fac0c984d880af00cc00087810f7620ca01ec0010f1e1e440d18156806700cc0178001010237746ef8001009e1e343c5878f0f221dfc06798110216458cc4f808880630204000402f9bbe00440188011006e00bc6eb403780021e343c791e4806700043d887810f521a9434d80fb179e122c1b183e4806337642878ddc805f146c6ee402b801a0542000c001001f013cc4f4001812e0fe400780010142004401e8063005600bc3c580310eaa03d2018c78d0efa1e2c6fd93250fd500be0158097001e00040508011007a018c3c6878f0f2201cc0178d9f1b0237eca518157253e02b4085846d1b2214bc0c08142805f1ec43d4878f0f5e1e443aa8da308c2370c94f810b111e3652015c0970002028401e80630f1e1e440158dbf006236040ab802f03c207ec6d78c191ad900c6018802b0f1a1e2c3f58dfa8063018c0508187002100be02798130f1a1e3c3c88157015a07840fd8319019235b2015c0a10022018c3be9325007a003c3a98755012e013c00098130142018c3d887a90f1e1ebc3c88dc31c0a00ac3f68e3500e235c4019811b08c100ae1a0805b0056380c2c2805f0226379410e83db1b2900ae85e87a90f7645341328dc6801f013c03182f507ea00f403180a1000200ac01783410f160fe423e800f006200d60068c5c801f1ec43c687a90f1e1e446cb8da300de610c6b994a3015a0c64007912131de3672018c00d0f161ec43d4808704861a94696402f809e604c6df8d99006a00dc018802f1b7635940bc9887223e37046de87f70d1a16048dc403580e21fb43fa90c3108e23b46dc83db1cd2362a017c78d0f1e1e440178033006e00c401a8d771b7635946d2815902ae07dc056838322d500ae027806305e2025c031878d0f1e00ac6e1805706320314056806f308635da062c063012e06846bb80991b81015e04b80630056370c6df804f0002604c0508011007a1e343c780db02f2068488f8d770a6a14cc3fb803300ae122443897fb09be03148c940db8f1e1e4403798431aee055c0f081fb1aca032601892991c6900ae02780013026028401e834100560dd40b28842805700f404b82930f161e443388001014200ac03783f930860f12015c78d0f220c645ad802b0f1619c414987b10f521e3c3d7877f01924b4c67683f901d228e4094846081931e2c3c886710f1a34e406480db00664f72064c78d0f1649dc69c4097809e018c17a4001814200040824095801a021a000cd5b007a00043aa8d5c800300f403980570192350c07780631a960d046ad80f301421e343c78375108221243fd8871012e0a94000855b0abe45ac8d68d588003013c3d780c90142356c01e80f300e6350c02b80ef00c6352c1a0837510821fec4248871012e0cdcbdf8095175a16040008d5f1ab21b6ca1340978f161e44338878d0f1e459c58e8b3d0ab6025ca7485be81df1e3418c831d185a3532064cd5d0192356cc438d590b0201cc01e80631a960d0407980a10f1a1e3c3aa97bf06ea156c42198ef10be12246ab86e330410326039878d0f220c645ad80c900c6013c1fc82f48193356c01e878f0f224a7c6a28d5d0eaa01bcc2140a180c6013c17884ff0f1a1e3c05080c91aaa356cab784891aae142c6ae40c98142356c28b8d5c814303240778de7014237ea08dc1fb02ad03be06484ff01de37c42898dfa81df1e343c78063009e11c48bf40c9935601ce0318188807b013c6e68d4f0192013c6e68d4f302603bc3f9882300c6004401e811b00e607846e481350f16013c3c6877d1ba24c9426c4135809e06640d08dcf1b1a461c6cd40738236013c6e68d4f00c636dcc09803d0f1e1e440ab804f1b9a604c6e481990342373c6c68d9b27e2083c22d80728237013c6bc80991b9d00f607787ef0ff6013c01e8d790316373a01ec179009e1e343c787912946055c0f0811b1ad200c401e80931b96156c5d2411b82f21e3c3c88157009e59e40fd810b1b3606046c640ef809e1e343c7879104fa372c0778fe71c6a01c488f8da91ad200cc0bc8d791b9202b4a518157014e2e92077c04f0193148c6e7406385a6013c3c6878b0f22018c6e68dfb02de01bc06481f901de0a7469c836f07ea314a077c04f01de604c169878d0f16018c6fd800709fe03240fc8fe70fea211c16d8dcd0f1e1ebc3c8823306762a7c1fc87ff1bc63604865815703f6367a064cddb00c7013c07782d30f621e043d487af0f2206bc11180c90632046c19883f5153e0fe41ee8427026a37446d98de51b2a0c8410d8d7103ee07d4230817d00c504d6027878d0f161e3c3c8806f0ffe136409a8d8d1af206040ab81f31b3504d63c6878b0f1e1e443aa8d3918ba59ac6d68d7508b2055c0f98d9682370c6407b811b026a0fe43c6878b0f1e1e4426c87eb1aea425402681591b2e042c0c08d88826b01bc3c8878d0f1605bc3c7829d1a721d541fc83dd0ffe04d426c411b809e37446d9831b1b8d032611183f5044606bc02780ef05a61e343c5878f0f5e1e441248a9f07f20f74064816f1ca601bc11987ff09b20cec09a8755023631746ba8dad08b222040fd8d96826b013c3c78d791b1a))) (q (ReplayFast.packedGroup 6 0x54018800f1a1a346438580131972129c9a98d168063004c65c800f1a1a129c14980310e460e2419d808d0ad616ac3b687d51a09012e68b800f1a1a00c40098cb91d0606fa018c025173e004c65c800f1a1a2ca414e83bf078a1ddc08f86c5093a12ac9268cdc801f003c02581ab1a3200c468b404b9a2e003c15987270096138c68c404b801e00c69cc80d905661c9c397942905f20cd41b387590e0a0052007c00f004a2e7c594803117ea29f468c82891a2d00c6b27800e8027004c0188d188027004c025801500ae343438580250dce2e7a02bc01310fe003a009c00f004a2e7c009808b19ba04a400a84ff0f2e3eca009c013002a34140188d190b6a048466e800f02963434010898d165231049568caf17d21a3a018c0012d6e003a009c80f001f004c0068031156a016c0078bf5290e5df466e400f80ae003c00988970be1016e012800f002600343e88b9e80af003c00680250b2a2e7c0098a77001a003c2ca8d0d156a0e6420c8cdd025e3e5424e84a922de0042027c1550021003e007800d00264a3405f404389520042007c00f002900f69b982bd319500de15e81ea801f00f403d80310086003c6868037009e04949ee8b28801f00dc02781252582000400780310086004c01b8c410476013c092803d0ca2444c65c81f1011e2ca4393916c809f00940188b9f0087188c5048012807b00c4012803d001a2e7a01ec179006e0094117803109fe00343cb8fb319b900de01880130d0a2ad416194a080634a34009c0310f42004a018c00f009e00f400980570e3e003455a803117ea00945cf800f03562ca405a81b7023e04bc092958719ba010cbb080372ebe32e44ae802d2afe06cc87f4057801a00945cf8ab5001e004c3a68d0d016a41bc1a1805719ba04bca7a816880af00940068ab5001e343468b80b50d562e7c009805716520a7412581b680af2ad4837842d0f92424400a893901b23a5465c404b80f62ca2022c29d069900de12b871f099e2682018c02500622e7c00a861d169100c6402800d156a00c4686829d1652005403d8cdd02423c92018ca7d002700940188045006e2e745598bf312423464a748cdb100a0a4c009804b00f605fa025d4a727d500de025800f006e013e0068c40806f003c018802500962f0453c8b57073a441495c811f024a00dc03c404b808a012c00a8921156a1874afb404b847e005472c89210b6a08fcae18695165201ec09040458062012c0228a1e8097009403a8aad024a0882022d079007b0034682403793d610343d14033884a10a41cd81b3105a0efa018c00d0182003401889211a0900c60068031002a16d422695d30ebe3584a368033047e1a4c32f945f1cc21832019c3fb156900c60078921188100be0009010801f41940068e55001e34644a7800f1a322fd401790931a1900be59480251faa2e7a007c0150dba224c396800526ce4c54682400793221ac435984d50d3d0016382870f01b1000600380050efa30940038001000a013c3d487af0ed20204017800f0f1a1e2c0188dd31bde37f47028de10eaa42041748d390d7e36d2018c78f000e0004002804f0f521ebc3b48081001e1e343c59895096e02246e887531bf500be0008007000a14a4aa8800f0f621ea43c5878f0f5e1dfc040860b0132065c6c38d7f08c242040194007805e0014000877d000e00c417186f4800f001402787a90f5e1da4008800f0f1a1e2caa880071bea14246fd400f800a013c3d487af0eca003c00280010f1a1df43c5878f006e37fc04081971bba360c17186f50fd500de00280010f1a1df43c5803c801f0014000878d0efa1e2c01b800f007b37fc00386f505c6377201bc005009e1ea43d787650efe182cc3780371b42089c00080fb0f1637fc035878d0b36037401e808100b500f6002877d2f3500de0028e01009e373c6ff875109fe364c02e83450002083c01b85291bd237e42c3818d0ac606446b740379bfe0014700878b1be6554436f87a680671b7c06c4031806e0044002804f0f521ebc3b487b10f1a1e2c3c7800724da38146e88dfb1bda15cc3a985de800b000401982e9000a02646ff800d0066000401e804505c600c2022c099000900f6002803d001a00042948099009e1ea43d7876d0f1a1e2c6e780451b61001601e800d00660004027878d0f521e2c3d7800505c6373c6d88dff006214a43b680459bf237a43aa86bf1a7100c66e08dff0efa1e2c6f986f702ed00160188005007a00043c8878f00fe00cc17198110216009ca5180470f0221cc5e783ec800b1ebc0278045067600c401e800d006600043d8878d0efa1ea43c5878f08c2001452682e312764c9489e40458f16003401880870f621e343c7804b00be018c0228d750d7e473c3b54045800201143c78791294660440cb802700ae21ca031c001007a00cc3d887a90f1e1ebc3c8846100ca065c6d181831b29012e000803d0f621ea43c787af0f22012c2309811032e0dda02fc001007a00cc3c787911afa01940cb8d9d0306363a025c00100660b8c01e800d009e1ec43c6877d0f521e2c3c787af0f2214a43b686f701120364352806502e100c6018803d80660fe401e4005809e35d46bc8321000900f60258011001a00cc000804f0f621e343d4878b0f1e1ebc3c882e925b21b4c19d8fe9007a1b246ba8d7906420b8c02f8461056e) (q (ReplayFast.packedGroup 6 0x561403388570d7a3c64a12808909f901c6677804b00c20d5c561864d004a2ec4042922480b3128c02c406b8716513a02cc00f009600945d88c0500b22b0c1ab806b20b6047c9dc8cee80b330146908025176234dc83880bb166e05a43e4872101f25a3c0e380d88097032c3e680f71586196c038804b01d20164130934f24e619d4106405981d2027406587cd01ee2b0c32d8cbf00e2301402c8025176234840b49103029e06ccb6485fc81ef03a460280f71a425df406b40f7819603a460280251762027459b805902d2195c0f0923d1e32047c007887903764c4488140cb81d2301404e8b3700b234e422b80251762332469b817f1586023c06592032e7214dc2bd81b325b9032e04e80cb2ffe3482074c09d2bb503360ca8eae813b1f340ab80cd1a4203dc56182af0139035e01280e9176103360128bb1180a0e7402c80cd00c20484561817b01ad033660280cd158600945d8807b01d3521c67740cd801e016469c8c05004a2ec43e680a1199216bc69b8a950af603642b3808d00f62084677818125de595432f8a3b03660ffc876826325d20be4b6e40cb813a2b0c22b817e813b00940438bb1024a02740128bb12bb6056204ec087004a2ec409287cd02a2055c60240599a6e115cc1985e3019a032c0de894f180a016404e817f04a642e42224059804a2ec456181bd001e178c1ce81bb269619bcb9c8b3700f603a43918cef0cba0164149812c81df06f40074037806e117206bd2b919dd018606b81c90096314c0128bb10c9e58ec33c92252e06018460281b3028204744029103085a0a4c17c920f0f8a60242cc929481af012c62980251762193cb1d867900c2301408e842d286a34e406b80bb02d1035e03d9071166e5a34043404b804a193c07b80ef0216348402580d720e205a2085c7210fae01c2077c04b1a4203560a080ee80970354012804a81ab193c067404b8c9e2ec466481650baa012c60281cf24665b3c09e80d48097096407b8d21021634e43278385080e11dc46f842d12a6012c0d9808d113e19120b2c5d5010e2ec403d8cef025205940ac410b8fae042a0b2c64f039e48ccb67866b2556085c49140d781ae03be0698c0481af021c69081650b9e2cdc3278bb1081e0e740a091af11fa34dc967842d07ea06d402d80ef01ae07241b240d781ae11dc84a898f11c9058603d8cee81ef115c6298a1718a6009459b8bb11a6e583c1408c04815733bc342806102c2314c07b9781001e1f2c9a5865f0ce619d483a8a7b04c2195483a81b3040602ac102416188ae4c040128bb102c2314a0a0c5b7028228ec0b28659029e05f20a0cb3703c2314c0a08bb1073a20140bb841508b506068e18cee82ff314c0bf826101f61cac1278183030230120c1c43d07a222d20c0cc5302fe03ec395824f04ea00945d887cd1a6e2cdc20781df072e57c4216971282ff34840bf8b9102ca12c451d417f81a63014690802517621ecc3959105023e0a7c51d817da47a05920a7c11f029e44145d8417b9a72332420781e102f605f429b85fe82fb00945d88887093a529c4a6417b9a7233242d7800f037605ec999817c82f712740bd808f02fb01ec59b417b940207ba0bbcc5302f22b0c59b80251762441408f81770f921f2c69c8d2127e608dc3d6817a82ef2cdc6648c53086210bc216840f13061efc396817d1a724fcc65781770b66168c0c7417da12234dc65f85ac82ef0dbc44a4169966e00945d88d3902ca28ec34281691586196c0698c05220a047c0bb8c5327e608dc0bdcd39166e314c1b7868501a608240468cbf064905de12c84070d960eb20b4c025176233bc34281e1025e05a41ab95db0f9a301486a800f0cf234dc65f83fe82d333bc0128bb1025e2cdc69c81eb036605a4aed8c0521aa05c6432800e82d3570c629416599de0094b4c8bb082b344146024151a20a05420abc43d032a24120aad56920e9042e391810a82a300945d8408b98a6022c69091bb0cde10b4256408b804a2ec40458cc902a21ddc3bc839b073a301422681552c76109caf5800e82ab314c342835708c6214c941871881171a1462980251762156c8d78cef01162b0c1ab92b9025e4a1c231839f0ffa513a045c025176246bc6779699147605ccb4288590d0a150c1cd839d0116301403680d282a3314c0128bb10782047c0a8827b00f6173459b94932b862b0a0a8ccc9004a2ec42d792b9158624bc0078a952c7e598c06c41438e52195c1d780a700ca00042688f228273003467d413586165d6a03fc07f2b1102ee4029105052602ea095c275001d000600081d0824300040bd411b80020d6a08cc00103fd045e0008abe822b00045bb4113800204e2085c001271d04160008a5881f70004c6240f780024d6207ac001025503be000811881d30004bda40db800245da067c00115b9032600091a6818b00045f640c1800246da05fc001022d02d6000914a815b0004ace40a18002407204cc00128b9025e00092cc81170004a2d408980023a3a041c0011ca101fe000917a80e70004141407180021ed2037c0010f1101ae561835720fe3012032c8cf01a5018e60782ad17965a34576405f804a08ac374884f0e5e1b9c69b405d8c9a003a02dc0012af22c0a007c921001d015e26084d51dad012e1028fad066d00c63828010802b187c00840138ff60452007c00d0096) (ReplayFast.packedGroup 6 0x8161db85b0840303f403c906f0035059e0b3845d02f907fe22e815883f7060c0bf969902ed07360e6800e83a7074c3949043252a0b520fcd39901b107de1fc8094801b0034bf8404b801a012a01bc00d006d018e006806280bf003402f41f5801a08620d3c00d034d07ce006828883cf00341184049801a01220efc00d1335059e006816683b3003437441d1801a211209bc00d026d072600686c881cb003407240d9801a03620e3c00d2e1906fe006966a837b003452341b7801a4cda0d8c00d312106be00682a6834b00344d441a3801a4a920d0c00d1d5106660068fe8832f003410a4195801a2b520c9c00d11dd064600688be831b00344b94189801a2f2a0c3c00d1895060e0068cb283030034588417f801a2e120bec00d185505ee0068cd282ef0034661416b801a24f20b4c00d153905960068aba82c30034567415f801a295a0acc00d16c5055e0068b5082a300345c9414f801a2c7a0a5c00d167904f60068b32825b003457b4121801a34b208ec00d17c504660068aec82230034607410b801a2faa082c00d11fd03be0068a74815f00345704087801a29aa00dc00d15550016006810518b604440438c0d003600340828c5b010e303421e87cd0402042c057800527320462002c00d020a316c0438c0d000a0432043c00d000a042c0828c5b004a058c566840f073a03bc043811d2b2e243400781bb080e1b2c20b40ef801a00940b18005022234ac0828c5b159a32ac0774111aefa00340828c5b023a5a2c606410b801a041462d87cd000a2b340128163006e044414e8b3b070a042c1578275025a021c0078c0d024a06ec83f8fb912a504460068111025a0484606412d801a0414b458c5a8223003401b810518b60014139811103ce303208ac70100210446012880502c5042e0068005006e01ec1394105801a00940b1810b089a0ebc21381b3000a2b340888d2b047e04144878cf8820b01ec00681051a82001456681111a56570c59d4105800a042c22697a5286a034408d844d286a034484887c9075e109c0d581050c7a08b408a81d8822306e408540bf889a4af418787cb04ea0ebc213844f0ebe401c05f8c1082170034606812d001a30340128163000a2b34088800d021604f403d8b3a827b00340028acd2b8629f46a0410b801a00940b18c0d073a00dc08596831675042e0068c0d021604b66958121aefa0476006802502c600145668111a90e33e2085c457000a1a1403d8268800b00340128163024230341ce85b718b6042c00280372d06091c59d410b801a042c59d85b718b600940b18121181a0e741df829d000a00da085c00d1a8204442db8c5b1a5600940b1807b19f20014b4c810b006d0446493800d023a29dc6a08111167608dc13093f318b504760068121181a00940b1811116763f5401b4111801a195401281630242303450b8c5b26020472085c10b00c2021a002c005001e04840964005801a00940b182752c76193c6958c0d02220e74216813d167629f46a0836f077e4414149811f2cbe4fcc0438237029619f40a787bf2bde1eac10181cd09d60044002960a829f00341fc8d410e5a381c657816b0b5e117c668414b8f821f14ac187ab0e5a13ac9e0930f02830014008413d804216240d89848825b189409e89f1001a189409e802119a20c64606812d022210bc69586bb004a058c1ce8d410b5e0efc882803f023e02140a09171220505060d982070406023411b92030c4e5eda09ec00d181a04b4088842d1a5600940b1839d167629f46a0836f077e4414149811f2cbe4fcc043823707f204f43d587ad040608a4bab413d87f21efc1008e74825b00343e587c714ee2cec1798d4082430034226802502c646ec69580d300f633e4b4c84a3010d0446207802502c60444006802502c6140c4028b3b14fa0a7401b4111801a30346a092ad08ba2cec11b83ef0f660eb2085c011244e052a07cc725097e18da07bc679001d03b6ac1800e81d3173c007406f875e01ba06bc8290221004e009809281ab244c185885c819744341fc8399136902ae09f8c22813b196c0e58404811714dc044c63f001d01c61b597ae80cf042441d406187321ce202cc4a50021012e0b18ae100ea2d44b868a6b170a012433895050b5e15ac149849d0dda057a01bc059010e00945d88061158604940258c53047600dc0308059010e00945d88ac3024a0562030c067180a593c02c8087004a2ec40308d212d320582030c067180a018400787cb005e01ec2bd84e10301019e033977d0155019e02c80871a4200945d8804b18a6018400792ef19de019c0a091af0022187c121845d22c25944216821f1a71019e02c8087004a2ec4030800f1a424bbc0b0405980e241c4025806706ae2b0c0388059199234846298025176201ec72e8b370af601ac543950280e3019c0258025176233bc0388ac306ae04bc48791050366574c602407180e234e467780591992019c690804b00c2003c69b956b01160042042c7b30f5a15fc1f7407180ce348402c80711586035467780711586018400785c30f9201646648d370af6406c32f8afb0f7a1cb4723407199de01c40128bb1025e019c0f08059220a3014082865d0cf2537a038c0251762016466480671a42012c62980ed166d019e4078ac32efa035c0dc8c0480b3005c02c80610c9a01c48d785cf09ea)))) (q (q (ReplayFast.packedGroup 6 0x6d432d81cb0356070404a81d320e601e20e9c09500820094977815901fe01420d5c0250082072c32a8659036a06ac0e980ab80b202aa0e9c7b300ca1964085815107de01e20d5c09d0356003a0e5c6550f6601940c382ad00ea048495683ef02790706bbd81fd205106ae02c93b0800f1e140034143830e4fcc090410186de075443040ff842e19c206ec0751ea2054206ac17f041e0efa069c0092c9d030e956814e8183018411440a38012034a04ec229034e27a204dc5c3001d019600480fb01a5003e0d3814e80130014ae981b30382573417c800901361cb4a2f865f00f60272004d5cd06160c2417c95d303960ebc226800f0e52029c32d80db00ca050c0518001018200240eb40ab84524ec2052c49d26061ada04ed0752c8e060a004c00f006e001401280d50012615c3e24009814202941c18009039602ac04e40a581fe0d7a04dc00f006e30d4002400f8e4e003c04d82b32b9a517c17c80a527820362052c72d2852001204dd26b013607e40d5865f000a029429e932f253a04e2052c005035600840bd872f0409026e39380fb23a2135426087b902023c8a007c025004600840e081b51596003c0e9820b0f7210a421383090f0e0e6c3c280dd043e026cc058207077a030a007c1b503820924076800f0f06125c0524205804206ac393817b27320acc06c961f05f2081419a904706ce00c43ac40a58e4e029415592a70dad09260e081b50445091e09482ad0c2a3eca119d07f03b207c20ffd1050239076608c808f02390726b9c800482e305fc092816882c71aac3629353044e06fa074c0e9033e17da08ac0d9022a00da067c03b02b200e40678653248d033e3ec8bc900921a7413387e3039100ee01c80af008219c4956803b085a508a05bc7cb0e5a5a5c3e1403b807601044a1403b80ea021c01c95c3015d00e6043803902fe058c05b803b01ee033a01dc02302ae06ecb2a803a819f008c0208671007205fc0958075273200dc0a280cf0a6e221c24e81b1033e17d2067cff3043502de0b180410ce200e40bf80d92c3e076417c98e1025601d42d7858d0eb609340b740398046055c043872900721f34067914900ba05440dd80b68073036c01c81ff02e108c60a280f7001d07fe0ac8075008219c40118157010e637c0dd811f00f60664bbd83f904563d3201cc55b004607fc01c807502560c3c0ed41ff8f9a033c02e98e903b6111c3e040398046055c0208671010e47740d9831903260564892823f23fe00e40ff954300e210c41b890b50b521a4c32f8661028a1822008c5a7002108be28e8010845b127c008422b8b6a0042114c6110021089e385801083b718940ed41dd8c4a0772007c641001d088e321800e843f1914007421b8c8e003a105c67f001d074e33e800e839f19a400741c1839e003a0dac64f001d067e325800e82db192400741458baa003a086c01d0289015602a820a818b0104608409f8cae070204cc5d120d501de1d38a3c80a302547a889348047008c028864d018a19e421181b5244a538c2a681d280a3008c06d80410ce201ec0288f5d013201b4467881100ed0266007807b02a2170c772802301b601d400780410ce201ec0a880511ea204340438159047e3d74002865f0d0e01dc04c862703da023404f84f701b24abc732816e813f1834303816d28da175c05284c70ae902668fb932f03660364a3884f70c0e00dc3c3949680ef001429b9045265e181ca2680d90f0e02646124051801e01ec0a885c30046036c03a80410ce20144043819f0b6a004410d8159288217a42f5865f093a066404f8537208a47dc296860d0c0e06cc03b816d092e029204fc65f01b61ca412e90b1011a027c3d691ff0f82189c22882711efd086e973810d0cbe421404a419f810e008c06d8075008219c49f181590b3a4b9c396865f033d014603d81510046090400740238082014401b821b00ea008c03d817f000a003c33885af036258fa011c023043601d40bf807b2c7605440438f652812004210ec23f2f6d008e020867102fe0014028803701b205bc011421b82fe001413a800f0a7a014410ad675006d01460fc872702fe010433880050e5e01ec0a882b3043601d42d798e1001e4cbcb0f853705f21cf4746833900a2023410a421b808219c400282198e5e09d4c70800e807701ec0a8401384321cb444982190ce2001439987310632071c0ab80750ab6064c0ac836f06460c9401d92ad2b864fcc21882450025086618c81c7000a19c40ab821b02b230d401b87250431086e03a87cd186a00dc10d942901b20ffca38865f00223d74846421b986a00dc8d780110b6a1d5c461961c84330dbc38c86a7177d085e2d7817e80471cbc01140338772065411f906f08c610b41b3803305f20014b0f80d9273200dc4298c34842b46ac9358036833b05f40bb816928c206720d6c3f70129067691b842d02cd046eac2800e8227057c11f812c81a310b410040418f421f240688a7d006e046c089804112660672020c0050082003c33180d90226553cc70419d804a060408e8fd502fd044ec19921d22b5010633c80410e421ecc3e4943514961234a6a8112808334543e4876d008219fc8ad40418f9234543b6804128690346068811b8f920672068c1ad01a61f2422694590f7e034408d40db8e52036a107c17f053a0602106c5ab0021) (q (ReplayFast.packedGroup 6 0x124af4853d003e0672024c009008202fa023c007021501169af80c8807756f406c4029ac9e00a400a83b9000e00ec02080e4807700a400a804101ea06e40a58161006a04840d0806a805300541dc80070e9a00a4aed81b9034e128c04a8199026e3ecc30a81428053576c003814f02be00540dc813d0226030200fc183025e05a200ac025003e0054043802900ea08f40d64029800e005401d80290cbe033a01dc16d039e491a014c15502a1007e00a800702a25a2c43192e700ea197c34884071ea1005600381590076197c0a88087015e0ebc00a86712b860dbc95693f300ea10b40e79075036607942378428802b001c01d865f02a2021c00a801f046e08fc03a8a77039e00dc1d190750b8605fc0f19558803f11742168e6c802b001c01d865f02a2021c04a8199047659a40f88075011a012403480b3039d004e0a5822b0279002e020829d0025001e49085b7001601ec003801d003e135471383a5002a011c026814d0096011404f80288097002c003801500a60572022c13704de5d7c26a8f731c4a08bc0e64029aebe069200ac00b000e135492640078b9a001ca49800b004a01140258007247e495413781370052015438f80152ec202a202ac095034a3b54712817103ce065c0c596a080530054005800724aa012c91f813704de011445d80a91c8a3eac9d587b3034a62ec7b5401580160114013802902ea0da408b400780161734003810f25c2001c0228a72800f012c005802502a621fc025800b004a054c03d85cd002a001c0374015801629f408f80151c7e407a00ac07b0096025402280250326018c0ac80750ce2090c00a96a08097012c022800b02e60da492680571c19012e83885cd008a002c0b9836900de01ecacb8025023e0104bbe8e0d07360f0402540458b9a002c544807c8017009400587ad20c6002c32b819f0cb2194403d85cd006e016c1d880730b6e01141cc801d01622a3c03f826f036606ec0f4809700a9016e03d85cd038a002c32b807b0cb200dc0cf865100b606cc022805f00ee0ebc03f983b01063a9cc1240838016196401483a501be1af203fc095026e07b40f58125009101de32c85cd31d23fca02fc7ad00be01dc0ee91dd059501de1fb927f127e06a4188405f887211040ed405b8016195c03d865900b64c9cc26924c808b196403d804480b7002c03d8659006e017c02d8045810e01140af405b80f6002c3288659033e195c01b805b041e01fc057807700f6047c0e181de80ff0a74047807500fe047c0cd856b1172083202fc00b0cb200dc02f8083008a021a041c00b0ca219640cf865700f6017c01b805b041e0a74047807500fe047c0cd88b1005a15ac0c2820c80ff07bca2781bb02b254240ab405f80f602bc02f8077a20a574c08c405f80f6047c0ef88b1249a5f5c244802c80b7002c32b807b0cb200dc0cf865100b60d34057405b80b6017c1d784272a1210ac21682f92a0a059a02fc157055a076474381f7047a0494119405b837639ac40280488017248491e85cd006e002c09d814d00ee46bc002805b203e127425e8ed726a6020c08a405b80ee16dc91e800b20e2016c03d85cd008246bc04a8037023e0014355807f01b2045402f871900c6071a03fc2d3029a275405a80990b7602e203bc5b7001641c404a923d00f6016c01b811f0b9a01fcaf3849d0c3201dcbbe8041015a03640708063a20a018a03fc48f00f648f4005814d20e217340a3901f1c5a049c03f860a828f01ec0059071247a053402d811f0326072c8cc8147024e224403fc07f07c222820e5c0370d6e01040d28fc4832707fc0bf405583ea0462005d1c700f6010424e8005006e058c91e91c700aa002c2e688570325016e02d923d01a6407c02a889b0395016e069923d00b6072c8e341cd8d2a050c09e41cb92ae015202dc0410b9a01ec02d80d3247a471c02a83f710da2274814419387322bba0b7c1cd116102de05b817f0d7619c4057819306de072c06c816f020221dca2588cb261e1d7439b807502a2127425084af0aba0a5c39a85b3025640944958986839702dc0bf8671015e0dbc0e5807510c2089c00297310526597c0ebc7990129072e09592f1000902de057840f002602dc9b38158816f02bc20780130cde103c0098671016e4bec00241c1815e103c9fe801280a301d40a8855b008203dc07f8051036b051491741ab82a23d7402c85e881ab0564043803b0cbe0872062c02500ca04e407280250ce201940b0817b0f5a1ecca799105093a12ac088803726720f041cd9513089a0312061d3f3029e0464060d5d5121d0216077812f0215019606a86550cb200943d6804100ca03040a8807901fa04e40e0857f010a030a060c1b50356035494e800480cb06d432d86550cb21ecc03281ab004a03540e582ad0216030420541cb808202540eb81d3039601d20ebc07901fa04e412197b6839702540e988f1055903fe07f8074838303f42d7813881ab195432c80250f66019432d817f023a05f40bb81fb220a025408f804102f60354042977b0349035632d81b50caa1964012817f0f66019408e817d008205ec0c1910502620e740bb81ab0f5a060406a92ad27e600dc2bf81f30d1a08d49d841ab8cbe1ecc032865b0f5a009402087c1085a06ac0bf811d02fa05ec95683ef030106ae3d6865f0cb21f0421680250082) (ReplayFast.packedGroup 6 0x56a015c04302c5009e40280850789008e01180251eba48c40048027001a05cc1d78029026a0da402240278082007cb18809d045608a400d8201047e10b42318853273205043ab40238082007c0128f5d2462002401b82270dce21443e783f9094627a4149800d17aa1b1c11480d12ecd007e0908229027100360068220802f002402e80f7028a3fcc118400f802e0022005c00b26ce002c3e58009001e00bc014400f804a003c0cc800b012a007c47880ef0576062200fd1050215003e00587cb012a00240509367001e00243e580a12c9e01044788111004e0462005c0950016008c051801e8047008c04a800b02523ecc30a802902ca00f4066818680470254005801f91e2091a005c095004a03f40d3814f0016066400d910502165754351400b8012008401b8009004a028c0859105100a047c149800b04a2053a004c5b7000e002200ec695046e11641d6400980460074342802b00120e7401283c1023e07ec04a977b003d008e01d8009081e00740158805052600fc01185af003e069c0a780052c7e14f424e9203265e023406c8ac509ee545c01b403b801200740158805052600fc01185af000a58fc29e849d09564cbc01d8036807f00fc0238065028a03dc30394d50111011e0158009004a0654882403f801200ac1ce801f004a007401f804700360f04402954303320a4c1b3886c808f00fc004802b073a007401180470092469417c8051047e091411c819107822014038845b255a04c40918107052609e41b381bd1032207440d8333021220f4063808d060a14fc901405188ba012602381b3003a008c2d7857f0f5a08c2023c00900560074b4c8095004616bc4a980472f6e197c0da4047885a008c22c80f7017900fe07b8065003a008c2d7800900560e7401f83c1023e011c0d982230a6e575c90140478012007401588050526008c4a99103085a15fc17c87c50e5a32bc3ad814f06ce602201fc02b003a5a640da80948057009401581b1006e0074342807d003d00ae00e8685004a010407f817f005658fc002402b803a1a14012815900a205fa00fc025003a1a14011801f02fe01240a881ab00ca02ac02c85c101ee022c443401f8046001400f80370056089c9a9401f8012103c00e8685004601040d28005003e00fc4028293008e0274918872702e60da436b9653021a466c4484047873a0f0408f80792d4256ec11b801b00ca011c0a78727040608241f781b3011a11648818c1f2405011e18c81f2807f02ac11480592d424c4c2f7919f110e15ac2f4821301c6197c09885370a72199c2e0887504361fec0d997390121007e1ce817d03060f04114801f007e011c01880d9273207cc0c040479ffe4abc0fc8180807f00dc01582271915008e00e8025008219c401f802302725a6404a80f70369008e01f8025008219c4004839d00460f0201fc01d004a01043388009073a0f0408f817b000e04e4055977b03a50076020801d0242001c01f80c5239d00fe020801d024246ec216866f025600943388009269e28ac0b0401d808e39540238005003a04ac01f80370a4205f40298065001200940bf8053100a44141508299023e01c402a800902d600940bf812b191a03640ea872f28964cbc9578759090a1504079892b2602254a02ac25f2fbd014e012817f00a6002201fc7cb001200943e3803f02fe014e8828007003d00fe002821903f100760128009008e0c64002807502ee06348828805007e0a4c00e8055006e1c9c9e080d92c3e00c4029932e80ab0074012807500122014149910502ee001402086ab0346075435f8055004603f447881d680ab14f4764963e803b009403a8009100a441401f8047000a010400e9353000e06ba00ec293031a05dc18c80370e4e4f0406c872f2c3e4cbc00e8053860214ec82382a30206035a023c005001200942db804700ea05dc0c3813d00a60dbc17e80371d6a07cc0b240478012001402a805703024414003812b0a7a009404d81d1037a096c023405780aa04ac3e5800500120bf48819713085a59cc80a871b02d605f42a0842f24324fccbe785ca80ab00940ac812b000a05fc29e8009081e071c05787cb0e364c6c956405380ea3f5409e404b8082009405b8158803b0694018875680130024014801c80930104012867101aa05fa023d6570c5500762db802502ae002408e80410092044408c82ad0b5e00740c495c3255a0dbc65780ef085a597c396809500a600dc02580ab008d014e0c492ad085a0ab408e9683020201361cd951a80971d9c04d8005225a1f12024c009023201040889367004f0bcc0c4401d823a002408c80410256044415685af0b6e06249568caf085a012a004c009023a3954020800500920ab408885af003a0364b0f872f255e0be43ad81d506ce00dc159926b12320cca00ec041000a062402482ad022216bc9cc8037009a15fc3d5801d0956011a00ec6ab0ad61b14046829306760de41b3801d004e0b34075875a809b00149cc80370d5616bc8398095009a014c2b593530d8a02341138293010241f44bf4053893a12ac08d810a809b0294b1f404980820444095853d265e03649cc82148013033400380088047047c07440098012009400280410092573417c802301ca0664b0f889701b1008eae682f9089a0094011825500971cb407b87c4809300940118009000a))) (q (q (ReplayFast.packedGroup 4 0x49ac98180370bca0362008c011004a0564251800a802300940008159032a44140c440018012034c00f81e1004a00040ab81890016004c0088381085a0fe4c668021006e03640ea88cb05262222008c02502ae002c0bc810b02320dbc08281570ab64ab49f98211003a0a4c0fa93c1102e036401887371ffe03c41158011031d007610883c506460ca4098834901c6024c21b884b0ff1004e0c481570e521c940028119006e07d49569521085a036402683be8003009402080010e521c940028019006e002c7ea814f00c200aa000c025003e0194020801302b2054400c80a701f601d4000809501ba597cb34824106ce197c076806d119e039c9654001814e007414992cb122644bc1b382f9026604fc22d8463085a08dc1c181b308360e6c000914f050e00b200ec021006e232c06c801d07f220c200ec1511eba013a00cc0250096070401b4013900a010405d800b003e019407d8019005e018409e801313d21a3c00e875b0cbe27dc22d402fa20a047c9f98237040606cc0e4401981f602ec149801f00ca04b40c3829d006e205c9e096310456036434a8031046e0064112401f80820094004867101a6044405d8041004a19c44028041004a19c4005813900120a4c0df8037102e203c00f9105023e03e49618ed7307212749d8816f0732) (ReplayFast.packedGroup 3 0x53c1b3885300661c64085802705f21044416400b80164414009810a8007001400185c10ef2170c2e285c70782002402e8001025e04c40c883bf002e03dc207802901120c6429b871d0e2e0d2c00e4003801600342518002803b09e403383028007000409781230262002c0088027002e03bc038800f02ca06440b9811f02f20fe4bbd80cb045208ac2f486970d2a1a3c11682390cc2000c0a482791e3d004e22683af000a225c24080d8801b002c000800d220a128c077400d804a000400885ed093a17ac0058009001e008c00e83c5001a005c149944f047e637c046839900260de4061401d8016001400480290e52)) (q (ReplayFast.packedGroup 2 0xfd443780018082000c4a18005000201040018161006a06dc88281110012036c09095d52249001602080010006250c0db910500520442001c0010082009400480030072006400a81568007002400280030d5600dc39286ad01b21ddca7340038002001400880030036002c00780fd040208fcae1842d08c6) (ReplayFast.packedGroup 0 0xc3d2800080070fec000c0070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41515 : (runProg 6 (evenMask 217) (s41515,get4 s41515 0) p41515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s41515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z699 u94 94),Z4844,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1432,Z5572,Z1432,Z1432⟩,⟨(R u107 Z2228 107),(R Z6698 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u84 Z187 84),Z3800,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u65 Z843 65),Z4991,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z5682,Z1659,Z1659⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6941 u104 104),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨(R Z386 u104 104),Z4415,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1041,Z5252,Z1041,Z1041⟩,⟨Z1819,(R Z5819 u117 117),Z1819,Z1819⟩,⟨Z2669,(R Z7150 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z551,Z4683,Z551,Z551⟩,⟨(R u84 Z1215 84),(R Z5369 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1981 7),(R Z6150 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),(R Z7477 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3471,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z733 71),Z4877,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1487,Z5596,Z1487,Z1487⟩,⟨Z2261,Z6767,Z2261,Z2261⟩⟩,⟨⟨Z290,Z4022,Z290,Z290⟩,⟨Z884,Z5014,Z884,Z884⟩,⟨Z1718,(R Z5702 u117 117),Z1718,Z1718⟩,⟨(R Z2504 u104 104),Z6981,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨Z446,Z4486,Z446,Z446⟩,⟨Z1088,Z5285,Z1088,Z1088⟩,⟨Z1835,Z5841,Z1835,Z1835⟩,⟨(R u126 Z2812 126),Z7232,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z584,Z4741,Z584,Z584⟩,⟨(R u57 Z1245 57),Z5397,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2032,(R Z6334 u108 108),Z2032,Z2032⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),Z7572,(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z775,Z4896,Z775,Z775⟩,⟨(R u91 Z1585 91),Z5630,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2344 u125 125),(R Z6867 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z4115,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z915,Z5044,Z915,Z915⟩,⟨Z1746,Z5735,Z1746,Z1746⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7029 u104 104) u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z478,Z4562,Z478,Z478⟩,⟨(R u7 Z1135 7),Z5328,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1885,(R Z5869 u117 117),Z1885,Z1885⟩,⟨Z2857,Z7336,Z2857,Z2857⟩⟩,⟨⟨Z620,Z4782,Z620,Z620⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5513,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2083,(R Z6434 u108 108),Z2083,Z2083⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7729 u108 108),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3647,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z800,Z4945,Z800,Z800⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z5655,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨Z2403,(R Z6896 u104 104),Z2403,Z2403⟩⟩,⟨⟨(R u7 Z335 7),Z4283,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1002 84),Z5206,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1764,Z5769,Z1764,Z1764⟩,⟨Z2620,(R Z7090 u104 104),Z2620,Z2620⟩⟩,⟨⟨(R Z514 u27 27),Z4637,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u71 Z1172 71),Z5349,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1931,Z6030,Z1931,Z1931⟩,⟨Z2913,(R Z7440 u108 108),Z2913,Z2913⟩⟩,⟨⟨Z652,Z4820,Z652,Z652⟩,⟨(R u91 Z1381 91),Z5539,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2138,(R Z6566 u28 28),Z2138,Z2138⟩,⟨Z3321,(R (R Z7810 u104 104) u116 116),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3388,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z704 u94 94),Z4852,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u84 Z1438 84),Z5579,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6716,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3824,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z851 65),Z4996,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5687,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z6951,Z2461,Z2461⟩⟩,⟨⟨(R u1 Z398 1),Z4443,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1051,Z5256,Z1051,Z1051⟩,⟨Z1823,(R Z5824 u117 117),Z1823,Z1823⟩,⟨Z2677,(R Z7159 u108 108),Z2677,Z2677⟩⟩,⟨⟨Z559,Z4699,Z559,Z559⟩,⟨(R u84 Z1221 84),Z5375,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1990 7),Z6178,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z7484 u108 108) u116 116),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z742 71),Z4881,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5603,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2313,(R Z6791 u116 116),Z2313,Z2313⟩⟩,⟨⟨(R Z294 u69 69),Z4030,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z894 84),Z5018,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1726,Z5710,Z1726,Z1726⟩,⟨(R u57 Z2509 57),(R Z6990 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z456,Z4495,Z456,Z456⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5290,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1848,(R Z5847 u117 117),Z1848,Z1848⟩,⟨(R u126 Z2818 126),Z7293,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4747 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u121 Z1268 121),Z5401,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2038,Z6358,Z2038,Z2038⟩,⟨(R u126 Z3200 126),(R Z7596 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3551,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z780,Z4924,Z780,Z780⟩,⟨(R u91 Z1590 91),Z5635,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2377 126),Z6884,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4207,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z942 u20 20) u27 27),Z5049,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1752,Z5741,Z1752,Z1752⟩,⟨Z2592,(R Z7051 u116 116),Z2592,Z2592⟩⟩,⟨⟨Z482,Z4571,Z482,Z482⟩,⟨(R u7 Z1143 7),Z5334,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1898,Z5974,Z1898,Z1898⟩,⟨(R u127 Z2869 127),(R Z7341 u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z629,Z4788,Z629,Z629⟩,⟨Z1328,Z5518,Z1328,Z1328⟩,⟨(R u57 Z2100 57),(R Z6494 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7749 u28 28) u104 104),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z804,Z4949,Z804,Z804⟩,⟨Z1640,(R Z5659 u117 117),Z1640,Z1640⟩,⟨(R u107 Z2428 107),Z6900,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4298 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1010 84),Z5230,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1789 u43 43),Z5774,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2635 u179 179),(R Z7113 u104 104),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4642,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1184,Z5355,Z1184,Z1184⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6058,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R Z2928 u104 104),(R Z7447 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z663,Z4828,Z663,Z663⟩,⟨(R (R u91 Z1391 91) u123 123),Z5545,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6614 u108 108),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3326,(R (R Z7823 u104 104) u108 108),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3427,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z713 7),Z4860,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1461,Z5587,Z1461,Z1461⟩,⟨Z2253,Z6733,Z2253,Z2253⟩⟩,⟨⟨Z268,Z3868,Z268,Z268⟩,⟨Z859,Z5000,Z859,Z859⟩,⟨(R u65 Z1698 65),Z5691,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6965,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u65 Z422 65),Z4463,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5266,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1827,Z5829,Z1827,Z1827⟩,⟨(R Z2689 u20 20),(R Z7167 u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R Z4711 u117 117),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,⟨(R u84 Z1225 84),Z5379,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1996 7),(R Z6214 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7507 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z749 71),Z4886,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1556,Z5611,Z1556,Z1556⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6844 u28 28) u108 108),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R Z298 u69 69),Z4042,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z902 84),Z5031,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1732,Z5714,Z1732,Z1732⟩,⟨(R u121 Z2541 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z460,Z4507,Z460,Z460⟩,⟨Z1118,Z5295,Z1118,Z1118⟩,⟨(R (R Z1868 u108 108) u116 116),Z5854,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2828,(R Z7303 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R Z598 u108 108),Z4771,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5406,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2045,(R Z6386 u108 108),Z2045,Z2045⟩,⟨(R u126 Z3205 126),(R (R Z7650 u28 28) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3611,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z788,Z4930,Z788,Z788⟩,⟨(R u127 Z1595 127),Z5640,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2386 126),Z6888,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4227,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z950 84),Z5195,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1756,(R Z5748 u117 117),Z1756,Z1756⟩,⟨(R Z2607 u116 116),Z7068,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z486,Z4583,Z486,Z486⟩,⟨(R u7 Z1149 7),Z5338,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1919 u69 69),(R Z5990 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2885,Z7399,Z2885,Z2885⟩⟩,⟨⟨Z637,Z4793,Z637,Z637⟩,⟨(R Z1339 u94 94),Z5524,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2117 121),(R Z6526 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3302 126),(R (R Z7757 u28 28) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3696,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z808,Z4972,Z808,Z808⟩,⟨Z1650,Z5665,Z1650,Z1650⟩,⟨(R u107 Z2434 107),(R Z6922 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u7 Z343 7),Z4306,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5237,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1794,(R Z5779 u117 117),Z1794,Z1794⟩,⟨Z2658,(R Z7123 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u107 Z526 107),(R Z4659 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1202,(R Z5359 u117 117),Z1202,Z1202⟩,⟨Z1969,(R Z6094 u116 116),Z1969,Z1969⟩,⟨(R u57 Z2940 57),Z7462,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4833,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5561,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2171,(R Z6634 u104 104),Z2171,Z2171⟩,⟨Z3353,(R (R Z7835 u104 104) u116 116),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z720 7),(R Z4864 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5592,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2257,Z6749,Z2257,Z2257⟩⟩,⟨⟨Z284,Z3985,Z284,Z284⟩,⟨Z873,(R Z5008 u117 117),Z873,Z873⟩,⟨(R u65 Z1704 65),Z5696,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2490,Z6976,Z2490,Z2490⟩⟩,⟨⟨(R u65 Z430 65),Z4473,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1076,Z5272,Z1076,Z1076⟩,⟨Z1831,Z5835,Z1831,Z1831⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7192 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z575,Z4734,Z575,Z575⟩,⟨Z1232,Z5392,Z1232,Z1232⟩,⟨(R u71 Z2019 71),Z6298,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7512 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z768,Z4891,Z768,Z768⟩,⟨(R u91 Z1580 91),Z5615,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2334,(R Z6859 u108 108),Z2334,Z2334⟩⟩,⟨⟨(R u7 Z306 7),Z4082,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z906 84),Z5037,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1740,Z5730,Z1740,Z1740⟩,⟨(R Z2556 u117 117),Z7016,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z472,Z4542,Z472,Z472⟩,⟨(R Z1127 u94 94),Z5305,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1874,Z5860,Z1874,Z1874⟩,⟨Z2848,Z7326,Z2848,Z2848⟩⟩,⟨⟨Z605,Z4776,Z605,Z605⟩,⟨Z1288,(R Z5412 u117 117),Z1288,Z1288⟩,⟨Z2052,Z6414,Z2052,Z2052⟩,⟨(R u127 Z3247 127),Z7675,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩,⟨⟨⟨Z87,Z3635,Z87,Z87⟩,⟨Z796,Z4940,Z796,Z796⟩,⟨Z1614,Z5645,Z1614,Z1614⟩,⟨(R u126 Z2393 126),Z6892,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4247,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z997 84),Z5201,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1760,Z5763,Z1760,Z1760⟩,⟨(R Z2612 u116 116),(R Z7080 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z490,Z4627,Z490,Z490⟩,⟨(R u71 Z1165 71),Z5345,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6006,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7419 u108 108),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z647 u69 69),Z4797,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u91 Z1372 91),(R Z5528 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6542 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3306 126),(R Z7798 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3756,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u1 Z817 1),Z4983,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1654 u94 94),Z5669,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6931,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4391,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1023,Z5247,Z1023,Z1023⟩,⟨(R u107 Z1805 107),(R Z5784 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2664 u116 116) u123 123),(R (R Z7135 u28 28) u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z546,Z4673,Z546,Z546⟩,⟨(R u84 Z1209 84),Z5365,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1974 u104 104),Z6126,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2947 57),(R Z7470 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z685,Z4839,Z685,Z685⟩,⟨(R u91 (R u84 Z1428 84) 91),Z5567,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R Z2186 u108 108),(R (R Z6674 u104 104) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3372,(R (R Z7851 u108 108) u116 116),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z701 u94 94),Z4846,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u84 Z1434 84),Z5574,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u107 Z2230 107),(R Z6702 u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z189,Z3818,Z189,Z189⟩,⟨(R u65 Z845 65),Z4992,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5683 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z6942 u108 108),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨Z387,Z4422,Z387,Z387⟩,⟨Z1044,Z5253,Z1044,Z1044⟩,⟨Z1820,Z5820,Z1820,Z1820⟩,⟨Z2671,(R Z7154 u108 108),Z2671,Z2671⟩⟩,⟨⟨Z553,Z4685,Z553,Z553⟩,⟨Z1217,Z5370,Z1217,Z1217⟩,⟨(R u7 Z1984 7),(R Z6154 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R (R Z7479 u104 104) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z736 71),Z4878,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1490,Z5598,Z1490,Z1490⟩,⟨Z2262,(R Z6783 u28 28),Z2262,Z2262⟩⟩,⟨⟨Z291,Z4026,Z291,Z291⟩,⟨(R Z887 u20 20),Z5015,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1720,(R Z5703 u117 117),Z1720,Z1720⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6982 u28 28),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨Z450,Z4489,Z450,Z450⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5286,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1836,(R Z5843 u117 117),Z1836,Z1836⟩,⟨(R u126 Z2813 126),(R (R Z7252 u28 28) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z586,Z4744,Z586,Z586⟩,⟨(R u57 Z1253 57),Z5398,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2033,(R Z6342 u116 116),Z2033,Z2033⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7590 u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z777,(R Z4899 u117 117),Z777,Z777⟩,⟨(R u127 (R u91 Z1586 91) 127),Z5632,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R Z2345 u125 125),(R (R Z6874 u104 104) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4191,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z938 u20 20) u27 27),Z5045,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1749,Z5736,Z1749,Z1749⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7038,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z479,Z4563,Z479,Z479⟩,⟨(R u7 Z1137 7),Z5330,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1888,Z5954,Z1888,Z1888⟩,⟨(R u127 Z2859 127),Z7337,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z621,Z4785,Z621,Z621⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5514,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u57 Z2089 57),(R Z6442 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7742 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3649,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z801,Z4946,Z801,Z801⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5656,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2423 u43 43),(R Z6897 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u7 Z336 7),Z4285,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1004 84),Z5223,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1765,(R Z5770 u117 117),Z1765,Z1765⟩,⟨Z2623,(R Z7097 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R Z515 u43 43),Z4638,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u71 Z1174 71),Z5350,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7442 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z653,Z4821,Z653,Z653⟩,⟨(R u91 Z1384 91),Z5540,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2140,(R Z6582 u104 104),Z2140,Z2140⟩,⟨Z3322,(R (R Z7813 u108 108) u116 116),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3390,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z705,Z4853,Z705,Z705⟩,⟨Z1439,(R Z5581 u117 117),Z1439,Z1439⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6719,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3825,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z853 65),Z4997,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),Z5688,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z6953,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z415 65),Z4447,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1054,Z5258,Z1054,Z1054⟩,⟨Z1824,Z5825,Z1824,Z1824⟩,⟨Z2678,(R Z7161 u116 116),Z2678,Z2678⟩⟩,⟨⟨Z561,Z4701,Z561,Z561⟩,⟨Z1222,Z5376,Z1222,Z1222⟩,⟨(R u7 Z1992 7),Z6182,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7488 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z745 71),Z4883,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5606,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6823,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R Z295 u69 69),Z4031,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z897,Z5019,Z897,Z897⟩,⟨Z1729,Z5711,Z1729,Z1729⟩,⟨(R u57 Z2512 57),(R Z6993 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z457,Z4502,Z457,Z457⟩,⟨Z1103,Z5292,Z1103,Z1103⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5848 u117 117),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R Z2821 u117 117),Z7295,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R Z595 u108 108),Z4748,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u121 Z1270 121),Z5403,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2041,(R Z6362 u28 28),Z2041,Z2041⟩,⟨(R u126 Z3201 126),(R Z7633 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3606,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z783,Z4925,Z783,Z783⟩,⟨(R u91 Z1591 91),Z5636,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2380 126),Z6885,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4211,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5051 u117 117),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1753,(R Z5743 u117 117),Z1753,Z1753⟩,⟨Z2593,Z7054,Z2593,Z2593⟩⟩,⟨⟨Z483,(R Z4575 u117 117),Z483,Z483⟩,⟨(R u7 Z1145 7),Z5335,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1899,Z5978,Z1899,Z1899⟩,⟨(R Z2874 u117 117),(R Z7356 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z631,Z4789,Z631,Z631⟩,⟨(R Z1336 u94 94),Z5519,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u57 Z2102 57),Z6502,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7752 u28 28) u116 116),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,⟨Z805,Z4950,Z805,Z805⟩,⟨Z1641,Z5660,Z1641,Z1641⟩,⟨(R u127 Z2430 127),Z6918,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4299 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1013 84),Z5232,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1790 u43 43),(R Z5775 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2651,(R Z7118 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u91 Z522 91),Z4643,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1191,Z5356,Z1191,Z1191⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6062 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z7448 u28 28) u104 104),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4830,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5549,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6618,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3327,(R (R Z7825 u104 104) u116 116),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3428,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z714 7),Z4861,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1464,Z5588,Z1464,Z1464⟩,⟨Z2254,(R Z6738 u28 28),Z2254,Z2254⟩⟩,⟨⟨Z269,Z3911,Z269,Z269⟩,⟨Z864,Z5002,Z864,Z864⟩,⟨(R u65 Z1700 65),Z5693,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6972 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u65 Z424 65),Z4469,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5269,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1828,Z5830,Z1828,Z1828⟩,⟨Z2731,(R (R Z7168 u108 108) u116 116),Z2731,Z2731⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z4715 u117 117),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u84 Z1226 84),Z5380,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1997 7),(R Z6218 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R Z7508 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z751 71),Z4887,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1574 u27 27),Z5612,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2321 u61 61) u173 173),(R (R Z6846 u28 28) u116 116),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩⟩,⟨⟨(R u7 Z302 7),Z4043,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z903 84),Z5033,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1734,Z5715,Z1734,Z1734⟩,⟨(R u121 Z2542 121),Z7003,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z467,Z4531,Z467,Z467⟩,⟨(R Z1123 u94 94),Z5296,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5855,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2829,Z7308,Z2829,Z2829⟩⟩,⟨⟨Z599,Z4772,Z599,Z599⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5408 u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2046,(R Z6394 u116 116),Z2046,Z2046⟩,⟨(R u126 Z3207 126),Z7661,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z790,Z4931,Z790,Z790⟩,⟨(R u127 (R u91 Z1597 91) 127),Z5641,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R u126 Z2388 126),Z6889,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4231,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5196,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1757,Z5750,Z1757,Z1757⟩,⟨(R Z2608 u116 116),(R Z7072 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z487,Z4622,Z487,Z487⟩,⟨(R u71 Z1158 71),Z5340,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5994,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2888,(R Z7401 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z641,Z4794,Z641,Z641⟩,⟨(R Z1340 u94 94),Z5525,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 Z2119 121),Z6530,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3303 126),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3750,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z809,Z4973,Z809,Z809⟩,⟨Z1651,Z5666,Z1651,Z1651⟩,⟨(R u127 Z2435 127),Z6925,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4307,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5240,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u107 Z1796 107),Z5780,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7130 u28 28),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4665,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R Z1203 u20 20),Z5360,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1971 u104 104),Z6110,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2941 57),(R Z7463 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z679,Z4835,Z679,Z679⟩,⟨(R u91 Z1423 91),Z5563,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2180,(R Z6638 u108 108),Z2180,Z2180⟩,⟨Z3355,(R Z7837 u108 108),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z722 7),Z4865,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5593,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2258,(R Z6754 u28 28),Z2258,Z2258⟩⟩,⟨⟨Z287,Z3986,Z287,Z287⟩,⟨Z881,Z5009,Z881,Z881⟩,⟨Z1706,(R Z5698 u117 117),Z1706,Z1706⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6977 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z431 65),Z4474,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1077,(R Z5273 u117 117),Z1077,Z1077⟩,⟨Z1832,Z5838,Z1832,Z1832⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7198 u108 108),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z577,Z4735,Z577,Z577⟩,⟨Z1235,(R Z5393 u117 117),Z1235,Z1235⟩,⟨(R u71 Z2021 71),Z6306,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7518 u108 108),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z770,Z4892,Z770,Z770⟩,⟨Z1581,Z5625,Z1581,Z1581⟩,⟨Z2336,(R Z6861 u116 116),Z2336,Z2336⟩⟩,⟨⟨(R u7 Z308 7),Z4103,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z907,Z5040,Z907,Z907⟩,⟨Z1741,Z5732,Z1741,Z1741⟩,⟨Z2560,(R Z7022 u104 104),Z2560,Z2560⟩⟩,⟨⟨Z473,Z4543,Z473,Z473⟩,⟨(R Z1128 u94 94),(R Z5308 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1877,(R Z5863 u117 117),Z1877,Z1877⟩,⟨(R Z2849 u63 63),Z7332,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z609,Z4777,Z609,Z609⟩,⟨Z1296,(R Z5413 u117 117),Z1296,Z1296⟩,⟨Z2053,Z6418,Z2053,Z2053⟩,⟨(R u127 Z3257 127),(R Z7676 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3642,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z797,Z4941,Z797,Z797⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5648 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2394 126),Z6893,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4263,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z998 84),Z5203,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1761,Z5765,Z1761,Z1761⟩,⟨Z2613,(R Z7085 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z491,Z4630,Z491,Z491⟩,⟨(R u71 Z1167 71),Z5346,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1924,(R Z6010 u104 104),Z1924,Z1924⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7424 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z649 u69 69),Z4814,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u91 Z1373 91),Z5529,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2126 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z7799 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3757,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u1 Z819 1),Z4985,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1655 u94 94),Z5670,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u107 Z2440 107),Z6932,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u71 Z365 71),Z4399,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1030,Z5248,Z1030,Z1030⟩,⟨(R u107 Z1808 107),Z5786,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2665 u123 123),Z7146,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z547,Z4675,Z547,Z547⟩,⟨Z1210,Z5366,Z1210,Z1210⟩,⟨Z1975,(R Z6130 u28 28),Z1975,Z1975⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7472 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z689,Z4841,Z689,Z689⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5568 u117 117),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2187,(R (R Z6682 u104 104) u116 116),Z2187,Z2187⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z702 u94 94),Z4847,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u84 Z1435 84),Z5575,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2233 107),(R Z6710 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3822,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z847 65),Z4994,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),Z5684,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,Z6947,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z389 1),Z4427,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1046,(R Z5254 u117 117),Z1046,Z1046⟩,⟨Z1821,Z5821,Z1821,Z1821⟩,⟨Z2672,(R Z7156 u116 116),Z2672,Z2672⟩⟩,⟨⟨Z555,Z4687,Z555,Z555⟩,⟨(R u84 Z1219 84),Z5371,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1986 7),(R Z6162 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R (R Z7481 u104 104) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3489,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z739 71),(R Z4879 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5601,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2295,(R Z6788 u104 104),Z2295,Z2295⟩⟩,⟨⟨Z292,Z4027,Z292,Z292⟩,⟨(R u84 Z891 84),Z5016,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1723,Z5705,Z1723,Z1723⟩,⟨(R (R Z2506 u104 104) u108 108),Z6986,(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩⟩,⟨⟨Z452,Z4491,Z452,Z452⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5287,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1837,Z5844,Z1837,Z1837⟩,⟨(R u126 Z2815 126),(R (R Z7253 u28 28) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z589,Z4745,Z589,Z589⟩,⟨(R u57 Z1254 57),(R Z5399 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2035,Z6350,Z2035,Z2035⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R Z7592 u28 28) u104 104),(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3548,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z778,Z4901,Z778,Z778⟩,⟨(R u127 Z1588 127),Z5633,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2346 u125 125),(R (R Z6876 u104 104) u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4203,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z940 u20 20),(R Z5047 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1750,Z5738,Z1750,Z1750⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7043 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z480,Z4565,Z480,Z480⟩,⟨(R u7 Z1139 7),Z5332,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1893,Z5958,Z1893,Z1893⟩,⟨(R u127 Z2860 127),(R Z7338 u104 104),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z625,Z4786,Z625,Z625⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5515,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2091 57),Z6450,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z7743 u28 28) u104 104),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3651,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z802,Z4947,Z802,Z802⟩,⟨Z1637,Z5657,Z1637,Z1637⟩,⟨(R (R Z2426 u43 43) u63 63),Z6898,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4286,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1007 84),Z5227,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1787 u43 43),Z5771,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2632,Z7110,Z2632,Z2632⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4639,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u71 Z1175 71),Z5352,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6050,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R Z2926 u116 116),Z7443,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z654,Z4824,Z654,Z654⟩,⟨(R (R u91 Z1389 91) u123 123),Z5543,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2145,(R Z6594 u116 116),Z2145,Z2145⟩,⟨Z3323,(R Z7818 u104 104),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3422,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z707 7),Z4854,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1440 84),(R Z5582 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6725,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R u65 Z854 65),(R Z4998 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R Z5689 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,(R Z6955 u108 108),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z418 65),Z4451,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1060,Z5260,Z1060,Z1060⟩,⟨Z1825,Z5826,Z1825,Z1825⟩,⟨Z2680,(R (R Z7163 u104 104) u108 108),Z2680,Z2680⟩⟩,⟨⟨Z564,Z4703,Z564,Z564⟩,⟨Z1223,Z5377,Z1223,Z1223⟩,⟨(R u7 Z1993 7),Z6190,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7502 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3500,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z746 71),Z4884,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1553,Z5609,Z1553,Z1553⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6841 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R Z296 u69 69),Z4038,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z899,Z5029,Z899,Z899⟩,⟨Z1730,Z5712,Z1730,Z1730⟩,⟨(R u57 Z2518 57),(R Z6995 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z458,Z4505,Z458,Z458⟩,⟨Z1108,Z5293,Z1108,Z1108⟩,⟨(R (R Z1866 u104 104) u108 108),Z5850,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2825,(R Z7297 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z596 u108 108),Z4749,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u121 Z1271 121),(R Z5404 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2042,Z6366,Z2042,Z2042⟩,⟨(R u126 Z3202 126),(R Z7639 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3609,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z785,Z4927,Z785,Z785⟩,⟨(R u127 (R u91 Z1592 91) 127),Z5638,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R u126 Z2382 126),Z6886,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4215,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z947 84),(R Z5052 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1754,Z5744,Z1754,Z1754⟩,⟨Z2596,(R Z7058 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z484,Z4578,Z484,Z484⟩,⟨(R u7 Z1146 7),(R Z5336 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1902,Z5982,Z1902,Z1902⟩,⟨Z2878,(R (R Z7357 u28 28) u104 104),Z2878,Z2878⟩⟩,⟨⟨Z632,Z4791,Z632,Z632⟩,⟨(R Z1337 u94 94),Z5521,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6514 u104 104),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7753 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3691,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z806,Z4967,Z806,Z806⟩,⟨Z1642,Z5661,Z1642,Z1642⟩,⟨(R u107 Z2432 107),Z6919,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u7 Z341 7),Z4303,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1017 84),Z5233,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1791 u43 43),Z5776,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2652,Z7120,Z2652,Z2652⟩⟩,⟨⟨(R u107 Z523 107),Z4651,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1196,Z5357,Z1196,Z1196⟩,⟨Z1957,(R Z6082 u104 104),Z1957,Z1957⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7449 u28 28) u108 108),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4831,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5559,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6622 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3351,(R (R Z7828 u108 108) u116 116),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3430,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z716 7),Z4862,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5590,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2255,(R Z6744 u108 108),Z2255,Z2255⟩⟩,⟨⟨Z270,Z3974,Z270,Z270⟩,⟨Z869,Z5006,Z869,Z869⟩,⟨(R u65 Z1701 65),(R Z5694 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6974,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u65 Z427 65),Z4470,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5270,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1829,(R Z5832 u117 117),Z1829,Z1829⟩,⟨Z2735,Z7176,Z2735,Z2735⟩⟩,⟨⟨Z573,Z4721,Z573,Z573⟩,⟨(R u84 Z1227 84),Z5390,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2016 71),(R Z6226 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z7509,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z754,Z4889,Z754,Z754⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5613 u117 117),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2325,Z6856,Z2325,Z2325⟩⟩,⟨⟨(R u7 Z304 7),Z4058,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z904 84),Z5034,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1735,Z5725,Z1735,Z1735⟩,⟨(R u121 Z2547 121),Z7010,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z469,Z4535,Z469,Z469⟩,⟨(R Z1124 u94 94),Z5298,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5857 u117 117),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2831,Z7314,Z2831,Z2831⟩⟩,⟨⟨Z602,Z4773,Z602,Z602⟩,⟨(R u121 Z1279 121),Z5409,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2047,Z6398,Z2047,Z2047⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7663 u108 108),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z791,Z4932,Z791,Z791⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z5643 u117 117),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R u126 Z2390 126),Z6890,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4239 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z958 91),Z5198,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1758,Z5761,Z1758,Z1758⟩,⟨(R Z2610 u116 116),(R Z7077 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z488,Z4625,Z488,Z488⟩,⟨(R u71 Z1161 71),Z5342,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5998,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2897,(R Z7406 u104 104),Z2897,Z2897⟩⟩,⟨⟨Z644,(R Z4795 u117 117),Z644,Z644⟩,⟨(R u91 Z1369 91),Z5526,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6534 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3304 126),(R (R Z7768 u28 28) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3752,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z810,Z4977,Z810,Z810⟩,⟨Z1652,Z5667,Z1652,Z1652⟩,⟨(R u127 Z2437 127),Z6926,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4371,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5241,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1797,Z5781,Z1797,Z1797⟩,⟨(R (R Z2661 u116 116) u123 123),(R (R Z7133 u28 28) u108 108),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4666,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R Z1205 u20 20),Z5361,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z1972 u104 104),Z6114,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2945 57),(R Z7464 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z680,Z4836,Z680,Z680⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5564,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R Z2183 u108 108),(R Z6646 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3357,(R (R (R Z7844 u104 104) u108 108) u116 116),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z723 7),Z4866,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1484,(R Z5594 u117 117),Z1484,Z1484⟩,⟨Z2259,(R Z6760 u108 108),Z2259,Z2259⟩⟩,⟨⟨Z288,Z4002,Z288,Z288⟩,⟨Z882,Z5010,Z882,Z882⟩,⟨Z1712,Z5699,Z1712,Z1712⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6978 u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩⟩,⟨⟨Z436,Z4475,Z436,Z436⟩,⟨Z1079,Z5274,Z1079,Z1079⟩,⟨Z1833,(R Z5839 u117 117),Z1833,Z1833⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7200 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z578,Z4737,Z578,Z578⟩,⟨(R u57 Z1242 57),Z5394,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2022 71),Z6318,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7520 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z771,(R Z4894 u117 117),Z771,Z771⟩,⟨(R u127 Z1583 127),Z5626,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2339,(R Z6864 u104 104),Z2339,Z2339⟩⟩,⟨⟨(R u7 Z309 7),(R Z4107 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z909,Z5042,Z909,Z909⟩,⟨Z1743,Z5733,Z1743,Z1743⟩,⟨Z2570,(R Z7025 u116 116),Z2570,Z2570⟩⟩,⟨⟨Z476,Z4545,Z476,Z476⟩,⟨Z1129,Z5310,Z1129,Z1129⟩,⟨Z1879,(R Z5864 u117 117),Z1879,Z1879⟩,⟨(R Z2850 u63 63),(R Z7333 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z615,Z4778,Z615,Z615⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z5415,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨Z2055,Z6426,Z2055,Z2055⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R Z7723 u104 104) u108 108),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z798,Z4942,Z798,Z798⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5650,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2396,Z6894,Z2396,Z2396⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4271,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z999 84),(R Z5204 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1762,Z5766,Z1762,Z1762⟩,⟨Z2618,Z7087,Z2618,Z2618⟩⟩,⟨⟨Z492,Z4631,Z492,Z492⟩,⟨(R u71 Z1169 71),Z5347,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1925,(R Z6022 u116 116),Z1925,Z1925⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7428,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z650 u69 69),Z4816,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u91 Z1375 91),Z5530,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2128 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,(R Z7801 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z185,Z3793,Z185,Z185⟩,⟨(R u1 Z823 1),Z4986,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1656 u94 94),Z5680,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u127 Z2441 127),(R Z6936 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4403,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1032,Z5250,Z1032,Z1032⟩,⟨Z1814,Z5817,Z1814,Z1814⟩,⟨Z2667,(R Z7147 u104 104),Z2667,Z2667⟩⟩,⟨⟨Z548,(R Z4679 u117 117),Z548,Z548⟩,⟨Z1212,Z5367,Z1212,Z1212⟩,⟨(R Z1976 u104 104),Z6138,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2951 121),(R Z7475 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z691,Z4842,Z691,Z691⟩,⟨(R u91 Z1430 91),Z5569,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2188 u108 108),(R Z6686 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3386,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z703 u94 94),Z4849,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u84 Z1437 84),Z5578,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6713,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3823,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z849 65),Z4995,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z5685,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,(R Z6949 u28 28),Z2459,Z2459⟩⟩,⟨⟨(R u1 Z392 1),Z4431,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1049,Z5255,Z1049,Z1049⟩,⟨Z1822,Z5823,Z1822,Z1822⟩,⟨Z2674,(R Z7158 u104 104),Z2674,Z2674⟩⟩,⟨⟨Z557,(R Z4695 u117 117),Z557,Z557⟩,⟨(R u84 Z1220 84),Z5374,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1987 7),Z6166,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),(R Z7482 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z740 71),Z4880,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5602,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2310,(R Z6789 u108 108),Z2310,Z2310⟩⟩,⟨⟨Z293,Z4029,Z293,Z293⟩,⟨(R u84 Z892 84),(R Z5017 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1724,Z5709,Z1724,Z1724⟩,⟨Z2507,(R Z6988 u108 108),Z2507,Z2507⟩⟩,⟨⟨Z453,Z4494,Z453,Z453⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5289,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1838,Z5845,Z1838,Z1838⟩,⟨(R u126 Z2816 126),(R (R Z7288 u108 108) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z593,Z4746,Z593,Z593⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5400,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2036,Z6354,Z2036,Z2036⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7595 u28 28) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3550,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z779,Z4921,Z779,Z779⟩,⟨(R u127 Z1589 127),(R Z5634 u117 117),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2347 u125 125),(R (R Z6879 u108 108) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4205,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z941 u20 20) u27 27),Z5048,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1751,Z5740,Z1751,Z1751⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7049 u108 108),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z481,Z4567,Z481,Z481⟩,⟨(R u7 Z1141 7),Z5333,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1894,Z5962,Z1894,Z1894⟩,⟨(R u127 Z2868 127),(R Z7339 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z628,Z4787,Z628,Z628⟩,⟨Z1322,Z5516,Z1322,Z1322⟩,⟨(R u57 Z2093 57),(R Z6486 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7746 u28 28) u116 116),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3665,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z803,(R Z4948 u117 117),Z803,Z803⟩,⟨Z1638,Z5658,Z1638,Z1638⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6899 u116 116),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4291,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1008 84),Z5228,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1788,Z5772,Z1788,Z1788⟩,⟨(R Z2634 u179 179),Z7112,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4641,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1182,Z5353,Z1182,Z1182⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6054,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7445 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z657,Z4826,Z657,Z657⟩,⟨(R (R u91 Z1390 91) u123 123),Z5544,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2151,(R Z6610 u104 104),Z2151,Z2151⟩,⟨Z3325,Z7820,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3425,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z710 7),Z4857,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1447,Z5584,Z1447,Z1447⟩,⟨(R (R u107 Z2241 107) u123 123),Z6731,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨(R u65 Z856 65),Z4999,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),Z5690,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6957 u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4455 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1070 u69 69),Z5261,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1826,(R Z5828 u117 117),Z1826,Z1826⟩,⟨Z2683,(R (R Z7165 u104 104) u116 116),Z2683,Z2683⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z4710 u117 117),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1224,(R Z5378 u117 117),Z1224,Z1224⟩,⟨(R u7 Z1995 7),Z6202,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7506,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z35,Z35⟩,⟨(R u71 Z748 71),(R Z4885 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1555,Z5610,Z1555,Z1555⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z6843 u28 28) u104 104),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R Z297 u69 69),Z4041,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z901 84),Z5030,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1731,(R Z5713 u117 117),Z1731,Z1731⟩,⟨(R u121 Z2535 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z459,Z4506,Z459,Z459⟩,⟨Z1114,(R Z5294 u117 117),Z1114,Z1114⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5853 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2826,Z7301,Z2826,Z2826⟩⟩,⟨⟨(R Z597 u108 108),Z4768,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5405,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2044,(R Z6382 u104 104),Z2044,Z2044⟩,⟨(R u126 Z3204 126),(R Z7641 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3610,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z787,Z4929,Z787,Z787⟩,⟨(R u127 Z1594 127),(R Z5639 u117 117),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2384 126),Z6887,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4223,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5054,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1755,Z5745,Z1755,Z1755⟩,⟨Z2605,(R Z7064 u108 108),Z2605,Z2605⟩⟩,⟨⟨Z485,Z4582,Z485,Z485⟩,⟨(R u7 Z1148 7),Z5337,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1908,Z5986,Z1908,Z1908⟩,⟨Z2884,Z7377,Z2884,Z2884⟩⟩,⟨⟨Z635,Z4792,Z635,Z635⟩,⟨Z1338,Z5522,Z1338,Z1338⟩,⟨(R u121 Z2115 121),(R Z6518 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3301 126),(R (R Z7754 u28 28) u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨Z163,Z3694,Z163,Z163⟩,⟨Z807,Z4969,Z807,Z807⟩,⟨Z1649,Z5664,Z1649,Z1649⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6920,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4305,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5235,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u107 Z1793 107),Z5777,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2655,Z7122,Z2655,Z2655⟩⟩,⟨⟨(R u91 Z525 91),Z4655,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1197,Z5358,Z1197,Z1197⟩,⟨Z1960,(R Z6086 u108 108),Z1960,Z1960⟩,⟨(R u57 Z2939 57),(R (R Z7451 u28 28) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4832,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1421 91),Z5560,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6626,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3352,(R Z7834 u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3443,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z719 7),Z4863,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5591,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2256,(R Z6746 u116 116),Z2256,Z2256⟩⟩,⟨⟨Z271,Z3982,Z271,Z271⟩,⟨Z871,Z5007,Z871,Z871⟩,⟨(R u65 Z1703 65),Z5695,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,Z6975,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z428 65),Z4471,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5271,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1830,(R Z5833 u117 117),Z1830,Z1830⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7182,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z574,Z4723,Z574,Z574⟩,⟨Z1228,Z5391,Z1228,Z1228⟩,⟨(R u71 Z2018 71),Z6294,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3079,(R Z7510 u116 116),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z758,(R Z4890 u117 117),Z758,Z758⟩,⟨(R (R Z1579 u27 27) u63 63),Z5614,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2332,(R Z6858 u104 104),Z2332,Z2332⟩⟩,⟨⟨(R u7 Z305 7),Z4071,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z905 84),Z5036,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1739,Z5729,Z1739,Z1739⟩,⟨(R u121 Z2548 121),(R Z7011 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z470,(R Z4539 u117 117),Z470,Z470⟩,⟨(R Z1126 u94 94),Z5301,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1871,(R Z5858 u117 117),Z1871,Z1871⟩,⟨Z2832,Z7320,Z2832,Z2832⟩⟩,⟨⟨Z603,Z4774,Z603,Z603⟩,⟨(R u121 Z1280 121),Z5410,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2050,Z6406,Z2050,Z2050⟩,⟨(R u127 Z3245 127),(R Z7673 u104 104),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z795,Z4935,Z795,Z795⟩,⟨Z1606,Z5644,Z1606,Z1606⟩,⟨(R u126 Z2391 126),(R Z6891 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4243,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z961 91),Z5200,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1759,Z5762,Z1759,Z1759⟩,⟨Z2611,(R Z7078 u108 108),Z2611,Z2611⟩⟩,⟨⟨Z489,Z4626,Z489,Z489⟩,⟨(R u71 Z1163 71),Z5344,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6002,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7418 u104 104),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z646 u69 69),Z4796,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u91 Z1370 91),Z5527,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6538 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3305 126),(R (R Z7787 u104 104) u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨Z182,Z3754,Z182,Z182⟩,⟨(R u1 Z814 1),Z4979,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1653 u94 94),(R Z5668 u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u107 Z2438 107),(R Z6928 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 Z362 71),Z4379,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5245,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u107 Z1799 107),(R Z5783 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7134 u28 28),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4667,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R Z1207 u20 20),Z5363,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z1973 u104 104),Z6118,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2946 57),(R Z7466 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z683,Z4838,Z683,Z683⟩,⟨(R u91 Z1426 91),Z5566,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2185 u108 108),(R Z6666 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3359,(R (R Z7845 u104 104) u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z725 7),Z4876,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1485,Z5595,Z1485,Z1485⟩,⟨Z2260,(R Z6762 u116 116),Z2260,Z2260⟩⟩,⟨⟨Z289,Z4010,Z289,Z289⟩,⟨Z883,Z5013,Z883,Z883⟩,⟨Z1714,Z5700,Z1714,Z1714⟩,⟨(R Z2503 u108 108),(R Z6980 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z440,Z4482,Z440,Z440⟩,⟨Z1082,Z5275,Z1082,Z1082⟩,⟨Z1834,Z5840,Z1834,Z1834⟩,⟨(R u126 Z2809 126),(R Z7228 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z583,Z4739,Z583,Z583⟩,⟨(R u57 Z1244 57),Z5395,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2023 71),(R Z6330 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7529 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z774,Z4895,Z774,Z774⟩,⟨(R u91 Z1584 91),Z5627,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2342 u125 125),(R Z6865 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z4113,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z910,(R Z5043 u117 117),Z910,Z910⟩,⟨Z1744,(R Z5734 u117 117),Z1744,Z1744⟩,⟨Z2576,Z7026,Z2576,Z2576⟩⟩,⟨⟨Z477,Z4561,Z477,Z477⟩,⟨(R u7 Z1132 7),Z5327,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1883,Z5866,Z1883,Z1883⟩,⟨(R u127 Z2856 127),Z7335,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z618,Z4781,Z618,Z618⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5509,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2056,(R Z6430 u104 104),Z2056,Z2056⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R Z7728 u108 108) u116 116),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z799,Z4944,Z799,Z799⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5653,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2401,Z6895,Z2401,Z2401⟩⟩,⟨⟨Z334,Z4274,Z334,Z334⟩,⟨(R u84 Z1001 84),Z5205,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1763,Z5768,Z1763,Z1763⟩,⟨Z2619,Z7089,Z2619,Z2619⟩⟩,⟨⟨Z493,(R Z4635 u117 117),Z493,Z493⟩,⟨(R u71 Z1171 71),(R Z5348 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1928,Z6026,Z1928,Z1928⟩,⟨Z2908,(R Z7439 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R Z651 u69 69),Z4819,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u91 Z1379 91),Z5535,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2136,(R (R Z6562 u28 28) u116 116),Z2136,Z2136⟩,⟨Z3319,(R (R Z7808 u104 104) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3795,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u65 Z840 65),Z4989,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1658 u94 94),Z5681,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u127 Z2443 127),Z6940,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4413,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1038,Z5251,Z1038,Z1038⟩,⟨Z1818,Z5818,Z1818,Z1818⟩,⟨Z2668,(R Z7148 u108 108),Z2668,Z2668⟩⟩,⟨⟨Z550,Z4682,Z550,Z550⟩,⟨(R u84 Z1213 84),Z5368,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1977,Z6142,Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z7476,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z693,Z4843,Z693,Z693⟩,⟨(R u84 Z1431 84),Z5570,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2226 107),(R (R Z6694 u108 108) u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41515 ok41515)
