import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s40641 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 1044925280483328036) (lf 90117)) (node (lf 15235063971) (lf 9150566928849641881624) (lf 15235063971) (lf 15235063971)) (node (lf 125907840344261) (lf 7896161336625625464904) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778806309) (lf 1130534359763107882) (lf 6778806309) (lf 6778806309))) (node (node (lf 9887652990688889487364) (lf 1008905281637974068) (lf 7674728344649111994430) (lf 9887652990688889487364)) (node (lf 90068884532267569981440010) (lf 819754092120686644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 927853687049044106) (lf 981902373625217110) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007267) (lf 101165002031112) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 1117002667811340360) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 9150485880549023481910) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 16443179016) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 104458302767112) (lf 3219847) (lf 3219847))) (node (node (lf 10403094669) (lf 136348502573176) (lf 10403094669) (lf 10403094669)) (node (lf 34638576148527) (lf 116555346772026) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956382669815962) (lf 138004279394326) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260721) (lf 101166075904022) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1204359) (lf 774702708119928856) (lf 8560145025396877279270) (lf 1204359)) (node (lf 12148121765) (lf 83571340296216) (lf 12148121765) (lf 12148121765)) (node (lf 56630151028807) (lf 8412724213885960978504) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777063) (lf 138004280049768) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647185) (lf 981884783653765174) (lf 999913472794427462) (lf 647185)) (node (lf 97318390243469) (lf 116560312827956) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769924) (lf 1117010363788755030) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007221) (lf 114354578178056) (lf 2007221) (lf 2007221))) (node (node (lf 14295441557) (lf 116557293273172) (lf 14295441557) (lf 14295441557)) (node (lf 34638307581975) (lf 8043744286519220420662) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 137998104707084) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 999913472794427400) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 819738698957897752) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 123153758814266) (lf 1581121) (lf 1581121)) (node (lf 69825498701855) (lf 1130493677161185312) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408193) (lf 107756837699606) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 1035911486239457304) (lf 1071950177185087530) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 105564659515436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 117661435084876) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 138002668585030) (lf 15638257865) (lf 15638257865))) (node (node (lf 1302663) (lf 117657073008698) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 136351522422836) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 125359358771296) (lf 14027448523) (lf 14027448523)) (node (lf 16577781943) (lf 765702099425329160) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 14630469639) (lf 1253401) (lf 1253401)) (node (lf 136902151184567) (lf 125356540198966) (lf 136902151184567) (lf 136902151184567)) (node (lf 5839167513) (lf 134700106694676) (lf 5839167513) (lf 5839167513)) (node (lf 3195157) (lf 101164465569804) (lf 3195157) (lf 3195157))) (node (node (lf 999903581619609754) (lf 7822320290746845429784) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 141300197695665) (lf 112163071557696) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926708973726) (lf 1130494776941264932) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178833) (lf 101165405093914) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 11543830572) (lf 909834889216999492) (lf 581639)) (node (lf 15637880997) (lf 8265105209906579554348) (lf 15637880997) (lf 15637880997)) (node (lf 15570960585) (lf 963886876946251860) (lf 15570960585) (lf 15570960585)) (node (lf 1957999) (lf 666609712007053320) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 981890281211904064) (lf 5436088337) (lf 5436088337)) (node (lf 1369129474381430800) (lf 7527136373262611120182) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085556937) (lf 1117019159881777254) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056381) (lf 93463186325512) (lf 2056381) (lf 2056381))) (node (node (lf 12349341849) (lf 125353654730852) (lf 12349341849) (lf 12349341849)) (node (lf 1414164371814629418) (lf 1026926274868150330) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120770585) (lf 137999446966294) (lf 8120770585) (lf 8120770585)) (node (lf 3244321) (lf 720657308937617428) (lf 3244321) (lf 3244321))) (node (node (lf 12953329817) (lf 8412670144302153367576) (lf 12953329817) (lf 12953329817)) (node (lf 14161633475) (lf 8412724209487914467392) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564942032) (lf 1130511269750145062) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457383) (lf 1044936279357980704) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548871) (lf 3219847) (lf 8781415882289246978086) (lf 548871)) (node (lf 12013887651) (lf 123155503644696) (lf 12013887651) (lf 12013887651)) (node (lf 125907571875973) (lf 9150539933640156676168) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474179749) (lf 138000521019440) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9887797121270128132100) (lf 1116991672695062580) (lf 1071961172301365310) (lf 9887797121270128132100)) (node (lf 94569476931722) (lf 819754096684089396) (lf 94569476931722) (lf 94569476931722)) (node (lf 1679437) (lf 8412724221582542372950) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 909808493555515400) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122323) (lf 1035940073541779532) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 8265060179407863906358) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 134703328296968) (lf 14698569923) (lf 14698569923)) (node (lf 3285391) (lf 107756837699592) (lf 3285391) (lf 3285391))) (node (node (lf 12684894357) (lf 7895981166252251250712) (lf 12684894357) (lf 12684894357)) (node (lf 96111964126363120197550110) (lf 117654858416186) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810651) (lf 1130494776270176282) (lf 1810651) (lf 1810651)) (node (lf 3424565) (lf 999890383049900054) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 819738704393715736) (lf 936839987327451174) (lf 1335435)) (node (lf 15369412773) (lf 810742498040643628) (lf 15369412773) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 1008916276150272072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108013067185963174) (lf 1130514569895690302) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 385055) (lf 100064618692662) (lf 1071978764487606342) (lf 385055)) (node (lf 846771849111306380) (lf 963869284760207412) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989720716) (lf 1008926171754922074) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8121147479) (lf 101165404733448) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147925125) (lf 1026938371845161046) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091751) (lf 963870384271835190) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376054807) (lf 1130494775330652172) (lf 6376054807) (lf 6376054807)) (node (lf 3195149) (lf 1071984262045827080) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 8412535036313332006936) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 15435874362) (lf 175926222913568) (lf 175926222913568)) (node (lf 105784551419033653416149022) (lf 1130500274231050272) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178821) (lf 127550328717334) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 83571944439832) (lf 1071957878195994672) (lf 4630814725)) (node (lf 15503581351) (lf 109962706092076) (lf 15503581351) (lf 15503581351)) (node (lf 7047028805) (lf 8412724216084984234060) (lf 7047028805) (lf 7047028805)) (node (lf 16712016073) (lf 138004279394374) (lf 16712016073) (lf 16712016073))) (node (node (lf 1695903) (lf 126453166161978) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 918834384642457654) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 123153758896224) (lf 16040714443) (lf 16040714443)) (node (lf 141303956300009) (lf 909817289648668680) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 18143619768329) (lf 119855828156506) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526453) (lf 1035927978309894198) (lf 12953526453) (lf 12953526453)) (node (lf 8120885321) (lf 1130496974890811412) (lf 8120885321) (lf 8120885321)) (node (lf 3211543) (lf 909804095509413900) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293649) (lf 8412616101106624823320) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933595545776) (lf 8412670166292385923136) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843297) (lf 1130507971080994852) (lf 1843297) (lf 1843297)) (node (lf 3490133) (lf 8781587012478017601562) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205138888510980100) (lf 94567060717612) (lf 1071964475802632260) (lf 9740205138888510980100)) (node (lf 127555698213028) (lf 981879283881033772) (lf 127555698213028) (lf 127555698213028)) (node (lf 58829979623499) (lf 9150593983432754987092) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438291535) (lf 765688905285599240) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026940557) (lf 12886040640) (lf 14026940557) (lf 14026940557)) (node (lf 12953460909) (lf 8265006136212335362102) (lf 12953460909) (lf 12953460909)) (node (lf 1008921229322191048) (lf 16644030584) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058959936684220) (lf 909823886718533640) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 50031738740763) (lf 15436177510) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559221) (lf 1116998268757737530) (lf 12953559221) (lf 12953559221)) (node (lf 12691900401952093700120) (lf 138000118136854) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3162407) (lf 999900282278887444) (lf 3162407) (lf 3162407))) (node (node (lf 15101075617) (lf 954846692342661144) (lf 15101075617) (lf 15101075617)) (node (lf 55530505183301) (lf 125357211287616) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214564843680) (lf 1130525563401519142) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309935) (lf 7674728328156437577760) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548899) (lf 3408255) (lf 101166210400294) (lf 548899)) (node (lf 55528894275619) (lf 125354526933016) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 963880278534307912) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099004218327990436) (lf 1130531061630828592) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11610988677) (lf 100064886734902) (lf 8781695118660283990078) (lf 11610988677)) (node (lf 26941055131661) (lf 98964502691892) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1008923972731666518) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 87963077885960) (lf 2056371) (lf 2056371))) (node (node (lf 10268876947) (lf 13690830859) (lf 10268876947) (lf 10268876947)) (node (lf 99517816152213) (lf 918834387998048310) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531270608053633044) (lf 138002265882632) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3350935) (lf 1044942872669356040) (lf 3350935) (lf 3350935))) (node (node (lf 12684796045) (lf 774702705905336344) (lf 12684796045) (lf 12684796045)) (node (lf 106115691372719) (lf 1026940568519524410) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832804045) (lf 1130507970409906202) (lf 14832804045) (lf 14832804045)) (node (lf 3424567) (lf 104465953177622) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 900803497418096664) (lf 8560199068592405823526) (lf 1597603)) (node (lf 125905692565637) (lf 100067101294636) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 126457259802696) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 1130534361105285182) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187979) (lf 1116992772206690358) (lf 8781695136252470034526) (lf 1187979)) (node (lf 3288719399) (lf 981883683269722164) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 126458467762266) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 792721498568917000) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230218758660702340) (lf 14362402902) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107986675685277862) (lf 119858981978166) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14899929298) (lf 1130507969470382092) (lf 14899929298) (lf 14899929298)) (node (lf 3326221) (lf 6272640659568023879692) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 864774695634288664) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 8456585274) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195727) (lf 1130511269347491872) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211591) (lf 1071984262045827094) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 900814492534374444) (lf 1044931877553094704) (lf 11074183301)) (node (lf 11879637157) (lf 8043735273822407524396) (lf 11879637157) (lf 11879637157)) (node (lf 5436416009) (lf 126457528238156) (lf 5436416009) (lf 5436416009)) (node (lf 7181262891) (lf 1130531063375659082) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140957193) (lf 1138746) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 1008906378532044854) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 126459138850916) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410315284712) (lf 882796790993436680) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2214797333) (lf 15033524320) (lf 2214797333) (lf 2214797333)) (node (lf 16711622837) (lf 12214845494) (lf 16711622837) (lf 16711622837)) (node (lf 8120967253) (lf 1130507970007253012) (lf 8120967253) (lf 8120967253)) (node (lf 3326231) (lf 720657306387398676) (lf 3326231) (lf 3326231))) (node (node (lf 87046201075363972919787536) (lf 7896125281440327368728) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602263833815416992) (lf 8412679173491640680512) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6510223393) (lf 1130517866685792292) (lf 6510223393) (lf 6510223393)) (node (lf 3342681) (lf 747685503771656224) (lf 3342681) (lf 3342681)))) (node (node (node (lf 221195) (lf 98965375107124) (lf 127555697705030) (lf 221195)) (node (lf 32438747504683) (lf 125355869110316) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 1026937271729553492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902830) (lf 76970511663112) (lf 16040902830) (lf 16040902830))) (node (node (lf 936845490254913676) (lf 105562445430848) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 864788446912544912) (lf 9150449851752004452406) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322158224) (lf 16844505096) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1720444884563509310) (lf 107764488110088) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10404369013426501148682) (lf 1106026) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548469) (lf 13422362682) (lf 1548469) (lf 1548469)) (node (lf 1558297154224275530) (lf 138001460477974) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309863) (lf 999880487445512212) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 117657945423896) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 12885770304) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913024067) (lf 138001058709546) (lf 6913024067) (lf 6913024067)) (node (lf 3391859) (lf 8781695102167609573408) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204357) (lf 94567060045835) (lf 1044936279760633894) (lf 1204357)) (node (lf 12148056227) (lf 126454038577176) (lf 12148056227) (lf 12148056227)) (node (lf 8412670170696942895236) (lf 8265123239698251857992) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616103) (lf 16845832262) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046280383705464964) (lf 918834388602028086) (lf 8191291225207982391364) (lf 7527046280383705464964)) (node (lf 3288703013) (lf 864790092957876276) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082829) (lf 1035945570495938646) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224480056518695862450) (lf 12348211208) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295408787) (lf 1008922873824018516) (lf 14295408787) (lf 14295408787)) (node (lf 9002839869819446395028) (lf 954863183674900534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364884) (lf 134705744510984) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3383707) (lf 122052099489800) (lf 3383707) (lf 3383707))) (node (node (lf 990895282853200012) (lf 7896017195049270280216) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 105565935550622) (lf 1117012562409111610) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690034775) (lf 1130517866014703642) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244351) (lf 130854232637462) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 981868287690473479) (lf 8781650069469870669862) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 11543199788) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436416071) (lf 13422805064) (lf 5436416071) (lf 5436416071)) (node (lf 136904835916005) (lf 1130525565414785092) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695889) (lf 105557411708939) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 125356405981236) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 136354072559706) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 87965628104712) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517438318590189256710) (lf 1008926169741606919) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639157) (lf 123157516910646) (lf 12416639157) (lf 12416639157)) (node (lf 135254830145746) (lf 1130517865075179532) (lf 135254830145746) (lf 135254830145746)) (node (lf 3260687) (lf 7010528436916257636364) (lf 3260687) (lf 3260687))) (node (node (lf 14966595743) (lf 8043645190834743672856) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171377) (lf 8265042170506912530496) (lf 106115557171377) (lf 106115557171377)) (node (lf 122610245099727) (lf 1130525562998865952) (lf 122610245099727) (lf 122610245099727)) (node (lf 3342663) (lf 8191102050933888303130) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 954857688062918700) (lf 999903583229689918) (lf 1105927)) (node (lf 15637815463) (lf 116559775957036) (lf 15637815463) (lf 15637815463)) (node (lf 127557309112516) (lf 8265105231896812109908) (lf 127557309112516) (lf 127557309112516)) (node (lf 876589) (lf 1130534362313244752) (lf 876589) (lf 876589))) (node (node (lf 2214731785) (lf 900825487650652224) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 12214288438) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502259728) (lf 15301853284) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153058410180968632) (lf 999890383049900040) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 101165808427156) (lf 15301927012) (lf 101165808427156) (lf 101165808427156)) (node (lf 16711622809) (lf 954868679756480570) (lf 16711622809) (lf 16711622809)) (node (lf 8120868889) (lf 1130525562193559572) (lf 8120868889) (lf 8120868889)) (node (lf 3277083) (lf 81368558256148) (lf 3277083) (lf 3277083))) (node (node (lf 106113677910169) (lf 918817895323631640) (lf 106113677910169) (lf 106113677910169)) (node (lf 5033746499) (lf 8412697187890150195264) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 1130500274633703462) (lf 123710025113761) (lf 123710025113761)) (node (lf 3318163) (lf 7674638256163890004000) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1269899) (lf 954862086109429812) (lf 1044957171689521246) (lf 1269899)) (node (lf 58827831894059) (lf 1116987273641803820) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 136353669906516) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 720657306387382280) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 1026930675263766600) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 8265042165009354391606) (lf 3959840803) (lf 3959840803)) (node (lf 6107619411) (lf 134701314785288) (lf 6107619411) (lf 6107619411)) (node (lf 141303889002688) (lf 122058139484168) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 981871590588432522) (lf 16644104312) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356244527) (lf 112157300195386) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224371956933029675210) (lf 134703730999318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309867) (lf 855771894291628054) (lf 3309867) (lf 3309867))) (node (node (lf 3422871587) (lf 8412697165899917639704) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289283) (lf 1116998269160849472) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 1130514568553513002) (lf 15504007363) (lf 15504007363)) (node (lf 3252619) (lf 7010528450110397169700) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 828755801064947750) (lf 155653)) (node (lf 11476983971) (lf 981868290106933272) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342661) (lf 8265096218100487585864) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 138001058758704) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797105876965343236) (lf 1026919680147488820) (lf 936853181466984510) (lf 9887797105876965343236)) (node (lf 96218878664867) (lf 7084369478396991160372) (lf 96218878664867) (lf 96218878664867)) (node (lf 981897982156300426) (lf 119861129461846) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007251) (lf 855765297221763080) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 109960223506504) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 900819989488533558) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 16845832200) (lf 14698602707) (lf 14698602707)) (node (lf 3227907) (lf 936853181466918920) (lf 3227907) (lf 3227907))) (node (node (lf 12684845205) (lf 7084324427007554584600) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705591) (lf 116556688949306) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305051) (lf 138004682096662) (lf 15101305051) (lf 15101305051)) (node (lf 3309873) (lf 90164651393046) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335431) (lf 810731504870522904) (lf 8781505954281794551846) (lf 1335431)) (node (lf 11611185285) (lf 136349643374616) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 1008916274808094792) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365787996386) (lf 138004682702958) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 253963) (lf 1008906381149601846) (lf 1044949469739221062) (lf 253963)) (node (lf 846773498580123812) (lf 8043744285419708792884) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 936861435992506508) (lf 1008926170412744794) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023543) (lf 122052099096584) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 981902375571374166) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503578662) (lf 8412679167994082541622) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376054867) (lf 1130488178260787212) (lf 6376054867) (lf 6376054867)) (node (lf 3293449) (lf 1044949469739221000) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 7084369463003828371480) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 125351439925306) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451415) (lf 1103473178908606496) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440961) (lf 111055641034774) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 83572212711448) (lf 101166881488944) (lf 4630618117)) (node (lf 12282290339) (lf 7527172396562072010796) (lf 12282290339) (lf 12282290339)) (node (lf 5436416069) (lf 8412697194487219961932) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 134705073340486) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433735) (lf 119855827861562) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 12080627764) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 1035951066711900256) (lf 14966989007) (lf 14966989007)) (node (lf 16577650871) (lf 101166075904008) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619768341) (lf 14630838362) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639129) (lf 1026920779055136822) (lf 12416639129) (lf 12416639129)) (node (lf 6510272585) (lf 137998641578004) (lf 6510272585) (lf 6510272585)) (node (lf 3227925) (lf 1044936278015803404) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 7896107267041817853976) (lf 1318945) (lf 1318945)) (node (lf 141300197695649) (lf 918839885556187200) (lf 141300197695649) (lf 141300197695649)) (node (lf 1008928926708908190) (lf 1130496975964553252) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211601) (lf 8191210137324945391642) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1368199) (lf 11543085067) (lf 936856486981271620) (lf 1368199)) (node (lf 15637881009) (lf 117659287601196) (lf 15637881009) (lf 15637881009)) (node (lf 127557309112516) (lf 119860995244116) (lf 127557309112516) (lf 127557309112516)) (node (lf 69826438324327) (lf 76967290437640) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436219409) (lf 105560230330379) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 7822284278442500816950) (lf 11879702701) (lf 11879702701)) (node (lf 114912724066449) (lf 16643981418) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105565) (lf 855780690384781320) (lf 2105565) (lf 2105565))) (node (node (lf 101165808427156) (lf 126453166194790) (lf 101165808427156) (lf 101165808427156)) (node (lf 1414164371814629402) (lf 1035933474257109050) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12691900407449786155080) (lf 137999715434518) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3277089) (lf 828753600833699860) (lf 3277089) (lf 3277089))) (node (node (lf 15100813465) (lf 8486457120597125791768) (lf 15100813465) (lf 15100813465)) (node (lf 1017928978064244931) (lf 123158187999296) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1013431976714698912) (lf 137999849930790) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162479) (lf 1071957877122252832) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 828759099599880230) (lf 286731)) (node (lf 15235113123) (lf 9150593950447406153752) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 954873080621727816) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099005867797004484) (lf 1130514568956166192) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 11611021453) (lf 98965107228724) (lf 8560199081786545356862) (lf 11611021453)) (node (lf 95668988559498) (lf 864790088797077556) (lf 95668988559498) (lf 95668988559498)) (node (lf 44535388921925) (lf 1008923971389489238) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 936830091722391560) (lf 2023603) (lf 2023603))) (node (node (lf 46732801155093) (lf 112159515033676) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347856932) (lf 8412634131997808754742) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569875) (lf 138001863180296) (lf 14698569875) (lf 14698569875)) (node (lf 3293443) (lf 909834881834975240) (lf 3293443) (lf 3293443))) (node (node (lf 14832378005) (lf 8043555118842196099096) (lf 14832378005) (lf 14832378005)) (node (lf 96114251527134608856825886) (lf 14362001466) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305045) (lf 1130496975293464602) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 1044926379994693654) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597579) (lf 83572212318232) (lf 999890383050162214) (lf 1597579)) (node (lf 15369281669) (lf 98967589650476) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821732469624815622) (lf 8486529204579442917448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365787996326) (lf 1130517868430622782) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 647199) (lf 100062672109579) (lf 8781587038866296668234) (lf 647199)) (node (lf 846773498580074636) (lf 8265123228703135580212) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 1026940568922259546) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 84667093172232) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408773) (lf 1035945571099918422) (lf 14295408773) (lf 14295408773)) (node (lf 855785096552530086) (lf 8265123229802647207990) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 5839052823) (lf 1130496974353940492) (lf 5839052823) (lf 5839052823)) (node (lf 3244301) (lf 76970511745036) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 819738702179123224) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421881) (lf 126452293746746) (lf 106115691421881) (lf 106115691421881)) (node (lf 105785658228184424664121374) (lf 138001058627616) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195205) (lf 130849266253846) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 83572212875288) (lf 882802288686039088) (lf 10000375941)) (node (lf 15503646887) (lf 8265060173910305767468) (lf 15503646887) (lf 15503646887)) (node (lf 4899512329) (lf 1008918473831350348) (lf 4899512329) (lf 4899512329)) (node (lf 1117020816129425608) (lf 138004682096710) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695919) (lf 7114014727) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 954863182198292534) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 136354475212896) (lf 16040845519) (lf 16040845519)) (node (lf 141303956299961) (lf 765703198936973320) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214797335) (lf 119856096591962) (lf 2214797335) (lf 2214797335)) (node (lf 106115288703129) (lf 12214681654) (lf 106115288703129) (lf 106115288703129)) (node (lf 5839069209) (lf 1130500273425743892) (lf 5839069209) (lf 5839069209)) (node (lf 3227927) (lf 936825693676290060) (lf 3227927) (lf 3227927))) (node (node (lf 10625612834976808763408) (lf 109961363914776) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9445602264933595545760) (lf 116561118134336) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6510338129) (lf 1130511269615927332) (lf 6510338129) (lf 6510338129)) (node (lf 3178841) (lf 828752502127362080) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740205143287027277830) (lf 94567329153068) (lf 111063023042630) (lf 9740205143287027277830)) (node (lf 127555698294950) (lf 119858310889516) (lf 127555698294950) (lf 127555698294950)) (node (lf 58829979639883) (lf 1008922873220038740) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 792710503452475400) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11879587985) (lf 1116998269764829248) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 8412580088802280210486) (lf 11879686289) (lf 11879686289)) (node (lf 8265082710607389065360) (lf 137998104625160) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 69826438225983) (lf 936845484885409800) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738707987) (lf 126452897923174) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559213) (lf 105561572507706) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 138000520839190) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 855765297758978068) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454617) (lf 8043744270026546003992) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042054213) (lf 1026926276613275712) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214430625952) (lf 1130531060959739942) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3342703) (lf 909815090625691680) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 909828290939273254) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 9150611964845915668504) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 117661166649416) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099005867796758692) (lf 1130534360165761072) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 13758472325) (lf 864791188308672523) (lf 936856480001867844) (lf 13758472325)) (node (lf 3288703019) (lf 7822284277342989189172) (lf 3288703019) (lf 3288703019)) (node (lf 44535388872717) (lf 125358687682646) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 90162369576968) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190675) (lf 13691347020) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447573) (lf 8043735279319965663286) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 134704133701640) (lf 117112149942421) (lf 117112149942421)) (node (lf 3416479) (lf 1071964470836232200) (lf 3416479) (lf 3416479))) (node (node (lf 846764701211852940) (lf 94568200896536) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 106115691372703) (lf 1035947767908483130) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810645) (lf 1130511268944838682) (lf 1810645) (lf 1810645)) (node (lf 3522871) (lf 12348604438) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 954846692946640920) (lf 8781559997477323096102) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 954857684640153644) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 13422641224) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498697) (lf 134703328313412) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187975) (lf 100064618856502) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 8412724202890844700724) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 1035947769519194202) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 101165807435784) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447000599) (lf 1117010364392734806) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974287311014) (lf 981884782781349942) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135254830145746) (lf 1130511268005314572) (lf 135254830145746) (lf 135254830145746)) (node (lf 3162383) (lf 828753600296828940) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 83569997725720) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 1032250) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195679) (lf 137999447277600) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227975) (lf 828752501724708890) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 918828891043889196) (lf 882809992917844030) (lf 13221666949)) (node (lf 12416508069) (lf 8412670155297269645356) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874249) (lf 13691076684) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 1130534361910591562) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 136348502523962) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 1026920777309962294) (lf 16040452263) (lf 16040452263)) (node (lf 101553310987325458780586000) (lf 15301689444) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9445854497302812360888) (lf 91264163037192) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1677893641) (lf 1117015861950873696) (lf 1677893641) (lf 1677893641)) (node (lf 12953526425) (lf 1116992771602710582) (lf 12953526425) (lf 12953526425)) (node (lf 6510256153) (lf 137998641971220) (lf 6510256153) (lf 6510256153)) (node (lf 3162395) (lf 765693303332192276) (lf 3162395) (lf 3162395))) (node (node (lf 10805829785) (lf 8043699234030272217112) (lf 10805829785) (lf 10805829785)) (node (lf 1597507) (lf 117660629778496) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 1130525563267301412) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391835) (lf 8560036935707285307424) (lf 3391835) (lf 3391835)))) (node (node (node (lf 352267) (lf 864790093830291508) (lf 130854232637510) (lf 352267)) (node (lf 58827026571307) (lf 1035922479409578028) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385855918090) (lf 126458065109076) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 909804095508938760) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1204243) (lf 954873081225707592) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 864791192469504054) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229187940496) (lf 137999044263944) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018081) (lf 12348604424) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897410068490) (lf 868363) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548461) (lf 109959619084346) (lf 1548461) (lf 1548461)) (node (lf 122610245066907) (lf 138001863180310) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162411) (lf 1044916484390305812) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 9150548914451132366872) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342723) (lf 1116998268758081600) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504023779) (lf 1130507971483648042) (lf 15504023779) (lf 15504023779)) (node (lf 3424627) (lf 828753601907441700) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335429) (lf 105562176487435) (lf 1071957877524906022) (lf 1335429)) (node (lf 15369281699) (lf 1035911485635477528) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172895966150788) (lf 119860189937736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 138002266783818) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 139271) (lf 954863185621057590) (lf 8560226106682844512324) (lf 139271)) (node (lf 97318390292645) (lf 8265042163909842763828) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 14362165334) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 104457765568520) (lf 2040053) (lf 2040053))) (node (node (lf 117110136283283) (lf 1026937272333533268) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 116560447045686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098995421161226388) (lf 138004279394312) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178761) (lf 127550328717320) (lf 3178761) (lf 3178761))) (node (node (lf 990895282450497676) (lf 8264952076524132401176) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105565935485086) (lf 119855223881786) (lf 105565935485086) (lf 105565935485086)) (node (lf 69825498701915) (lf 1130525562596212762) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277119) (lf 104458302767126) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 981868290979348504) (lf 7010555475006696325162) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 94566456180780) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 116561923440716) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608659657) (lf 1130534361507938372) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1302667) (lf 105562444922938) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 126455917625396) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 14630764634) (lf 6375989319) (lf 6375989319)) (node (lf 16712130775) (lf 936836688792256520) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546404981246148614) (lf 1035947767908483083) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974297) (lf 9150593966940080570422) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510272597) (lf 1130525561656688652) (lf 6510272597) (lf 6510272597)) (node (lf 3293455) (lf 7010555458514021908492) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 8265006119719660945432) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171361) (lf 109964048269376) (lf 106115557171361) (lf 106115557171361)) (node (lf 122610245099679) (lf 1130531060557086752) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195211) (lf 8781397861293667696666) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 963864887317676076) (lf 1044939579503476798) (lf 73735)) (node (lf 15637880999) (lf 9150539918246993887276) (lf 15637880999) (lf 15637880999)) (node (lf 13960290500) (lf 963886875604074580) (lf 13960290500) (lf 13960290500)) (node (lf 827469) (lf 1130531064717836382) (lf 827469) (lf 827469))) (node (node (lf 3288473609) (lf 954868683179196480) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605713) (lf 1116992771199549494) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858317001) (lf 15435907174) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056411) (lf 1044926379994693640) (lf 2056411) (lf 2056411))) (node (node (lf 10738671764) (lf 15301640203) (lf 10738671764) (lf 10738671764)) (node (lf 9150449853405433594008) (lf 963875879145439290) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 8120967241) (lf 1130534358286712852) (lf 8120967241) (lf 8120967241)) (node (lf 3293467) (lf 909808493555531796) (lf 3293467) (lf 3293467))) (node (node (lf 123705863954585) (lf 7896161310237346398232) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624713411) (lf 981890278997311552) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490593) (lf 134702523793446) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440993) (lf 855785095008075808) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1400971) (lf 963869285364187188) (lf 1071978769453793374) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 94566456573996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 14228111444) (lf 120410282221763) (lf 120410282221763)) (node (lf 1666396739890462770) (lf 738671705165299720) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403094675) (lf 1035937874518523976) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 8412616117599299239990) (lf 3959840787) (lf 3959840787)) (node (lf 14430150867) (lf 137999849668616) (lf 14430150867) (lf 14430150867)) (node (lf 3162371) (lf 127555697704968) (lf 3162371) (lf 3162371))) (node (node (lf 10805797013) (lf 16644137080) (lf 10805797013) (lf 10805797013)) (node (lf 69823350956091) (lf 13690830906) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956933029675162) (lf 138002265882646) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326251) (lf 87965628104726) (lf 3326251) (lf 3326251))) (node (node (lf 11208532131) (lf 8486484142194890063896) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 918844282260521032) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 1130517867088445482) (lf 15504007331) (lf 15504007331)) (node (lf 3375481) (lf 7010555471708161441828) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 765703200816054310) (lf 286725)) (node (lf 12013854883) (lf 8412724187497681911832) (lf 12013854883) (lf 12013854883)) (node (lf 125908377215173) (lf 954873079279550536) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474425541) (lf 1130507971886301232) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 81000834017446539126980612) (lf 12080701492) (lf 999903577189695550) (lf 81000834017446539126980612)) (node (lf 783720904639398026) (lf 819754095341912116) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981896882577490058) (lf 9150566962934502342742) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056439) (lf 882786895388639240) (lf 2056439) (lf 2056439))) (node (node (lf 945853788618653843) (lf 963882479503720524) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12282388627) (lf 7896125297933001785398) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 134702925594632) (lf 14430134467) (lf 14430134467)) (node (lf 3252619) (lf 999903577189629960) (lf 3252619) (lf 3252619))) (node (node (lf 14832328845) (lf 7379472332187444281368) (lf 14832328845) (lf 14832328845)) (node (lf 69823216705583) (lf 981902372551442490) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853205) (lf 1130491477735243802) (lf 14832853205) (lf 14832853205)) (node (lf 3375413) (lf 101166210138134) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 810731505138958360) (lf 882796791127900198) (lf 1597575)) (node (lf 15369347237) (lf 10201579544) (lf 15369347237) (lf 15369347237)) (node (lf 56630687883331) (lf 123158724870216) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394278) (lf 1130511271360757822) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385035) (lf 1026920779659116598) (lf 1071971067906097222) (lf 385035)) (node (lf 792728653582860428) (lf 8265105214304626065460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989769868) (lf 123159932829786) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523817079) (lf 127550328324104) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235077) (lf 1008923973335646294) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578646) (lf 963870382929657910) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839151127) (lf 1130491476795719692) (lf 5839151127) (lf 5839151127)) (node (lf 3326217) (lf 1071971067906097160) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 7527091320773662916632) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 125352782102586) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364451407) (lf 1130494776672829472) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522881) (lf 114354578571286) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 10201653272) (lf 999900284157935664) (lf 2483200005)) (node (lf 15503515811) (lf 7822320301741961707564) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874309) (lf 981896876067078220) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016101) (lf 138003608223814) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695879) (lf 119856096297018) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 864791188308705334) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 126458870415456) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 882795691481792520) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 14630469643) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 1035927976967716918) (lf 16711622839) (lf 16711622839)) (node (lf 8120967255) (lf 1130491477332590612) (lf 8120967255) (lf 8120967255)) (node (lf 3277077) (lf 1071957875780075532) (lf 3277077) (lf 3277077))) (node (node (lf 35736342700049) (lf 8043681219631762702360) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197630113) (lf 7896161332227578953792) (lf 141300197630113) (lf 141300197630113)) (node (lf 1008928926440472734) (lf 1130500274499485732) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244369) (lf 882790194058133530) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9739988966106397196292) (lf 11543863340) (lf 999906881764573252) (lf 9739988966106397196292)) (node (lf 101166882275492) (lf 9150548925446248644652) (lf 101166882275492) (lf 101166882275492)) (node (lf 1663051) (lf 1008922871877861460) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 720652908340805640) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805715085) (lf 105562445267008) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 7896071254737473241142) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556881) (lf 1032298) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105533) (lf 882802288551657480) (lf 2105533) (lf 2105533))) (node (node (lf 1269787) (lf 15436144742) (lf 1269787) (lf 1269787)) (node (lf 1414164371814563866) (lf 105560230330426) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12691792315561036808216) (lf 134701314785302) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3195173) (lf 855785094202769428) (lf 3195173) (lf 3195173))) (node (node (lf 12953329809) (lf 116558433779736) (lf 12953329809) (lf 12953329809)) (node (lf 46734143692867) (lf 1008911878103760960) (lf 46734143692867) (lf 46734143692867)) (node (lf 1153045214564941984) (lf 1130514568285077542) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244399) (lf 8560145022098342395936) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 286739) (lf 3359103) (lf 855785095410728998) (lf 286739)) (node (lf 8338730055520019054755) (lf 1008889887871205400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 8043744296414825070664) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099005867797004452) (lf 1130517867491098672) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 13758505101) (lf 98965375664180) (lf 8781587032269226901566) (lf 13758505101)) (node (lf 1417261) (lf 900818886352912436) (lf 1417261) (lf 1417261)) (node (lf 5436448843) (lf 123159664394326) (lf 5436448843) (lf 5436448843)) (node (lf 2056419) (lf 999880487445102600) (lf 2056419) (lf 2056419))) (node (node (lf 10182836929063844724740) (lf 13690830855) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 169328347856916) (lf 918834386655871030) (lf 169328347856916) (lf 169328347856916)) (node (lf 1744981) (lf 16442245128) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 936856480001851400) (lf 3318163) (lf 3318163))) (node (node (lf 12684894349) (lf 8412490000317058220056) (lf 12684894349) (lf 12684894349)) (node (lf 96114251527134608588390430) (lf 117656200593466) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305037) (lf 1130500273828397082) (lf 15101305037) (lf 15101305037)) (node (lf 3359031) (lf 1071947978161569814) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 864774700399067160) (lf 1044926379994955814) (lf 1335443)) (node (lf 99517413499013) (lf 8043600165833586163756) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848774) (lf 125357748158536) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846502) (lf 1130525565012131902) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647215) (lf 100064887128118) (lf 8781695125257353756746) (lf 647215)) (node (lf 1433647) (lf 981883681927544884) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 125358956118106) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 1044919782924828680) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295670933) (lf 1035945568885194763) (lf 14295670933) (lf 14295670933)) (node (lf 9076653869361651925158) (lf 8412697182392592056374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 1130500272888872972) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 720652910891106316) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 100065759117336) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421857) (lf 868410) (lf 106115691421857) (lf 106115691421857)) (node (lf 105785658223678075989245982) (lf 1103486373048336416) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227973) (lf 999913472794427414) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 819749699241558060) (lf 936845484885590064) (lf 11074117765)) (node (lf 127005875298467) (lf 112161729380396) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259970569) (lf 123158993305676) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 1130517869235929162) (lf 7449960523) (lf 7449960523))) (node (node (lf 7600842271574581133446) (lf 9329000506) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 963870381587251254) (lf 12819226795) (lf 12819226795)) (node (lf 1071978771065200842) (lf 15033417824) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 136905775456441) (lf 792724797103849480) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1677910025) (lf 1035951068658057312) (lf 1677910025) (lf 1677910025)) (node (lf 136902151184565) (lf 1116992771199942710) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120885273) (lf 138001058529300) (lf 8120885273) (lf 8120885273)) (node (lf 3277079) (lf 999876089399001100) (lf 3277079) (lf 3277079))) (node (node (lf 10625756950164884619280) (lf 9150485864056349065240) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9445602264933595480224) (lf 954868682575216704) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6510338081) (lf 137999715713060) (lf 6510338081) (lf 6510338081)) (node (lf 3227993) (lf 738678304516898848) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1138699) (lf 819754097288069172) (lf 114361557975110) (lf 1138699)) (node (lf 127555698294948) (lf 1008900881645305900) (lf 127555698294948) (lf 127555698294948)) (node (lf 58829979607107) (lf 1026937270387376212) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584176538181550126) (lf 101164465094664) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14027071633) (lf 105562176995392) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 8486367065097252634678) (lf 106114751766673) (lf 106114751766673)) (node (lf 941365585509941392) (lf 137998641561608) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884563640414) (lf 1044931877552914440) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10404224882845061103626) (lf 126452293746699) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1581245) (lf 981894675969933370) (lf 1581245) (lf 1581245)) (node (lf 52232909905947) (lf 16845832214) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227943) (lf 882786895523250196) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454609) (lf 8265105198911463276568) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042086981) (lf 126456722931776) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 1130534359494672422) (lf 6913040483) (lf 6913040483)) (node (lf 3482023) (lf 936836688792567840) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 936849888703545382) (lf 1106053)) (node (lf 10773348923200854310916) (lf 1026904286380720152) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 9150548940839411433544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 138001461477438) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 864791193341919286) (lf 999906875724578884) (lf 112711552835717)) (node (lf 24741897609229) (lf 7896071253637961613364) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 1035945569153761366) (lf 5436448781) (lf 5436448781)) (node (lf 1859763) (lf 91262015422472) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235091) (lf 1117004866834595916) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 8265096208204882935862) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 138002668584968) (lf 121510330671253) (lf 121510330671253)) (node (lf 3449251) (lf 111055641034760) (lf 3449251) (lf 3449251))) (node (node (lf 990879889287708812) (lf 9150359763266782461976) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 864796144030826654) (lf 119853881704506) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810637) (lf 137999044624410) (lf 1810637) (lf 1810637)) (node (lf 3359035) (lf 122058139484182) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 963853892201398296) (lf 8781587019075087368230) (lf 1089541)) (node (lf 8412526040113556504708) (lf 981879282807029804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 1117002666804592712) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755017) (lf 138001863196740) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302673) (lf 100064887291958) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 123157382692916) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 14630600794) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 855771894291628040) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832446984211) (lf 117656804900950) (lf 47832446984211) (lf 47832446984211)) (node (lf 1107989974220161190) (lf 8412724203990356328502) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16510542034) (lf 137998105100300) (lf 16510542034) (lf 16510542034)) (node (lf 3211535) (lf 747674508655378444) (lf 3211535) (lf 3211535))) (node (node (lf 10805829787) (lf 10201022488) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744817) (lf 136347898544186) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025162959) (lf 1130514567882424352) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260743) (lf 828753601236353050) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 918828891312324652) (lf 104465953243198) (lf 13221798021)) (node (lf 15637733541) (lf 8486457131592242069548) (lf 15637733541) (lf 15637733541)) (node (lf 7047028745) (lf 136353133035596) (lf 7047028745) (lf 7047028745)) (node (lf 876645) (lf 1130525566220091472) (lf 876645) (lf 876645))) (node (node (lf 3288473613) (lf 9060728890) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 1035927976698921014) (lf 16040583343) (lf 16040583343)) (node (lf 12396576851988690042896) (lf 125352782151780) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153058410315284664) (lf 909818389160312840) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214797321) (lf 123154363039840) (lf 2214797321) (lf 2214797321)) (node (lf 16711688377) (lf 900825483422728250) (lf 16711688377) (lf 16711688377)) (node (lf 8120868937) (lf 1130514567077117972) (lf 8120868937) (lf 8120868937)) (node (lf 3195163) (lf 101165002047508) (lf 3195163) (lf 3195163))) (node (node (lf 12953329823) (lf 8486421091800106762264) (lf 12953329823) (lf 12953329823)) (node (lf 4765294659) (lf 963875881829974080) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 1130534359360454692) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211615) (lf 765699902281170976) (lf 3211615) (lf 3211615)))) (node (node (node (lf 614411) (lf 900818890580885556) (lf 999913478834339920) (lf 614411)) (node (lf 58827831877675) (lf 126455380754476) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 14227947604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040706222) (lf 81365337014280) (lf 16040706222) (lf 16040706222))) (node (node (lf 1543675923) (lf 963880280480464968) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 7527172402059630149686) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 137999446966280) (lf 6107603027) (lf 6107603027)) (node (lf 17249018049) (lf 111063023042568) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698143899) (lf 1138794) (lf 14698143899) (lf 14698143899)) (node (lf 1564735) (lf 981896874993221690) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 16442245142) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 792721498568917014) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 963853891597418520) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853827) (lf 105561572851776) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 1130511270018580522) (lf 15369789635) (lf 15369789635)) (node (lf 3506547) (lf 747687702794911780) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1597573) (lf 112159246352395) (lf 855775193363628070) (lf 1597573)) (node (lf 125905692565667) (lf 10201415704) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167501956) (lf 9150566955237920948296) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808136231) (lf 138002669437008) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 963870384875814966) (lf 1044946171204288582) (lf 253969)) (node (lf 97318390292621) (lf 109963242962996) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 136353804124246) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007269) (lf 107756703105032) (lf 2007269) (lf 2007269))) (node (node (lf 10268876933) (lf 14228185172) (lf 10268876933) (lf 10268876933)) (node (lf 9002857885867424645268) (lf 9150539923744552026166) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 138004682096648) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 130849266253832) (lf 3211529) (lf 3211529))) (node (node (lf 990895282853150860) (lf 810731502924365848) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 864796144030826654) (lf 123152416636986) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701911) (lf 1130531060154433562) (lf 69825498701911) (lf 69825498701911)) (node (lf 3350935) (lf 999903577189629974) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 1008889888475185176) (lf 855785095679164458) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 7822284272944942678060) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047028807) (lf 8043744298613848326220) (lf 7047028807) (lf 7047028807)) (node (lf 15638257893) (lf 138002265882694) (lf 15638257893) (lf 15638257893))) (node (node (lf 1433739) (lf 116557292929082) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 12080463924) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 1117012562812010586) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 999887084514967560) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279848181766) (lf 1035947770391609434) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953526455) (lf 1008906380545622070) (lf 12953526455) (lf 12953526455)) (node (lf 5839167561) (lf 1130531059214909452) (lf 5839167561) (lf 5839167561)) (node (lf 3326223) (lf 792710504929165324) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 105563317338136) (lf 14966579355) (lf 14966579355)) (node (lf 106115557105825) (lf 900825487046672448) (lf 106115557105825) (lf 106115557105825)) (node (lf 1008928926708973774) (lf 1130534359092019232) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260747) (lf 855785094605422618) (lf 3260747) (lf 3260747)))) (node (node (node (lf 188423) (lf 1035922481624170540) (lf 1071961177267748926) (lf 188423)) (node (lf 12416589989) (lf 954857687458938924) (lf 12416589989) (lf 12416589989)) (node (lf 127557309112516) (lf 117661971955796) (lf 127557309112516) (lf 127557309112516)) (node (lf 827437) (lf 1130534363252768862) (lf 827437) (lf 827437))) (node (node (lf 5435957257) (lf 963875882433953856) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 100064014319670) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573325) (lf 136354877866086) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105595) (lf 1071947978161569800) (lf 2105595) (lf 2105595))) (node (node (lf 101165808427156) (lf 15301959780) (lf 101165808427156) (lf 101165808427156)) (node (lf 34638576050203) (lf 981890277923356730) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510157849) (lf 137999044263958) (lf 6510157849) (lf 6510157849)) (node (lf 3178785) (lf 1071938082556788756) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454623) (lf 8043735262827291246616) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161584323) (lf 119859653066816) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 138001058676774) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490145) (lf 101165807747104) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1663115) (lf 963869285632622644) (lf 1071984267011932264) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 136350985551916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439491) (lf 8265123247394833252438) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023669) (lf 747678904554258440) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 13422878792) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 900819988146356278) (lf 12282405043) (lf 12282405043)) (node (lf 14698586323) (lf 138000118136840) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 130854232637448) (lf 3187075) (lf 3187075))) (node (node (lf 10805797005) (lf 1106046) (lf 10805797005) (lf 10805797005)) (node (lf 35738356211759) (lf 112158642372666) (lf 35738356211759) (lf 35738356211759)) (node (lf 9224371956933029609626) (lf 138002668584982) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178801) (lf 999887084514967574) (lf 3178801) (lf 3178801))) (node (node (lf 11476967587) (lf 981868288764755992) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 112163608428616) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 1130525563669954602) (lf 1876069) (lf 1876069)) (node (lf 3408249) (lf 855785095276511268) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 8191120071929467584550) (lf 548869)) (node (lf 15235080355) (lf 8486511163792654336024) (lf 15235080355) (lf 15235080355)) (node (lf 117111478853765) (lf 116561655005256) (lf 117111478853765) (lf 117111478853765)) (node (lf 125909316706469) (lf 1130511270421233712) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9887797121270329483274) (lf 12080734260) (lf 1044939574134489150) (lf 9887797121270329483274)) (node (lf 95669055742090) (lf 100067638165556) (lf 95669055742090) (lf 95669055742090)) (node (lf 981897982089117834) (lf 981902374967394390) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 81368558239752) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1026932874287022156) (lf 1220629) (lf 1220629)) (node (lf 819754100241744018) (lf 8043699250522946633782) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14430134419) (lf 138001460477960) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 1044939574134423560) (lf 3260675) (lf 3260675))) (node (node (lf 10805747853) (lf 7822194189957278826520) (lf 10805747853) (lf 10805747853)) (node (lf 69823216705567) (lf 1008923970718318650) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832853197) (lf 1130493676758532122) (lf 14832853197) (lf 14832853197)) (node (lf 3391797) (lf 91264163037206) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 819738704125280280) (lf 909818389160575014) (lf 1204363)) (node (lf 12148056197) (lf 7822230229749414133804) (lf 12148056197) (lf 12148056197)) (node (lf 98530627489893313900199942) (lf 9150593976835685220424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071984270166999206) (lf 138001460543550) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 253959) (lf 1035927979182309430) (lf 1044957166320730182) (lf 253959)) (node (lf 846773498580123788) (lf 117659824472116) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990904631520952460) (lf 9150593986731289870426) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147495) (lf 792718200033984520) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136316053) (lf 1008923970718318603) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512780695877238806) (lf 117659958689846) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376054855) (lf 1130493675819008012) (lf 6376054855) (lf 6376054855)) (node (lf 3178765) (lf 1044957166320730120) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 8264961083723387158552) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 126450951569466) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825364451359) (lf 1130496975696117792) (lf 69825364451359) (lf 69825364451359)) (node (lf 3547567) (lf 122052099489814) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 1116976279532273688) (lf 1044936280431722544) (lf 4630683653)) (node (lf 12282355879) (lf 900814490588217388) (lf 12282355879) (lf 12282355879)) (node (lf 44535120437257) (lf 981896877409255500) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 134705744511046) (lf 15638241481) (lf 15638241481))) (node (node (lf 1433759) (lf 123154362794042) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 900819985864540214) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 15033253984) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161192) (lf 90164651393032) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1677910037) (lf 14630871130) (lf 1677910037) (lf 1677910037)) (node (lf 136901614297241) (lf 126456051843126) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510272537) (lf 1130494775867523092) (lf 6510272537) (lf 6510272537)) (node (lf 3162391) (lf 8560145011103226118156) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293657) (lf 8265042148516679974936) (lf 53330676293657) (lf 53330676293657)) (node (lf 7121298999747529801888) (lf 8265096213702441074752) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1004422578034032798) (lf 138001058660388) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3342673) (lf 1044919782925189146) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760533807327459983364) (lf 1116987274648551468) (lf 1044942878038360132) (lf 79791760533807327459983364)) (node (lf 127555161342116) (lf 8265123224305089069100) (lf 127555161342116) (lf 127555161342116)) (node (lf 50032947060803) (lf 123159530176596) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324271) (lf 738667307118723080) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11879456909) (lf 12886007872) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 8043645207327418089526) (lf 12953460911) (lf 12953460911)) (node (lf 123709085524113) (lf 136347898544234) (lf 123709085524113) (lf 123709085524113)) (node (lf 1810621) (lf 96761721257992) (lf 1810621) (lf 1810621))) (node (node (lf 50029859659795) (lf 15435874315) (lf 50029859659795) (lf 50029859659795)) (node (lf 1414162721943142426) (lf 12885426234) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12691900407449786155032) (lf 137999849668630) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3227941) (lf 101165002440724) (lf 3227941) (lf 3227941))) (node (node (lf 15100813457) (lf 9150539907251877609496) (lf 15100813457) (lf 15100813457)) (node (lf 46734412161093) (lf 1026926275271098432) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005126304) (lf 1130517866820010022) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3285391) (lf 882793492593016864) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 882806693175001126) (lf 548883)) (node (lf 1351717) (lf 8486529178191163850776) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 8265105225299742343240) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003056068993060733092) (lf 1130525564072607792) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 112711552868493) (lf 100064618299446) (lf 8781650082664010203198) (lf 112711552868493)) (node (lf 26941055131685) (lf 12080070708) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 9150593984532266614870) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056403) (lf 1044916484389896200) (lf 2056403) (lf 2056403))) (node (node (lf 10182981044251920580612) (lf 13691314252) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 169328347742228) (lf 112162400469046) (lf 169328347742228) (lf 169328347742228)) (node (lf 5704818709) (lf 16844898312) (lf 5704818709) (lf 5704818709)) (node (lf 3326211) (lf 999906875724562440) (lf 3326211) (lf 3326211))) (node (node (lf 14832377997) (lf 8486276976612030644248) (lf 14832377997) (lf 14832377997)) (node (lf 96114251522628260181950494) (lf 1008926169741606970) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843421) (lf 138001058578458) (lf 1843421) (lf 1843421)) (node (lf 3408183) (lf 96761721258006) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 864774700667502616) (lf 1071947978161831974) (lf 1597587)) (node (lf 125906229502117) (lf 819749697295401004) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 9150611991234194735176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 1130531062570352702) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044590002182) (lf 12214919222) (lf 8560289163674697580624) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 119858847760436) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 1035947768177016922) (lf 5436465223) (lf 5436465223)) (node (lf 8523800663) (lf 738678302235164680) (lf 8523800663) (lf 8523800663))) (node (node (lf 117110136283269) (lf 1035945571368353878) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974287311026) (lf 981884781439172662) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135254830145746) (lf 138001058463756) (lf 135254830145746) (lf 135254830145746)) (node (lf 3293453) (lf 7010501415318493364236) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 819738703521300504) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 136347495776314) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195735) (lf 1130507970812559392) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162439) (lf 1071971067906097174) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 864785695515344940) (lf 999895880608301104) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 7896161321232462676012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047094345) (lf 125358016593996) (lf 7047094345) (lf 7047094345)) (node (lf 7449960491) (lf 1130525565817438282) (lf 7449960491) (lf 7449960491))) (node (node (lf 1187857) (lf 1105978) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 981884780365168694) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 1117015861346893920) (lf 1712209) (lf 1712209)) (node (lf 141303956185273) (lf 101166210138120) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143619751945) (lf 15033491552) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622745) (lf 100064014712886) (lf 12416622745) (lf 12416622745)) (node (lf 6510256201) (lf 1103486372243030036) (lf 6510256201) (lf 6510256201)) (node (lf 3293463) (lf 1044912086343794700) (lf 3293463) (lf 3293463))) (node (node (lf 10625756967207516225552) (lf 900803496814116888) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9445602264933327044768) (lf 8265105220901695832128) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332689952801) (lf 1130514568150859812) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277145) (lf 828753601639006240) (lf 3277145) (lf 3277145)))) (node (node (node (lf 106507) (lf 819754097556504628) (lf 122058139484230) (lf 106507)) (node (lf 1400875) (lf 123156845821996) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 125358553464916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 882782497342062600) (lf 16040902862) (lf 16040902862))) (node (node (lf 14027202705) (lf 105561572507659) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 864791191127326774) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229322190992) (lf 16441851912) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563640382) (lf 104465953177608) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10404368998033136959498) (lf 126453166358630) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685058221) (lf 1035937872303685690) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 134702925594646) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 936830091722801172) (lf 3260711) (lf 3260711))) (node (node (lf 8265006124671624741008) (lf 8412679151501408124952) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 97926090784102505085681668) (lf 1035933475868033088) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 1130500274902138922) (lf 7181475939) (lf 7181475939)) (node (lf 3359091) (lf 1044923081460072480) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 999900283486847014) (lf 1138821)) (node (lf 11611185315) (lf 1035911484293300248) (lf 11611185315) (lf 11611185315)) (node (lf 8412634141899923931268) (lf 963880279876485192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616135) (lf 16443179078) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 13758734477) (lf 900819990092513334) (lf 1044942872669372484) (lf 13758734477)) (node (lf 26941055082509) (lf 864790091615698996) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 126458199326806) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 96760244649992) (lf 1728691) (lf 1728691))) (node (node (lf 12147925139) (lf 963886877550231636) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 8412670160794827784246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364932) (lf 138003608223752) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3547567) (lf 114354578571272) (lf 3547567) (lf 3547567))) (node (node (lf 990895282853200020) (lf 774702707247513624) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105565935550638) (lf 14630469690) (lf 105565935550638) (lf 105565935550638)) (node (lf 1826911) (lf 1130514567479771162) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 127555697704982) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 963853892469833752) (lf 8560289140584953397286) (lf 872488965)) (node (lf 1368103) (lf 94565114003500) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 136352864600136) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 1130517868833275972) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433745) (lf 105557411708935) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 1008905281033994292) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 119855224012890) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 882793492458504200) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 117657073336406) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288719541) (lf 1008906379203444790) (lf 106115288719541) (lf 106115288719541)) (node (lf 16510599383) (lf 1130514566540247052) (lf 16510599383) (lf 16510599383)) (node (lf 3244303) (lf 8781397853597086302220) (lf 3244303) (lf 3244303))) (node (node (lf 12819112095) (lf 83571339903000) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744801) (lf 7896107289032050409536) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025162911) (lf 1130517866417356832) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293511) (lf 747682205236772890) (lf 3293511) (lf 3293511)))) (node (node (node (lf 882795696851353733) (lf 954857684640038919) (lf 909831590682116158) (lf 882795696851353733)) (node (lf 12416589991) (lf 954857686116761644) (lf 12416589991) (lf 12416589991)) (node (lf 128107132035269) (lf 13691240524) (lf 128107132035269) (lf 128107132035269)) (node (lf 876621) (lf 1130531063778312272) (lf 876621) (lf 876621))) (node (node (lf 5435957261) (lf 9329164346) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 100062672142390) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632502292496) (lf 136354743648356) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1121531563521933496) (lf 936839987327189000) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101715631349909) (lf 1035953267681312868) (lf 101715631349909) (lf 101715631349909)) (node (lf 136902151184537) (lf 918839882200645690) (lf 136902151184537) (lf 136902151184537)) (node (lf 5704851481) (lf 1130517865612050452) (lf 5704851481) (lf 5704851481)) (node (lf 3244315) (lf 855765297221779476) (lf 3244315) (lf 3244315))) (node (node (lf 15100813471) (lf 112160387203096) (lf 15100813471) (lf 15100813471)) (node (lf 5033730115) (lf 8265123235300205346880) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 1130496976098770982) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277151) (lf 792721500045443104) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1155211) (lf 918833289090400308) (lf 1044949475108126800) (lf 1155211)) (node (lf 32438747488291) (lf 11543593004) (lf 32438747488291) (lf 32438747488291)) (node (lf 113813212455107) (lf 116556689129556) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407076245678) (lf 693635708220506120) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812111379) (lf 1008916276754251848) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 7822320307239519846454) (lf 3959873587) (lf 3959873587)) (node (lf 5704933443) (lf 137999715434504) (lf 5704933443) (lf 5704933443)) (node (lf 17248821441) (lf 114361557975048) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698111123) (lf 9329164394) (lf 14698111123) (lf 14698111123)) (node (lf 35738356244535) (lf 1035940071326974010) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410684874907) (lf 16844898326) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244331) (lf 101165807435798) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 8265123213309972791320) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 12885934144) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 138000118366250) (lf 15369789603) (lf 15369789603)) (node (lf 3539315) (lf 828755800930730020) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1138823) (lf 774702707851493400) (lf 8191210143922015158310) (lf 1138823)) (node (lf 125906229436579) (lf 1116976278525526040) (lf 125906229436579) (lf 125906229436579)) (node (lf 47834058006599) (lf 981894678385999944) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798886) (lf 138003608961118) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385041) (lf 963870385144250422) (lf 1071967769371164742) (lf 385041)) (node (lf 95119232770189) (lf 112162266251316) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 14362329174) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007253) (lf 4697800712) (lf 2007253) (lf 2007253))) (node (node (lf 12147957909) (lf 1117009264881107028) (lf 12147957909) (lf 12147957909)) (node (lf 1499191) (lf 954863185017077814) (lf 1499191) (lf 1499191)) (node (lf 1098999269653250196) (lf 1130484879725854732) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227913) (lf 1044946171204288520) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 98966247473176) (lf 1302559) (lf 1302559)) (node (lf 105015575691422) (lf 15033172026) (lf 105015575691422) (lf 105015575691422)) (node (lf 69825498701903) (lf 1130534358689366042) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375425) (lf 1044939574134423574) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 1026904286984699928) (lf 1044936280029069354) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 864785693569187884) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4899528713) (lf 8265105227498765598796) (lf 4899528713) (lf 4899528713)) (node (lf 16712016103) (lf 134704133701702) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695883) (lf 117656804573242) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 98964503085108) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 1026943867457142880) (lf 7449862223) (lf 7449862223)) (node (lf 16577781975) (lf 1044923081459761160) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546408279781031942) (lf 119856096428122) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115288719513) (lf 1026920777712959542) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120885333) (lf 1130534357749841932) (lf 8120885333) (lf 8120885333)) (node (lf 3178773) (lf 855785093665898508) (lf 3178773) (lf 3178773))) (node (node (lf 14966841503) (lf 864774699795087384) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 8412634137495366893632) (lf 106115288670369) (lf 106115288670369)) (node (lf 8265145767599913156766) (lf 1103473179177041956) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293515) (lf 882806692369694746) (lf 3293515) (lf 3293515)))) (node (node (node (lf 319495) (lf 94567328989228) (lf 107764488126532) (lf 319495)) (node (lf 15637815461) (lf 8043744281021662281772) (lf 15637815461) (lf 15637815461)) (node (lf 15570903236) (lf 9150548947436481200212) (lf 15570903236) (lf 15570903236)) (node (lf 630829) (lf 1130534363923857512) (lf 630829) (lf 630829))) (node (node (lf 3288604689) (lf 963875882702389312) (lf 3288604689) (lf 3288604689)) (node (lf 1369121227842879504) (lf 7379562420672666271798) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085573321) (lf 15436071014) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056413) (lf 855777391849848840) (lf 2056413) (lf 2056413))) (node (node (lf 12349284500) (lf 1117018060974129252) (lf 12349284500) (lf 12349284500)) (node (lf 32439015923739) (lf 1008911876090232890) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120967193) (lf 134700912082966) (lf 8120967193) (lf 8120967193)) (node (lf 3211553) (lf 828750302298767380) (lf 3211553) (lf 3211553))) (node (node (lf 10805780625) (lf 8265096191712208519192) (lf 10805780625) (lf 10805780625)) (node (lf 15235326147) (lf 981890280339488832) (lf 15235326147) (lf 15235326147)) (node (lf 141302345375905) (lf 1130507971215212582) (lf 141302345375905) (lf 141302345375905)) (node (lf 3514795) (lf 999900283084193824) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155085) (lf 981883684142137396) (lf 882809985267433534) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 11543756844) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8043708269824413548682) (lf 8412697199984778100822) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056437) (lf 792714901499052040) (lf 2056437) (lf 2056437))) (node (node (lf 14161191059) (lf 13422911560) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 109963377180726) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 138000520839176) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 882809985133166600) (lf 3195139) (lf 3195139))) (node (node (lf 12684894363) (lf 1138814) (lf 12684894363) (lf 12684894363)) (node (lf 69823350956087) (lf 1026937269984591930) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224362949183415074970) (lf 138003608223766) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211569) (lf 1044923081459761174) (lf 3211569) (lf 3211569))) (node (node (lf 12013838499) (lf 119856968712216) (lf 12013838499) (lf 12013838499)) (node (lf 117111747322053) (lf 9150503904843137646664) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731139264549) (lf 1130531061228175402) (lf 57731139264549) (lf 57731139264549)) (node (lf 3424633) (lf 936838887815823396) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p40641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6fc0db8e5d1b0636f48a2805d01be02bc39b87050eda0e646f6915122eb45548b9c3a1063e0e5a1ccd165033e466489b829f1c0201cc1508e13055e06fc72e91451b0601740db8dbd01be02bc39986fd0efa0a3416e83a107320e5a8abc6db2296454472c914522ad459e0d48136a2cb459418f9199226e0a847098d1d01b6016c8b98dbd053e3804157916707360b440c38ded1ab6455401c87690dfa1c6c03281451b05459e8b99166a2cb45cc6de9165072d45ce68e9199226e0a7c700919d05a237b40fb82a11c260abc0399173072e0e848ba5173a33244dc1508e13053e38040fb82af063e45cc6c150f785ba43dc11c519d8386466489b82a10dc21b741cf839b067a0f428ccd199017646728cccd3f226e465c8c48dbd01a601bc37091991c020aa48ce81bf037639746c18d9f233e052468e519f80ba45148a99179015e0adc1288deca33b44dc8cb82c722c60e6a8cdc8090ea9466669f9137232e46246de80d322a60b1c037828d0db60a6c1458dd5005a00c402091771b3e020439386fd0ea646641cd80c9037e121c72e8d831ca603e42b7816ea33344dc8b191978dc2465615382ab00f60b348c8518fa26e1b8405880b5016e0e6c176918f054e464e155919183fa0a2a8c7d137016a02dc1cd82ed1c260e848a080b901620a3437086dd0db6023c07480e5090639646de83d11a3a394c8a9832900b601d46f682b1229546360db86db0b8e16f406581e90735434e24486db093612647258e3b1cb2018425783d508661ef472e84c70b86171c2e4852121a5462e40387ae8f7b12bc03081ad015e1ccc39b86fd0e0a1f043d984d30b32109a3acc75510121cd2004c16f0eaa1d6438087090e6a1ef4057800908dd46260db82c707660e6a89bd1371c45461e07c805d00e61b6c8bc80af04e209cc5d8816d172a1d4c2cd86fd230b1d740e6517981f201748bc5183873603341d084ab03964606057914d0eb945be1cf82c707a1450e348868500c60cc48a15137a2b2380489b917d1b7a45bc70983af072e0c7c1948d831bda01740fb82b704ba08e46ea8d1d0ed200ec06c814922ff1bf438d8064a2fb06dc1d8839aa2df456470091371b7a347402d80df22a60abc039916f037e06ec72e8d831b3e45140a4917b81f202bc8bcc7330e6a1cdc37e87010e0a1d743aa874b039a05bc2cc8138a2df0abc039839f07360ca41d08d831bda05240fb916ea2ef06ec89d5137a2b2380403982ad05a20b1c6f68e1303ee44dc1cb83a1076236f468e9175a2de05246c1516f81be454c02f81cb0eba1d8437e87050e661da438f80af047601ac2108e4aa26f45647009137058e384c1488d3f05a237b40fb82ad063e360c68e91731b7a05f40c3916ea2e7017c11c87690dfa1c6c06d915322e605240018064a2e7017c0a48137047245c63a687e70edd45be6cf80f90352017c6ad8d1d028a00e406d916d826e01943a388070e3545ae3af916990121d028b3cdbd22cb0ec47115163875e388a8acc07b22b1458624c8482a1d301f4874515f82fa34fa8aec74f03ee08e43868770a2b71dc4057870d0e7545661668286a2af432c72e40a78152029c8aac1f7047104ee0a3813aa2a7068c6c1515185ba453e057877d229b201c399514b81c60b743be86fd0e6602bc2578e4aa293170c8a3c5c9039d451625d8e4aa2870304061839ea28302d405b839ea27f0f441cd513d845243fa89dc6db227301e40bc51378d1e1a146c1853514c614ac72550bb8d4a42ea1ccc3291c450e5e1cc80c7072d44d616a867901920e6a3c9c69f07fe164428b47178e2e1e4a889d1130f29081e34f86d4840b08141038698a267023425451318d4a1bc2886d10d0f2944be186912d8ffa44ae4058786a2531a8489447158ffe1c543d183a4a2530bf418b5127837e0e6c06585c4a24b041c18651238d7a1a6c37a83410da9448610080328e331c643cf511f8d621bc288ec1c7074d446e1d3832522331e7c3c6c80f0f19445e34f84fb0b26048428c47898f120e9c38a87a2a22b2034889c80f0f094446179830ca21f04cc19247f38fe619ea886c80f0ff5442e0f485eaa2131c543c88324a20f20043c450c38d1a1a04861510586da1ba23edc2cb050913ce3ff88010fb513a627480b909e5440e34e860aa2031ac41bf8322a1ff1a841a48369062943f662a863118a11b6637986d8a1f743c4791843d1e2d43e616f90f78ed243d6403877ca1e70dac37450f1889e10e478d50ef8f6a43b63f3874ca1d702fc0628032840307fc1008698a1d3131c24350e7898606e42df50e58dea1b62871c6b90dad43862cd85d2a1bf15ac86590c8a1bb163425450db8d361b6286cc5d921af130c27850d581d60bc2869c42709a643463d78b89900e1f0229bc6850a662e22298c5370d1214c2867c5df0bba1ba2866c5d70baa1ba2864cd110ade345a2e0c07d07b643222dec5c1019216f2865c1b90bb2130c2e150c9892e130423f421f8466087c01950c78d1e1a0c862c59506e61ba2861c36d2183165437450bf8b1a1ba285ec6970d1206ec19744e789be139c06650bb8d8e1bbc3fd90b9901e203285bd0b718ce14fc64650b78a8a154462e50b589fe140401950b385ee0ddc1b0508fa11e421430e901e9773080c165824e8ae3166427c8570976f2edc2a2854917712ede5db855b179d) (ReplayFast.packedGroup 6 0x478e8d581b71b52036467f51dd8dc21b74348868506620f441cb51db87b214b421751ab827601dc1cc885d0012376415f805f2356031c0cf81bb036e363403880af0e6e1c143b68e0323b6384430c823b03e207dc1458deea35704ec03b80091bb20e648f191ab23b947963488685059a0e6c1cf833d0661478e03880731b1a37bc89d82cd23bf00b414551dd90ba0afc02f80af0e6e1c143b691d7063e46341cf8e03059a37bc0fb823b0c3238448edc26123b5475e02f823922aa07c46f782cd0515463618f918d072d46ae8ef91ab230f05f46d4413b873221740048dd9057e017c36d91971a5a45640378def02760e5c8eb91dd230e02bc1cf80cb23be36a46b581b11c1e47860f485c2a3bf068c6b551dd83ee0afc02f87370e0a1db411d861d1c11475e09d83971a5a034c6d4918d8762380a09dc00902760e628c3c06f033e06dc05780d31b5104ee6ec919722b237bc0fb82bf00be0c7c11c876f0e121d343b687050e6e34b4037885d027602bc0688cfe90bb12f4704413b833e0c7c6ec805f1ad646ac0d181b1227636a470780f301f646346a58521027500261cc82d10012465c8c3885d033e0e6c1cf833d0496380c6978291227f29d48eb8a7690d728645128663143921761cc91870012465c1688063227e06dc8be839b073e092c7018d2f07421b6c14891d9095612cc25f885d019a03b40f685c31ca92176435885f0cc621728ebc66314fd44fe16886e10dba475c1e8839707360c7c0df81bb1c0601cc89f8d6ca3af0aec03982d104a60ca41cb839f074206fc8eb91db23b234946908d27229a33aa8edcda91b8a33fc8a68d6aa3b301cc14880d52361475e25f84bd1c89461e004919722b20b441cc8df10652461c1cf51d58e9604da8e9c6db096612fc6fd90cb1bf9474607980f922ee362a8e7c065000604da8e6c0e3096645428e5c2dd23931ca48e3c8090efd471603e91c189820332305cad9146209d45a540098012094c168807723460e6437086dd0c16067c0df81bb036e0f441cb831f1ada470470151c3a37202ba8e0d1ad227d437e86f80aea37f1fe43a551bd97ee2fc43318beca37714b46b651b98e9646863fc8736a27f340c02e82b501b636ac6c791a1029203e486fc7390fc743b409b460b85a244fc00480772346018c1cc86e10dba0e6c1cf80cd07420f440be860b051a1f8a3c1c70d0f051f8e25586db21be027405491a923560b743be86fd0fc646dc26391b9035235ec3298bad02d232d28dccd971b2a194c33582550c2e36728dbd1b51b3606c46ae51b5835206b46bf50dfa1be380a8d9c0070851437e8d684ab2362036c36d8255049633cc68791991a36130486f8617196146c615a915100ba01846bb51af8ca635ea8d6c07100e6362a8ccc0e301b63452305c1fb009a01dc37086910d1e1a3433f8099030e0c5c082823521d609541fd860a80130b4403b91a300c60e6437086dd00120e6c1cf83a1065244fc1e880cd02fa46646f88d6d1c06363c15d81a900e212ac02e915101b6340a8d3d1a723520a3c8d5cd8d035235aa8d4cd8b035235a28d3cd630352361a8ccce031b8e0a3c6f8517b900e1d1a004c2d100ee468c1cc819f037e06ec0db918700e60aec0048dc51ac6361c6d08dd301be12fc8bd814919ed00261cc82d100ee468c8c382bb00e606dc0df819f001236a46b58e0f097e453467f517b80ba45ea8a6c05d007603640a48a6980ca02bc04dd14d0e3500261cc82d100ee468c004918703ea06dc0dd81bf033e032437082a300c61a34342828f01360ca4127825b0c45026e8cc80770db6026c06f80e314d236dc8b08db4a34b14b409f5199857601cc8cc877d0dfa1ccc8d0cd6d1c3e017425f80aea3330aec16f5187836e06ec0df819f1bde362c6b48dfd1b4e0ad4038805d097e037c05787330dfa1df46f882b5065244de1cb83a105c129a615d80730db612e43298a6904fa1dd43808735015e037c6c2856f1b71002601691770062006c37082d100ee468c15183990db6090c1cb9141073e0e8404c80c9033e06fc0db8489090e002489b8d6b1ac635746bd8d7f051e194c2b78a68a26f017489b865314ee194c25c86db230e0a3c6c38dd30ade32d28c3cda91b1a33fc707814901b2461a004c0091ad144fe37086dd016a039489f4dcb9b9633dc21b8dcca26f0aec0398e0b1b9e36d4727828f01be12fc8a840099b4e37bc6c58dfd1bf2037c15a807101f212fc2b7800887331b8489b919900ee0e648a982d123420a8c8d1c203051546868a9919d1c45467e30a842ea33b0ebc8b1c329072d454e1cc8dd51bda07cc02f9137051a1b848b1809d0152067c8a98dbd2312384c15182cd073e0e6c8c7c31f074243da8b1c3991baa37b40f9805f233201dc8c79137233a384c163829d1c0201cc15b919f22c60e7c1cd831f075e08e43b687f922861cdc06684ab015d458e89b9199053a380415b807300be06fc72e9145015e1cdc382876d22aa0c7c8b1519fa33a384c8c48dbd01b234728b1d163072d46761cc8dd51bda07cc8cc8077226e0a3437082d905460b34145802d22ee367c038919d22ca037c6de917d1c454676166919900ee0a2c011918f0956451406681bf1cb94596158805f015e454439b83a10e0a0e5c3b6831f04710e668cc9137051a0a7c1508e011c2601cc1579165033e)) (q (ReplayFast.packedGroup 6 0x37dc25e861d047e1db438287e50cd5325636d807d0d1e1a141cd80c9037e121c29c8031051632546eb51e18db635ec6b4807d059a0a2c1cd80310192121a50bc99100121b6c8f08a171af635a403e923e942f47844c8813b00120e6436d868d0d0a48f403e862d142e375c91fc2cd0516488401891dd090e0cf48f9c0c9073d285e3488685142e0cc48f9923e942f1b6c03e805d056a48ec19e83b1247e032c16684871bee369c01783d3097a187406f81a322ee2d1450b8133085e1ecc8d691fca47f1b6c03e868f0d0a0e7c06481bf090e14e4018828b192b37dc6fe861d0a5a325291ecdf91bca01ec166828705164884146802d03e247746da9177067a037c0d18d97073e01c40df9165097e393a8f0c00923c20e646ee86850d1a18b470c92398c3a336a8f0c073027600241cc868d0d0a0ec469e862522ea48ac90792390346037c89b84bd1c9146a636d807d090634d424c8e40a2eb37ac6f1861719b534f6039839902760ad40048d3d1ace369491284bd1bc534f609d923304c201cc1cc82b5001245d41478d63247a068c6e684bd226d264609d91e11a7a037c06d8991076233d24c8c991235207dc1cc865300be01d409d82b5072e0c7c8aa876b0e021dd4917c29304f934f61cc91a90ca648bc8f08991097201d409d82b5001244dc0d181a922ea0a3c148923d1a7a09846c3817d1a4d34f634686850c4a336c30c8d3d02fa367291ed23904c236828bac1f700be09f43b987750dfa1c043be876b22ea0b7291dc35306860e5a91cc68d0d0a18949078dbaa26f017c15a80af0e661cdc37e87050efa1db48aa831f226d48de1859235a25a1b1a8d4d22f23c226441cc84b900ea04ec15a923522b248dc8d48da719fa471e02f81a3015e1cdc382876d0e661bf438d914d0292370c0328261000a37fc30c823aa3530e6409d8075097226448f0922f246a48dc8e3915923a2017c15a80090d1a1a140db917d0762032c1cb831f068646a40be817b1a56352414b8dc304c218946ff8cfd0c32051450c51a980ea1b6c8d48d8b015e1cd439b87010e0a1d543a5816f027e15bc29085c71bf948de8ac80db19f9471e8ac9237034646a48e38da6a46f017c15a914ea38f45640dd913b01f6352415a817d1a5600fc04091c70e5148d6917899100be0e6425c807502760ad41469197246a33f406d914f034646a40be8da6a46b465c03b828d245e26441cc84b900ea04ec00482cd0516488401681f122ee48c48b2923381be036c67a5231834606a46c2522fa3c226441cc84b900ea04ec004922f1ad201ec166828705164884146802d03e235848bb80df1aba06848b2522f80ea0ad432981f7245609846788d6301b60a3c13e8775238f471c16f522b8d1a1a143128d81241f186466d51e19ada00248ee9221019606dc342869106620e5c90781b10db6478470f520f8012477491082cd0d0a1a44198839707420e6425c813b0db61a3c6f8865323b234bc0be8d8f241e432c70f856f245314cc2948c80a41f0e6400491dd24420b346f88653132212e403a813b056a3874071920ea4470a3c6934991801226446ee4a7980720192514c6db036247846f449918732002409d92231bae194c6b386e106ea48a46d283b1072e0d0c1a28339245618bc1308cfb054637041478a7b14f228dc4c88a290d4a051417a922da25e1b1a915c68d0d0a19fc3128deb19b62eb46718abd237a18c417a83a719a61e8430687138e26083c3c3830aa4530e64004813b2446375c3298d6700ba12e403a82b501be068c05787330dfa1df417083a1072e0d0c67d922782922872912c1a304c233ec8a68dc0a447359c25c8075056a01ec1668287051600b410b91771b8236240d492211b4a453467d52218d221a140db917d06620e7a90fcde50c3a38f28e4d1c9010948764048728a29f453c16f5211801204ec90d83991bc6185c9088deaa437038c06a92199bce1c2469452118732002436d8de3097a47ac09d82b524320b7c3be86fd242232d290cc28f1b8209846ee521784c2386a907c1f700be1b6c65a8bad241e05a437e80af0efa1cdc170870507421db41cb9215863e4552909cd890c3a3652908c7330ee609fc0b480af01b633ea907c7330ee602bc0b48280a41b18746fb520b80e6017c0fb91ab241309f43b588090ee946868d0876ca40f07a41e851e7a3ce336a87ccde51a2246ac06d90f8a40b0684057808324071ccc4038726a40300dc8ff806904761c6c00886fd0f5e10a2384c4c10e111cf625c84bd1c791c463dc80af0e221cf28ffc7690ee21bf4386871b0f6e46ca8fec70523f71cdc05751f9a3320ad436d91ad1b1637dc67e84bd19622ea40b491f7815e1ccc39b86fd0e0a1c6c3d991b3a36601a28fac7f90f6547ce1668df0a3e30a7c14351ef8ee21f643db51ed99b62ea413a82dea3d7017c0308de2a3d301cc15a86db23d212cc66d8cb1175209d416f877d0dfa1ccc3b480af235605a46c451e98db6379c72091ab097a1dc438687b7085210b41ec85211c9a131c2e351e58476478e0f8828aa35707dc11d518d8986217402f86db0e12382c8b0c5c70a42382430e83d9085d1c2603b86db22c104ee8d5809d02760e640048dd9057e017c6b591e323ca37bc0fb8cff01b236a40be918d1b1a08e407c876f0e121d3409b8145030e352a8f3c2751751) (q (ReplayFast.packedGroup 6 0x182e14686910d0a182a66ac28d0d221a1466a860b865e182a66accd515de0d541a98b4d13561a14347854d0a6a2c9266ac67f0d221a343428335067a096c306865d17cd0d9633f86910d1a1a145a7832f066a094c12d860d0cba335217dc36306ca0bec17b82f504e21d02929d21b065d1d063a08d07027633ca3a0c6db24a6364403c8d7124ae36bc0da817902fa03ec6988d5101a205143a052579ae203640a48741a4aa016c032871b0e3a201c40487690e8245546ef810d1a620a541488dc904a23812086c181021a354292ac037007234c40c08d50a4a7016c039924f0276494c1cd80c9033e06fc0db8d5d1b36361406c8149026e1d1c3a688070fce1c6c39c80af097612dc25891e11b2d494e6c79251867a0d24542413ba49e1b8436f81bb2436474450b839b027601fc0ce91891c05493e16a924d858e1c0209dd21b0dc219fc348813b075e0c5c55e413b83761b8436e813b1a5a0b540be924b942e0f428e8c1bb0d221a1416c870105aa285c1cf91d10661492617b838306c5347e0a481451a8a05f468f524785aa49162628674901b203c4069130a4871d04404871ca483362c3298d96a193432467945a78956132426284cb0b4e45440718e551c9a15bc6cc45a782d2169c6cd522b899619d2908d21105b21b8436e870105aa48ac1cb839f036e0f42915d211245648fe3488685066148f626280cca4730abc1588dd6a4631854338522b85b21c0416a86e10dba44d41e881b7073e47461258670a34b01746fe8df723a206c48d2522587b2004a89ac397049644d2911c4bb1bc5486e07d9176a423483416a8a17241f032433a520d85b21c028f6cdb5034635ea89fc2f5227d479e9188d5d034235823f1cda7034635a2334c7e300be1ce43b780af0cd20902699cd33244634aa8f0d1a91aee00dc8eec14900c9459603d82cd050e0a2c14681f122c9476636d84832352122401b8082a38f07dc30e8240a34f017c8aa920d047d45d60579137a342455287ccd691a9233f46f5c145026d34f606d80d519d534ce14b82911b8532563b08a798ff21c7a514c05f14f126463298de492cf05240e547e580ba02bc8dc813e8e1b03cc07c91368e0b1b6c514470180120e6436d868d0d0a04ec15a89910e1a37946b3921b00fa01743168de3097a1f9464a8dd700e61c041cb831f12ce36940db917d0196121c01791771b1206a407c80af0e6e1c143a5813f1453148429685c71bd1259e03984bd00ba0ad40d192251bd6185c8f3914e8e031c3400489911bca0e6409d87e5192a375c0398de3097a1a14346862d2436359c38082b507420ec46d281a3244a46c46f582750c2e2ea23f2cde3097a359c02e921b056a1a44342833123ba0e5c0db92210742032c1668a291bae01cc37ec0af0e661bf43be82e08e1b0e6409d82b500121b6c348868500be1f9419891dd072e488405e80cb059a259c243802f07a60f6c8bb8d331aee35cc6b484bd0c3a46ac3b8870d0f6e10d42144d33a35a0e8402f82b51be238646c781f7097a18740d4823b23b21db469787050e121cdc70e8a7381c602ba4b3c7e51322386a3f2c05f0e0226441cc813b056a0024346868524761f94130862512ce35ec6888e510c3228640a48db522fa0b346fc91e721f1259e130820f00be0ad436d837514e634f46998a750442337c4b38cb117522aec332914f05ea05a489fc30b22260d8a724c80f0f2934ce69e8c9514e60ad46994d3d8c3218747244d33a476017c66f89671432479c3328cfd1bee35a46ff91c7028a11046d38d492402061c69547e580121f941334c9580fa1b6c166828b0062121c0648a1787360cf41cf47e58e0226441cc813b056a002434686850c5a1f946e78dcd19ee29cc25e861d142e374421d8c310c8e19546684a1799ee373402f86db0e1217046938dcb24011f961cc813b1322017c15a800903e61f94688921f0e7a38f406d823b087e47fa3f2c399027626443f280090d0a1a34316923b0e02285c30e86631a1e1b8451281491b6645f416682a31bee0a3c89f4a17827629cc0f980090d0a1a34316805f07320ad411d87690dfa1c6c50b8d0f007605340324a7381b603548cc870919d5285e1cc84bd0ed21bf43be813b142e0e6409d82b505be47b4146915919f9285e3b486fd0e4e1c6c03e86db007647fc032843b086e052450b8db71c6e45f41ed80cb090d285e03e86db0e1213042e08d33090601bc14b848901091f9602f82b50db635ec6b18cf11aee07cc06d84bd0c3a08ec8ff843b086e35f42e08d728e0326441cc813b056a00243488685142e0e5c19887e50e02359c91582611aee358c30e828f24151c06004813b1322285c3f2826f00e61a14348839706620c7c1cc86e10db61a3402e8c9500fa18b438091751a7a09848be82a31b82032c147848714e600bc9089137a2ee3622380c0090d0a1a341cc813b1322285c1cb831f0d220cc43f2805d0c5a09bc03982b503ee45543b587010eea09f4147829123c234f41308d271b9a33dc0be84bd01b6469c89b51e1a41e48e47244c9580e60ad434686851bca07dc8aa876b0e021dd413e828f1b9e0984312920f1ca11f961cc91e10fca37e46f2807b059a0a1c145922107360a340f88db5033e06fc0dd80df1c9e365c25f807122c91f9602e8397063e0e6415a868d0d0a18b464a82cd1bae) (ReplayFast.packedGroup 6 0x5f401680fb1a62354403780d5007e020439487271012201c3bf877311c60a2c15682de91c734c40378e051be60abc13e81f703ea377c6e482531c2922ae1458df28f2b2cbc37086db0d1a1a1436e8795115628bc92883c9079a0d540da817902fa00b40f482a705560a2c1298261044a032c16786250b86332447183831695238e36d8bb1172a2ebc5ce8ba3174e166c3188e5a91572cbc37086910d0a0cd419782472346094c19e82a3146d1e5659786e10d221a141d08a3711520cd4197824723462fca2d3c13b1b221e542d388a987422bbc50b8bb08b4f043409d8d910f2a1c646c682b30b4e362c8d692591b1207dc679827d01b61dcc87a82dc8b4f1b743708719027636443ca9251079a169c6c6810d05960b3c6c48d9f00be2eb44548ce7169d22a615986db07060e1c37588ab1b3647348658d988f2b169c38c8d8d02763644159810d0d221a1418f82471b120cb402f833d06720d0c454826f059e367c3ca8d85034a0e8c06f88e322a212f46ca47959b3e363415986db175a1e545fa83870dd6366c8658d9911c647323cac6df0cfe1a3c1bd8abf14420bd41b38795101e1e1418681070216146463b4a37946e29ec1bd8a3e9153017c6c591ad03ee48248aa45a78276364438c810d0dc21b7492b8d8919aa169c1e483cd067a22a292bcd91165e1b8436e91a324b2495c51b8a7b06f628fc19e83c8a4af1b8492b52599b221b8451792578546094c6c7525195de2d92517ca2f146d169e0868719165e04ec37086dd046e33541d083c9079a0cf42d34b2f8dc201ec03b82a710bd22a636d81b903ba35746cd8321169e2cbc2cd8b368b4f017c38c8d8d02763644159810d0db6494492b88a9169e22ac59792270ed2201c3be82dd019e038c0668d990b4e432c6cf86eb1b35495e09d8ce71b21494609d8d9119ce2b5a913c05f22aa08e48f18d8a99ab04ec6c48d910d221a146ae833506422bbc56b413b8e3204ec9088d8c97e7094c1514719821a1c649278bf3037633541cd4bf3821a1c645f98397226b0ebc6c74bf3821a335408687192312361434886851aba2fcc198923b244e33ca5f9d24f073606fc6cd8d5d033e02ec8c48d8504a244d48d18d8719e60e646c591ad097e0aec8a64719975a1a443428bf304ae0cd438c8aef05d228be53d8383145d2bbe577837707062fd2577cb4f06f62bba38cc68d0cfe2fcc12e82630c1a1a443428257066a372471792510e32180c59f4719975a0b6417b871906c5494666a8bf08e330e9438c879499ab0ba453b4bf3975a1a44342832f17e60ba453d8cd5145d2fce3488685065e2eb45f98aef17ea33561c18e1497e71a44342832f175a38541bd8377169d285e1bf8ad6821b04345d6499d83d20f323a0c2810eee1fe43b682fba3560be630a866e8277493c0dd91d1142e380a086c6910d0a0bec3ca880f0f0a0be4927810d0e822a14198824b027619c4380413b8cfe1a3412882590c1a04ec305821319a51d060868d8e84e31abc2ce86f0821b0be4927828d22b2043417d8795101e1e1436d8a17247645f40cf81bb037e36146ae8d8b235a366c1388cf3029228844d589fd067216944ce914d0c150be608682f905f61e54407879f0e8238145f9825d1b920e9492b4bf385f238523a0c10d05f236446b8828d06ca37cc13882fb0f2a203c3c2828f052234c40c08d5101ea1d04305c2f50615043617c82fb0f2a203c3c2828d063e0bdc3058a8506ca37cc138810d1bbe2d3670a825304ae37241478e04821b0c7c542828d06ca37cc0398d71021a0a3c14a8e051a62341c5a680c9033e06f40da8e2d1b5e453425b84bb09622f9e8d48e28969b039c6b880790db605e40be8021005e36bc0d1914d0956033424382c9152f38a425c8e3086cb01e41b2410d9c2a01e41468dc9061609746838e05021a34c41488df303fa0a22086c0db24aa35c40c08d5101ea0514514924302192a1692787bf83760e7a305c2f7063e0be417d8795101e1e141468d9122b2493c1cb839f1b1606dc6ae8d851b1e48ec1a483af1b1a33cc14781490616267217cccd505f10d961448287005a031c89d42f98c160dd417d8795101e1fec3c2828d0dc21a4434286dd05f20d941bd8a850f7e01e41978aef07920b9c1438df08f7f0a346c587bf00f62a5a1b2c37506c92a5e0f88288950b19fc3468a85067a0d1419c8bf517e62a5c35286c7061618bc107860d17cd2a1633f868d169e2bbc928835506162d3410782130d4a1b1c59f862f0c190be630583750d221a1417c8a8485f71a4434282fb06ea182c1b382f905ee2a1617a87bf06ca0dec92c8a8504a6494419a8aee950b01e4370867f0db61a4434286dd065e2bbc54283cb062e06d407d8178a4b31a44342925924a243fc1978a84a4b31b8433f8691152e2bbc19c83148f7f0a3436d8d8b00f60a24143801b006207f410180b701960ab416182cf090e361c6c48d8d1b3e365c14b805f047201d425c8d230ee202643ec84890e761efc23883d71b26127c6cc80e3015e0e1c67252578cfe1a34131860d17ce2bbc59f821324a12f9e19e8339152e084c5f34ce786423572305c60b19ab0e0c6724cc98dc21b7412e835506a60f346738a2103d2157c664460b86ea1b8434886850dba0d941bd8cd50c16094c12e833515de0d541a983cd169a26ac0f4855f166d)))) (q (q (ReplayFast.packedGroup 6 0x96c243852d1bfe0f4c943519f8192031c06080bb0db638a42438e2700620f4c296919f049d36ee03991b322e206d40cf80c90176016c36d82b9229a36ac6da825b090e36ec6d983d30a5a4a1e2208426a4fb14b45c651b3a41645c40b2810d036a06ec0cf80752366194c6f98da7058237c4129914d1b8546ce18f917100b646cc93e861523b637341298e18a50b37541298e22a4fb032406380c1049e19e40fd8dd4a36701d49059171036a06ec0cf80c9018e49f433c80752416016c30a91db1c4e36cc8d98df6a4fb38c46de8e0123670ae48a651719126059408681b5037a06ec0cf805b1ace35846b88d7f241603649398d6900e60ae405787330e6e201c3fc871b0f6646cc18f927d1af6194c8b88d82a4fb032406380c10176016c36d84871aee00c41e983db049e35cc30a9277886e10a28d9c1bd1afe49cc0dd8d711126359c9058d69057206d46b080d9033e016c03980af0e721f9c3cd87370ff21ecc39988070e3645c46c186eb071a0e8c6b682571ad545c606480c700b619e445c86151aee360422091b297e7173c26c48b98192031c3108678912706d40de81bb033e031c02d88b917e635846b88d7f01b20af4939889324ee02bc39b87f90eda28fe06380bb22aa08e48f18d68912706ec5f98d71057a06d46b080d911721a443428237066a0594086805b0dc21b741e68d6b0746224c51f4bf3836a45c45f980d9246636a25f9c8b9036a06f40cf80c90176016c93e82bd22da2bbc0a48d451b720604692806f25021dc43ec8bf2a503031c05d91550472478c6d3516d80b6473c3ec877104720034002916ca2e322e40da81bd033e031c05d805b24fa0af48b892811b7205248e787d90ee2455411c91e31bf9473e02d87230e9e473a8b8d27d057a22e40da819f018e016c06c80d11a4a060492e8d451b4e051407a915522e204da940d27d057a22e40cf80c9018e016c94087e70e721dbc11c823f001618540578679250712fc8a25281a4fa22e40dd86910d0a08dc19a928124e24a0c5a851a1a34208fa941c1b50192031c375927ea5031d8c93e88b903761a443428237066a06d406480c70db62ccc93c86eb11de49fe33a8dbca4fb22e40dd86910d0a08dc19a81b5037a067c02d86db24aa36bc71680d90292019438d871f0e42201c3fc87e70e8e1d84938813d166616740e652798db62ccc1bd8acea4e31d8c3a6819f00b6052409e85990399259e057838d0e721f9c3cd48ef833e259a45cd27102ca04340da81bb00b61b8436e8d611ae2036415e9279079a49bc1d18a3f11720e0c4774a3f836a35840dd8d71074606f46bf9273033e031c8a8828d06ca35a413a8a3f16d549e60de8d7f24e606ec6b882bd036a358406c8165021a067c06480c70176016c36d9277015e1ccc403872724f2348401b808301021224146848306ca35ec6b4865324f719d46c1517fa2fe1cca93cc1bd1afe49cc0dd8d71057a06d46b080d9033e016c0639277015e1ccc403871b0302350c01c814f00c949de039806f1ad249d692e8d20a4e712ec6bb5271836a06ec063805b064249546d780d90292019438d871d100e202439987470e5249c405282b1056e38146f9836524ba0a340408d30a4e306ec0da8daf029206f4716819f00b649c46a880f5027214b47135271837606d46d780d9037a38b40cf80c90176016c0c08d3100de02bc25b84b109764764714526f9c0a0c846b5526d858e1efa935c0f9035201cc1ae832102da465c8df8756a4d322a45b251919b8a37bc03d9190a4cf499c6cf429b83fa0a6a933c35d1c0149962438e0a8f5b1fe43d6526383fa0a9a930c2c31bad497e3ce87b8a4bb01dc14e8286a4b70b2433a5203a40602ba3acc0af0eb205b25c4c0af09b22e24399525981b203446d2817d1a51495e07a8d66a4a737bc1ae8e04a41701ec165429b80f60a6c1444aef828a2bba904cc950395473602d80d1239935360a28d4ca39b020403391a394f21caa8cbc0f9026d43d60dd8ce7858e0e6a66ac153029a350a664c37b074931de161828a97eb1a44342925302b12fce39d872f015e12c425b84bb23b236d23cbc80b0f2d2e8e02d80d90346072c09b8b4fa37e1d82597c6e10dbe44ec07d819d00fe347c6a18aef829e3582398c79d0e612afe3ec872e94f746246c647798f2a1e8a165c20305960a2a385c77900261f643854a3f819206f433a8a219afe1bac6c1409b815e026c0334a17942e35840aa8cf0942f05340a58cf491c70ebc1cb47ff8d4a1b1a3e9c80b0fa51e5640087fe8eff1cec0574719a312465a2d3c143061904ee17a830c821b1b6c086871902762cbc2d387951c0a35c402e877f1b5e068c50b80c7019206f47168a211be60a2c8d1803103fa377c2438dc9056238a403a84b711c528865108a2f8cea38c2510c4bf147d285e3ca8d710efe36bc0d1805d1c0a2cbc37086df0db605e4016802f01f6067450b8df3144228bc7188a3f095612e42438e28947f0abc03980df229d28be6d78d710dbe1a1436e868f0cea13142658e2b1c5a179c71385390b9e14b46454a219c0a37cc1578b2f0db6032c2438e2914420b4c6ef82f9241528867028df3055e01cc06f8e310972453a50bcd7103461b6c1b2828b053e025c06582ad059e37242418e311c5201d425c88e3a29a341a3bfcb2f0f2a381436d81b502f2) (q (ReplayFast.packedGroup 6 0xde420f823d0e1a2e8e0a48ba28e5b19d46f6471f883e032406386750e0108f60df814901b2016c11e872d0ec21d8c3fc87e70e3e1d2c3c080650292067c02d80030272371c707852d1c11371e06c82b105c11cb60a480d9033e072a11ec23d063e06fc0a480d9026a067c02d88e31b1e387c07c872d1b8e495c38d88070e8e14a409c472d826a363c038814901b2067c06480bb00b60a6c6f881cb22f20adc3b180af0fce12c425b84bb0e5a476470d525780b6495a20fc379029204d420f92992522364294cc19f083e4a640a480d9057a45b294cc41f026a0de40a48d89252303e45d1528f86ba0e2220fc1c3026a07041bc841f1bbe4a3c69481351b120de40a480d9033e031c05d805b039649643b1838106ba1f9c6eb8781050e497414682dd1bb14a3e09a8d8900e20de40a480d9033e031c05d805b039649643b1835d0fce375c396828725130a348ea525981f201c4944816c883f070c09a814901b2067c063805b0dc21b7c36e83211b22385403880f903324a3c0e583cd0ec21d8c92e87f90fce37cc38f874b0e720adc09c80af24b2019c20f8e26a4b300ec12e8dc886f30e841bc928f24b122ae06380bb03e207dc455528f826a0c7c1cb83211b2203e40a480d9033e016c94781cd0ec21fe43a581390a56389a947c6e10dbe070c09a8199063e0e5c1908d9101f207040a4819f00b61b6c2e485bd0a4204e43a388070e364a3c21885c9019202d42e88e2b089613ac24f8e24a51f0524945c0d900b601aa944c6db0eae1d543fc88090e961d7c09c9287839a49c629085c90b7949661d08379063e0e5c0a480d9038604d40cf805b0dc21b7c6c48ddf00e203e41bb837f136e065c0b681210eae1d545c187f910121d2c3af81390a76073292bc03b00c9475601b8080a2e3052406c82b122d9372e30a867891df380414d8dd4912719e4709437986f208f637086df038604d40cc805b0292067c44991970e8e201c38d874d0fce1dbc0a480d9033e0324063805b22da019415882b7057e001401d9191047a497430a86791c01224e0a480d9026a067c063916d05620adc6c6925d1b150de637086df038604d40cc814901b2067c06480bb00b61b6c6c4807101f2465c3a3874d0e96201c3f387f90e361ce43ab816d02de0de46f284830e12126c6f18de71bc210ec01e806686f301c40cf86910d0a15bc6f481bf066a377c454837908d602ba09ac19f0192031c05d86db0d221a140dd81bd036a224c8b8813511de0cd492c8ddf1bd236948ee92891bae0d94145828d0062121c6f280751b960e8c93c8dd924e249743f38d290e5a02026e5c14923ba49640e58ba30ec6495c3f38d470e5a0604577c0811a5123be8b881b5037a0324063920b11de249c6e58aee924f1b7c34286dd0d1e01cc03780751b4e34ac6fc8df70e1214b429c85e71bf6173c4934aefa41604d48b881b50376067c02d8aef1be6369c06c8149251602bc39b92870ff2000c8ea528ba416032406382c10cea3802943d171036a482c6d3814901b245fa577d171036a06ec0cf805b250e4a3c57781491b5636bc94882b9006e02bc39988070e4e0204148928aa51f4a1c09a91710376067c02d928f0006495409b82b923854a1e0689286a52f016c534529585720abc702528f8376067c06480c700b64a3c943917f015e0ae415d8a2ea527173c2968b86a2ff016c8bf52919a4a06046a2528782ca04340da80c9018e036406e8db71a4a1c249438db4a51f0594086819f00b60344947827314d14a3e06888ef026a45c40dd819f00b6020439587290ff220243a58735027a02bc296914d8572389a477d20b22e206d40de81bb033e016c7168db91bfa036403982b9229a02bc39988070eba23bc1d18e1f04ae383a8a6c1bd0192031c72284bd06fb19d472e4135a2e2224c0da81bd0376067c06480c7018202ec02d86db063e0df46f48e2d1b72482c06c81491bfa387c03982b904a6374c01d81f5229a019438d88070f5e1bec9478e4f090e391401883d307b6093c0098e390c2a04d421b842aa51f12d47224dbb8ca6393a1bed171112606d40dd819f0192031c05d805b0db636ec92c8ddf1b4a052491191dd2512375c1b2828b051a00c42438de500ea0df44048729010234a492e8dd907460acc8a8437d8e6a1d7c057837d03954a2644991dd244645c40da8da5029206ec6ef9259033e016c03982b914d1477601b80391a5206046a34dbb8192031c6dd8dcb897e19d48a24dbba2e206d40dd805b1b761ebc403871b1b9600ec94491dd1b5d4a266e5803b1b761ebc403871b241645c40da805b2512369c8eec0d923b94a361608e00a51336ec3d987f90e6e06d40cf805b00e60ae494480af01b248cc945c2571b514a1e329927e9b9736ec3d987f90e6e06d40dd819f00b6372c1298dc31b92368403982b9250d372e6dd87b30ff21cdc90581b50376067c6f88dcb00e64a246e44dcb863e031c06081fb049e09546e5528980b60ae46d5928781b202ba8d9c3a305c1372e06480c70d1a1a1433a86229b770c7c8b880c9018e030405d805b0db646cc6dd8dcb03f6094c1278e1b04aa18542438e211c320f4c22084289b97032405d805b0db6373c2438dcd07a60f6c2968dcb084d370e9058df104a6370a6ddd17100b606ec18f91b3233e482c06480bb0db636ec6f88df91bee) (ReplayFast.packedGroup 6 0x456e9488d911c6237cc716876f1ae202bc07c873510121dd43dd915b0ca615bc23a8011245d456e0cf876f015e1cdc3fc87b3233e0c7c7138be78a5a1f925a6c6dd0dc2070c0ee80c9018e19d400483cd241604d436d8be7169a2fdc5ee8b6717e209d46c58df302d60e0c5d18d68969b482c1d18b4d1be52f9e0ee920b0192031c33a8009147e1b7437081c3079a04d40cf805b0dbe456c5f3807f0331456e8d6915117ee2d9c5f8866524ce38c25f3c0c9074638c48ad84b3097212f45f3515b826a077490591ad033e455e02d914e9b0305248cb473d8e7a392c25a8e5295cf1ccc0574add8e1238a255fc00500d128fe94a82b31be528be8d68d8b12cf07dc1c648ab86ba2e3a3b7c4bb1c4d1cbe39782bf0582377a397cded057a38c2396d2771c711c7e32684748dfb1b6c6f98df90dd615bc65943898c3a46aa1bec61d24ed0de6375835d0c9e2ec211ec6531729077611e81dd026a067c063805b1aba359c6bf807106f249cc1c48d6924fe360c15f837d071a036c06892751ad50e368ad823a8713077406480c724f607746b382b7047a35fc9398379026a3574038819f018e016c36d83891af615bc3298cb70dd635c49108d6101b202bc39a88090eea1eec13e865f08e50e261bc81351aba01c40cf80c90176016c36d84871aee0f4c1ed861d1ae600f421b84290f621ecc40487f90dfe1cdc00980af01ee03640688d431ac2061c690423d83ba359c0df8d71037235843488685066a0324063823d11521c3493d8d6d074635ac1bc81351aba01c415e80d9033e032402d83890ee21f6439d8723015e11ac25984bd23c235ea1c4c2bd047618641318d80847b07746b38379037e35c415e80c9018e016c11e823b0c2a19e46c1837d8c3a35da1bcc0c7017607c40fb828b1ad108f602d81dd037e35c409a8d5d1ace06e46b080d9047a0af43b488070efa0de4170926e86f307740dc8d6101b204d46ae80711ace06fc6b882bd033e016c3b887d90e7602bc3b687f90f321ddc39780c9018e0de46b481f706ba0e2c140866524f50de609a8d5d00e206e46b080d9018e02ec143925d051a4754690423d80e20af40cf80c9018e02ec36d8a3f0ee21db43ec87f90e761e64057838906ba35a41458031090e35ec25c927a83bb1a44342823d06f21cb437e837506420cd4455837d12ce0c841ba813503821dbc07c8321057a032406380bb00b61c7c1ae81dd047e08e430a81f10cf20a2c70086eb03aa2bca0eec19f0db61dc43b687d90ff21d3c3cc813f071a16742d1841f03ba2caa50bc4bd1b651dbe1ba81350382387c70783bf157e2b121bec23d06f21cb437e83210d221a141ba83351156016c06d927f0ede259c1be8e5c92cf0c8450b88aa86fb01c415e89671bfa0d7456e837d15ad259e0cf80c9018e02ec36d828b050e00c4146848722a212e4727476f80b60af419080db24fe22ac0388135033e031c05d876f0e3e28bc37584bf12cd28be8ab9267051a0a1a455c2bd026a067c06480c701762b9c913876d0ff21e641c686eb0cea367a38fc6db0e3e2b3a37ec135145e364411e8daf06f2031c94892790e5a45e40ea86fd24fe38c237ece15026a364403888ab033e031c02d86db057e12fc37e926f250208ec3b887d90e761edc057929b01a238a4698856f24ba2f6c94cc6531be54a0630c82631c5d1bf615f805b01b61bf293fc0c9018e19d2517c0c7047a04d49108d85250203240638dab075e49fc33087008e5b08f409a80c70e5a4a445178d9124423612948c1b9037e36ba517c0c7047a1cb493c83a106f203249408a2f115603e402d929904761dc43ec87b7253638a42b79290a537032405d86db090e389c1e9852d097610ba94cc0c9018e185433c8e310c3a389a948c071033e1d6c0b747f190161fc433d51799156067c02d929104721dc43ec9178a52303240638a2f857e28ba940c379047a03240639221072e0c7c3b782bf24fd1dbe02d819f0edd49e671692211b711cb61bc823d026a067c06380bb00b61b84348868506ea0af4190833511521cb45738071142e070493c8e0f01b645b40a28d5906fa2b741ae8dfd05160a1c0c381fd05550df60cf80c9018e4a0411f87710fb21cec057866506f94a0606480c7250149e619082bd033e0324063805b157e2b7493c87d90ee208fc940c6150cc619e472e527980b645e63a7814d232d2afe03882bd018e02ec02d835d1bfa0a2c143925d03e20a3469d823901a200dc0408abf0ee1285e19082bd033e016c0dc876f942e1dbc8cb4dc783ee0d74146827a8edf1d343f3876f25012b9e6cd81b91b091cb61908375026a165c0e092790d0a1a3c38f837b03ae2cf42cc853316511c7e2cb86850d1e2b742d1853315990de611e81350192031c05d86db0d221a143478d891b4a48840dc83351bbe37a41bc870d0ade37942438de30a7200c4296828b1bae0d74566837f17191c3636d927906ee0dfc5cd4379818e03241bc872c883f1b6c5738bdf07062d721bcc23d1b4a06e46f480c72442377c3488685066a04d46c4868f0dd60de46eb835d15ba2dac0ec89b7026614e45c64379847a36940dc8de9018e48846ef86eb0582488c09a8d8900e2067c06480bb00b61b6c145828700620a342438de50ade2f7c6ee83bf1bb2036c8a8423d86f2107c11e871f0e1a0c7c4718ddc8e1b))) (q (ReplayFast.packedGroup 6 0x1c7c0cf805b038206fc9488e111ae107066b190ef24fe04d40ee920b235a067c02d81c1073235cc05782bb24f603e46b44d739ae6358e38f927f03ba482c36d86850d1e070c0db81b91b8637cc71891d31ae214e42968e290ca615bc64048b98e3e43bc93f813503ba482c8d6819f00b645cc45c80af250e1b6c342868f0a7207046b1839891731c7c149813503ba482c8d6819f0e6a20243aa816f01f222e46b851738e3e43bc93f813503ba482c8d6819f00b605ac8b980af24f64a1e0df92859be60aec718527b83ba482c09a819f019202ec02d86db03820e6415d8da71ad237f4296856f22b637e43a684870fce0f4c1ed87b5084e10dc6fa51738e3e067c36d87330e6e201c3fc875d0e9635cc0df92911ae20524943915a9ae71cdc3fc874b0e66201c3ae829303ba04d40cf805b038246746d58d730292072c8b991969ae7032405d86db1afe15bc6bd8487233e0f6c6b951d3826a077490591ad21de067c02d871f24fe38c46f982bb015e032405d86db1c43121c8cf83db1c49358e15d8d691bfa14b46408667190d1c7e877927f052604d40ee920b235a067c02d91b1015e1cd439b873910121fe43f387550eea1ecc3eb871f23c238840dc91d302da49ec00680f701f209ec6a18251030e358c14a8d20a3a706e40ee920b026a032405d805b0db6499c1ae91d31bf635a46fe8df9087614b424383d3084d28868d686db250a2e6c0b980f914414a16933835d1ad237f4375852d0b594a06057927d8e66201c38d8068a4f71a3c34285391c0235a45a68dfca3c349fc09a80c901761b6c9178487233e0f6c6c94e218e3e04d40ee920b235a43bc0cf805b24fe46c405787390fce1f5c39b87f90e961ccc403875d1c4238046fd8da724f647846fe86eb0b9e16aa93dc71f026a077490591ad21de067c02d927f236202bc39b87f90e961ccc40387c10eba032405d86db1bf6369c21d91e11bfa15bc2e78df909a649e62448482a4ef10ec0a28066a4eb12242695273828a04e28adc05b029204e238fc13503ba482c8d690ef033e016c93f91b1015e1ce43f387d70e6e1fe43a5873510121eec39988070eba456c91792731c0237e41ec91d31b4e47846fe856f0e3d49ce93f915b245e38861ae81dd052649cc220825704b23882939c13503ba482c8d690ef033e016c93f91b1015e1cd440487550e66201c38d8069000605b201ac05b006a01a2932c68f0b2e1a1429c86db17362e342b792598a5a35ea917c1dd241604d4913c10d2482367a8fbc65308e9478609a81dd2416362c0cf805b1ad205248cb925906ee072a8e9c19f037235a46fe852d0dd615bc2d651b185724a328add0ef24fe04d40ee920b235a067c06480bb00b61b6c24184970e12456c7008df50582467c057515ba1de49fc09a81dd241646b40cf805b057202bc8ad919f1c76364c375835d0b2e1a14347853924fa35ca8cfc733100e1c6c02d9178a2b704d40ee920b235a43bc0cf805b057202bc39988070e36456c0dc8e3922f300f421b8068a2b704d48a2c6e10dbe0662877d27f03ba482c09a819f00b612f425d8d9f1c020e6472e8e3103720d746de8d831c23052492c4e03890e37e25c4c5cf1711370e9488e2d036e36e2699d19d1c3d22e68ce8d6c912729e43e2429383ba04d40cf80c9018e016c1498d8d112638140db81bf001236a46b58e0f0cf222e40a480f90c2a38447048441097614b409c90ef0859224e14980c9018e224c42e86751c25224e14988931c1111c613f865f08e12dae15c835d001e00440b9846d0501224e09a81dd241646b41498def0572067c02d80af0e6e1fe43d980c901761b6c5b58e110882224c21483d307b24992449c0c9018e185430b889296d70a4c0ee825b1c052d3629686eb17190a4e06480c70cea0a4a396c4410717016c8fb4293969a04d40ee920b235a067c02d8009147e456c14981dd2416002451f8b4d026a46b40cf805b0dc21b748a2919f015e0e2c39b8d851b4e0f343fc835d16d62d943d986530e590e2e0dc8b4d03ba00249058a3f0526451409a91ad033e016c0578733100e1df41c586eb1bfa387c12991791ba50e2e09a81dd241646b40048a3f033e016c05787390fce1e6c149838b1a6635a41ae8d5c9a6704d40ee920b235a002451f819f00b602bc39c87e70f360a4c1c58733100e1df438d8b4d228a46c46f88dc304a600ec16e80651a6605140c38d48a36304d40ee920b235a067c1ae810d04ea46c28a2c13503ba482c8d6819f00b636f470081b91cba45140578733100e1df49429179851e0b72149c1dd2416002451f8b4d026a46b40cf80c90176016c36d91790526367c6de92670372360c72e80f9228a02bc39a873710121fe43aa87b302e615bc72984871c960f4c1ed852d084e10dc71d429380b604d40ee8b4d0012482c51f91790526193c8e9472da33e032405d805b0db61bac331872d037236d42438db307a60f6c21484371b611cb606480bb00b61b6c72784871c8a0f4c1ed872ca33f285c25f919ea3a746b40cf86850d1e369c6c591d3037202bc6b48dfd0e6e03e437587f90e9637dc2968539027e0ddc5c64293a35a067c08688a9063e0a4c6d391d3037235a46fe80f90fca14b46fb4293833e0d745d886eb05261dd44048735015e285c8cfc4bd03723912149c29304fd45e690591ad033e) (q (ReplayFast.packedGroup 6 0x374a0eec1dd099e0f5c16782d305920ab406580bd0ade06b400f80710db649942418709092e121c1e9922f250a016c337861524fa36846f1527d80b612ec8fe927ca50b036c0688d2ca4fb016c3d9876d085210dc8d58de0a45f06b4038805b08ce37dc6fa80d1006e12ec9175265859e0b4c16482ad0196016c6fc8e0b1bca036c6d04e0381b612ec30d872c9b4307dc3378615071a16945d941dd87ae0b5415680cb017a15bc36d81dd1c4e38a47158483090e12241e9853683bb0f5c16982c9055a032c05e856f035a01c436d81dd1b42120c243848907a60f6c17c8e02a45f10dc9404e03835a01c47018e0d1c8238dc06d84bb244b10dc1c54e03835a01c402d80dd096214dc4b38de29b43016c7268de501ba12c40fb8b8785f20e323b7c65905010f5e9228675003e0f5c3b7856f035a01c409a86df0d0a1b7434784ab099238f47148e4d073e14e46b9926501ba0c7c07c852d0b361f945c382af0bce2afe8c48e0a8edf15bc0d6867500e204d405f84ab099238a47268df90736037416582871bca45941748e0a87af49141eb475980f60a2c011876e87af48a40ee82b90ade06b400f807100b635cc72680f901ba12c43ac41dd8ade06b403886db07ae077403e84c9004a121a3b7c6e100f60a1c14580cd03fa368211ec05b157d07762b781ad00e20f5c5d78df7047a07721ebce4d0962076471e401f82d205ac00f83d705aa489471643d79afe04d49128e2d073e0e6c18f83a1174636e48be8e1e803f05a4038805b003e0f5c2678e03055a0b2416a82cf15ba37cc3b78e0501a200dc148920301012d3601280cc87af007c03886df0db62d3403e84c90906121c24483d307b612a403f8e03055a0b5456e83d71c4d380e9148b4d803e15bc0b581351ae638a416a839f07360c7c1d08ba31b6a45f470d401f8ade1b6c1ae8b4d0046007c01280c3018a0a2c70151759caa01c4256922f1bfa0adc8ba522f9caa12b4038807b050e45941748e0ea44b01c41ae8dfd00f60b2c1678baf051637a472781f103fa0af46e9803b244a491472a522580b6037425680af0e6a202437f92251c8948a62648674a3c30b5433a4b4d8ade0d745a68df7175e38f26d0c0e905552ebe03d82cf051600c436d84c9090d2e7630a838c969b0d742b7816900e204d402d86db0976077411e84cf01da131438f8df908ce01f424180d1006e03342448083055a480a11ec4bb0ade01c409a86df0db6076403e84c90906121c244803107a60f6c254823d01ca14dc06682cf1bf5076602d8df91c9a01ec16582cf01ba07620eec4bb0ade01c402d86db03ba133c262871f1bf2369c233807d0906036401b8489240a1ef615686748e3f1314385c2cf0ce9077625d856f00e204d436f86db03ba01f42648483090e122401883d307b612a403f823d0a6e119c167828a8a6f01c41ebc0dd08761ef211ec2ad0566033414580e71bdd077602d8db51bf2393406c807b05960b3c0ecc28b087637940fe82bd1b9e067e057803b24f904d606380c9026a067c06880dd03b2348c6cc87090cea48ba0ecc19f01ba034406480c70db60f5c0db81b90e1646a40ec867503ba14dc7168e4f1cba0d7411e453783ba07640cf80d101ba032438591a907ae06dc36d8b4d172a2e6c29b86eb0e3d14de0ec86db169a031c06486751b0614dc2948b84969b077406380c9033e0374385867503b203448d483d7037206dc36d86850d1e0d746b88e311c52194c91441dd818e03240ee867503b20f5c0dc81b724161b6c6f98d691bfa380437585370a52321a29bc3d703721a14347853283b3067c06880dd01921c2c8d483d7037206dc0ee920b018e1a143478e271bee36841ae86751c96076472786eb0a6614a45c641d98e160f5c0dc80c7019207740cf80d101ba19d4725920b1bee06dc713835d1b421a44342868f0ca614dc0a689b303b2076c5b28b9d115215141978347175d1c2e1eb81b9036e067c06e80d103ba482c36d86850d1e14e493f870b23a647841ae8b95170a2e6c93d86530dd636c45a68d7ea4f739742968d82a3c31a3c34285390db638b46b88e311c5634c429687090e3e32028e9c68f0d0a14e436d8df31ad237f4700852d0dd6321a385d27f0d1e0f5c0dc86850a7206dc0cf80dd01a2036c0ee920b08ce368456e835d169a36c42b7870b1c1d2d368a68b4d22e734ec3848e54a29b34fc3848e589b63394c72786eb24c91c2e0ee920b033e034406e83d70372119c0db8add06ba368407c927f013e04d48d683d90ade3974329870b04a2374a56ece2d1c5634c42b78adc9b4335cc69087091af9119e6fe8d2b1bf615bc3848df887af067c06d80d903ba36a41eb919d1b550f5e0cf80d901a2349406e8db70e1236d40ee920b1b4e49fc6de86530db636bc6d0835d07ae2e546d88467093e2de26d0c19f01b2034469280dd1b6e1c246da81dd2416369c93f8dbd0ca6036c6d4809f026a46b46d7835d1ac203e438582511b411c2e02d803b03ea1c2c14050ef9b0638c407c8e1186ba05ca6b1d19d1be10a4e9058df0833f067c1498d6303b9370e1ae84718ca62dac2384d739afe15bc6bd4d6384ae386245cd14d241637da381c7f90e0507068d89284833f04d40ee920b235a067c02d927f21de07046cf8d8b23c20aec057471f8ca638a20e0c6db1ac622e45cb8d631172) (ReplayFast.packedGroup 6 0x18c7258e5906f210ec1c7831f06fa185412781fb1baa00ec034437d88760e2a16bc08702ce007c33682d706fa036c06880dd15ba0b1c55f437d803e059c043866d05ae01f436d80cb090e0f6c1e982ad250606b4038805b015e1cdc3fc87b3249a007c233805b1c4e377c1be8e2485af01f436d80cb090e0f6c1e982ad0d0a1a34316826f250606b4038805b06ea0d7416b91fd015e034406e91a9229a1bac5d5861d243147f694e87370ff21ecc342868d0c5a4a0c02d8ded1c9638ec8fe84370b46109a336c167026a489433680d901b6034406e8add157e4aa65a691891b6d19b6043801f244a19b4954928300e206b423382bb00b602bc39b87f90eda0e243808ddea5531c04713466d803e4a0c03881ad010e489423382bb00b602bc39b87f90eda1ecc39988070f82059c09a8b4d25524acc03881ad0576016c057866d25594ace09a83792563389c957c39b075e3862954d2a91c8119b639988070eba04d4336929f9c4e4a7c8c485cf1b654ab609a8e319bbe38c41cd466d8e761f643f482bb0cd94aae18f839e969b01f436d8b4ca5530aec09a805b1bce38ac0fb861d073e0c7c120529f9c4e0e6c8c483a1039e36ca912c01f02ce021c0d6807106ba4a74912522f87b6039c2545225a44a034406e914ca44b37b40fb82b90d0a1b6c346862d00fa4a0c02d80af0e661cd439b880710121fe438d87c10eea1ecc13d92251c2645e414883db1a7e126c24252258db6392c03e9283026a47f41bc8e59169b13040778b4d090d0de602d843b06f147f65d58e238c36397c1318e2286f301f436d85a30b36109c26983d309121212043c01f026a021c1bc920b1be60b441cf839b00120c7c1d091890a6f35a46d380f917450de600f808708ce059c03e9283035a01c436d83790a6e032c15682cd0586121c7138ddf1c0a0f6c30e80db244a389229bc379003e021c2338167026a4a8429b872f056a0afc1cd8dd91c630ebc6ee45378db601f41458031090a122424384c1050e0a3494181ad00e24a7a233c3991c610de60438167003e4a0c0d6807100b638046eb8df3057e119c95091fd06f1119e00f8e011bae0afc6fb816700fa1b6c0658483090e12241e983db0a6e48ba1bcc74b026a0e7c18f91a51ad1021e0b3807d003e4a0c0d6807100b61b6c1bc80cb055a121c1ed808724160b146fb8df51bde00f421b80db2501021e0b3807d0db60de4065848700620ab423382c30512021c946c0db01ba2afe94287091c19021e146801f0db6059c03e848707b6120c94181ad00e2016c0578733100e1c6c8bc86eb251a133c384807100b602bc39988070e4e01f436d84830912021c8ec8d290c3a2afa946c6df233f025c254517980b6392c8bc8e3a88cf059c03e86db06f2032c24383d309061224156801f1bee380429b928d01a2119a1bcc167003e4a0c0d6807100b61b6c9508379241637dc8d880af254e17048cf8df4a54f482c6fd843b250601c40d6805b236202bc39988070f8238043758ce5254b195c26a52a180fa04d406780db01a20374233828b004603342608e0d24ba34e21bcc01f06ea1cbc36d816700fa4a0c0d6807100b602bc39988070e4e0de49468287051600c4243848509824a82951c03701094a86244828d253f016c0578733100e1c9c04380971a7234a469a843b253718741c5528d8dd6007c9418071035a0dd4397805b015e1cec3ec87e91bee375c336c61d0cd90de603e8071026a1b6c700828705160a3401881fd090a375424490d30076021469f41678ade0de494d856f251a37e400f8166a51b007c9418071035a0de4156805b0ade0b0c70580db017a0b2c72982cd1c521bac90f8abf815e1cec3ec87e90cd91d0606c80db157e36d21bcc01f0ade394c3a08df905764a0c0d6807100b64a3405780d901b636d4705918906f238a294ec6eb17654a3600f856f1ca61d046fc82bb035a04d402d87370ff21d2c3b68db11c520e7c18f81dd1bca4a340044db19c7a0d746d84741803e15bc7299283035a01c43a080db01a2382c92e8d36a537493c714528da31235cc6c08db48edf1dbc13d474180b601ec165828b1bca07c415f921f0719077602d915482cf0de4729401f80e2016c36d801f03ba059c03e84c9175e121c7228dfd07b638e401e84370e8239543848d3b01a248a415682c905a6383c6f4829103ee09ec0348a790eed1d06038805b01ba12bc33a82ad05aa38b40d5928082cf077400f807100b6393c0b384c5251a0ab416482d305aa0b3c7078de91c5a37f406d81f703564a6c2358740a5371314948c05b170d4a369228166a50f036c25a872c82cf0774727807100b6395406e84ad02ce032c15682d305aa0b3c6f48e2d1bfa07dc0d58b8682cf059c33a4da1895a016c1ec8da0a4cb016c6d0c43b0851059e0ee8e4f1caa02fc72283d90876499471681671bfa46d46d05175a2aa48c48ff4da1826a0e7c21d81dd1c9e0f64256805b22ea368293ec3af1c3d45d618f8e4f095a0374038805b0f661ed43fc87e70e6e1d3405782af1c1e46246dc8d811ae5059e09a839f063e0e6c72a80dd00e2016c165828b1bd207c40fe8dd3007601a438d88070df6004c0b39174a4cb0774722843b07b202fc25680dd00e2016c0d583d71bfa0ae405787370ff21ecc6d0d23108510f5e02d82cb051637a40fe82bd033e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c40d5805b015e1cdc3fc876d0e6a20243ba835d2392379470581f704f646ac147861b1b9e485c728427f803e49c416280352456394a01ac23f057201c40d5805b015e1cdc3fc87b30e6a20243ba87550e66201c3e0871b06ba007c09a86db16d638ec21d82df084e1224234848f0a4200d4466827f0b8e0a3405c84cb013234fa938c01f2392059c72951c9847e0ae403881ab00b602bc39b87f90f661cd440487750eaa1ccc40387c106ba007c5b58e3b026a016c36d843b05be109c23485210502171c0fb84cb1bd938ee09a805b0db64adc6f0c4c30996396216fc05b0db610ec213927109a508fe0d5801f00e21b6c11f807d098e120c243848900620f6c6f092bb175e0a2c14482c3051a38ec7258e091c6a12cc01e91a923920b7a71dc4bd095e38ec8a69179007a468c04252bb8db6059437086df1bee12bc6fd92a18e1249d686581989bc31b6c09a84c70b8e148403e848707b60f4c018837500b649d41658baf05161cbc16180af0e661cdc40387f90e361ecc8bc8de12576378a6f0c05b084e10bc21b861d1bc149d636d84c700fa121c1e9805b1bee4ad43d987f90e6e02bc1569229236108fe00f92750e7a4a8416081ab003e01c402d80af0e661cdc40387f90f821ecc11f920b1bf237dc95fd20b00b61b6c1ec92b5098637ec21d92bd89b249c421352b5826a016c36d92b6847f4a8416081ab003e4ad4577823f035601c46f182c100b602bc95dc07b0e6e1fe43b68733100e1df4160805b1c120b7c146828903e208e41908d7685bf0b0416f52b99b66432c720423f858201c40d5805b015e1cdc3fc876d1a4e379490f823f064235ea693c07100b602bc39b87f90f6604d436d83d91a4e373406592b78b8e148471c4dcd80f61ccc403871b00b60a2c0fe8dc1007610fc0344d2787b201ec02d80af0e6e1fe43d981350db6187421785210b8e032c14581f107192bbe03d807100b602bc161829b0cda0a1c145828d03e22bbc39988070e4e01c46e68d3500760202577c07100b602bc39988070e4e349c01d8aef23ab016c8b94d278e66201c393807123aa349a95ac2c100e206ac02d80af0e6e1fe43d98df91bae37dc959c13500b61b6c1ec861d085e36842908dfb0986171a950c01f24ea394c39e8e0100f60b2c1ba872f035601c402d80af0e661cdc40387f90e361ecc6ea8e4aa3e314843f24dd587b210fc03d813500b61b6c21380690a4200dc01d85c71a7e375406591f091df1cdc3fc876d1c0201ec1658ded06ea1cbc02d88ef03e608e41908d82a4eb132c93a929f85a619d293ac16724fa4a3493a529d864245b2946d2891c7a37dc256871f1c814a2625a84af1bf21c7c726527d85660af46ec5275899606ac038805b015e1cdc3fc87b30eda49d46fb91e5059e372a8f2c05b1bc637dc03d82cf23c949d636d81350996171c290805b05ae0f6471cc43f084d0b5e6fc871f03b1059e265925a810f03e419087e4803f007c04381671c8a0b5c71c838b1c5a46d456ece5d15ba0aec25e807100b607dc8b9c61d07190e2e71c807103560d741c54e3981a203748b9438b9cba0aec71c8e45097a0e2c92ecbb30cc62eb2926c4850912135272dc3211afd0b5e00f80871cba059c72284bd00fa01c46fe82cb1bd20afc30e924d05ae38b40d58e5aa49b021c6fe816701b64a841618e0e9cb738e41c58e449c731b6c7228437087638e42e08e5482cf007c0438e5d0d1a1a14727816701b2036c0688db91c1e34ec8c48e2d0cda37f4329835d1c8a49343118e5b0c2e2e9a926c2631c3d370e3168d338c3a2e9a336c2c324b9059e0438e4f02ce19b47164add9bd234cc004466d803e021c3808379826a0b1c93e839a85af01c409a805b00f60b2c16691591bd20a2c1cf839b051a0afc0f8831f074208e43b887690fb2201c39d877d015e0b740d08e0f231236e20b3c01f010e397425c807100b606ac16080af0e6a20243aa87750f76059c9058dc31bf9059e00f80871cba12e403881ab00b60b04057873510121dd46f481671bfa194c1ae81f70501059e043801f1cba12e403881ab00b60b0405781671c1e01ec160914f051a0a240fe82991ba5059e03d8733100e1c9c04380710586497414392891a75021e00f813502ce021c16b83790cda036406880dd15ba0b4495480088cdb021c00f816705ae0de423382bb00fa4a0c0d6807100b61b6c05787330e6e201c3fc87270f821ecc92680091c0a389c1be8e2b0cda2b721c7c291071d493600f9283010e059c16b8379249a119a1bec07d00b60df255fc43b00fa016c36d8abea49b04d41628b4d00e206b415d924d1c56467470e524d858a016c0578733100e1d7409a929f00b647f60578733100e1f0439b87f90f6601f41bec6db0876136426a85990912109c1e9848486f306b4038835d06fa0b14946837d058a0de21bec06300fa04d41be80cf01b6034406e80cd229a13043758e0d23fa037409a807d00c6033c06684c11c82036c70692258c2e486612c8e56a3fb1a343428bab1c4b0964311437d85720df41bcd29d06f12afe932842d07a6166493a848486f34a0c15c805b015e1cdc3fc87b30e66201c3e087271c96384c55f837917652afe03e86db229a3964336c29109820e3e93c92a286fb4a7409a8b4d2506016c05787390fce1e6c39b87f90f661ccc40387c10e36) (q (ReplayFast.packedGroup 6 0x10ec257807100b634cc05782b9057a0b5c6eb83d90cda0a1c2138d29051a1ee42478731254534ce02d87350e6e20243fc87550f6600d421341698992032c25787350e6e20243fc87550f6600d49189264806b06ac00f8071001e0f640b9835d05ad007e09a801f006a05a406780d901b6034406e92751c7234cc1639189073601dc6db83af0986349a956c0cd00ee0662925c46705aa04d41cd86db0dc21b74865924aa5571b6c2e186df0dba46242f552a9815e46e409c52758db649d2952d2a11c5149d671590cb1b5d497621d84af00b619d415682d5059e37cc6ef81f7244a109c1e983d921a238a2912c7b70fb21dc417c823a82d3007c09a8169242d48660b291e6a42f1b6c8fcc5c70d0a1a3c29a448d8c2a12328f4c2c72551453636d90cb231238aa3e1c4bd0db604d42e3852100b61f0c1e983d921a2487c21f842ca1a31b6c718c07d090d349e8a180cc8f8712f495a448d885a05ae86884d882d300d400f84cb02d2389c3808135019600d49588169806a007c26584c302d238ac3808135019600d400f84c302d238ac1cd83af1c3905a601a801f0996119c26384ab00e2016c21d87c3057605ac69380091c52194c5d68169015e1ccc40387c1091a1352693c01f0996130c0b5803508ce1f0c15d843b098e12ac038816500b61a34342862d1a4e194c5d380af02d22eb2693c13500b6382c90f91e8974f1cdc3fc87b30e66201c3e0843b00b6349a0b5c035003e131c5d3816b1c52467470d416b82d600d400f84cb08ce1f0c6b1c653175905ae00f84c7019600d409a816b1ac638a41cf839b23120c7c1d08db5174635ea6b1c4ab00e200d400f84cb08ce1f0c15d805b02d202bc39b87f90f661ccc40387c10876349e36d83d925792e9e01a801f0f86131c06581351a4e2e9c714839b075e386a5d3c01f09961a14346862d006a119c06581350ca62e9c30e8e309a4f00d400f84cb08ce1f0c15d84c70956032c038813500b605a405787370ff21ecc3b692ad03ee18746d08241255638a23e1c01f099600d43e18d27241600246f94d27803e132c26187c3087600d423384c70956032c05f81650d1a1a143168aef050e0a34692816924ba2ea2692cb7700e2016c693914f1c152dde15a82bf1bb12bbe02d8def1bae18748fc47c3806a1f0c9058d631be51f0e01a801f0996119c26384c3095601c402d868d0d0a18b45778b7916ee1f0c3368df31bae462415f92b30fc61c423e1c0351a621f0c8c481a11a492dde36f807f091e12945bb4b79a43e2ea25bbcb7916fa198c5bb4aef806a007c25580cb00e204d40b48aef047e1f0c3368df307360ebc6f847c3806a007c2658467095634ac3e18d2895df00d400f84cb08ce131c2558df91bca1f0e15f8aee847f00dc1ec848f01061cac39487f910121ecc3e182de806b007c36d803501b2037411f92b8a1a70c845b7c65315ad1dbe2618e40847f007c01a80d901a20374699807701b638e46e1835d019e04d436d868d0d0a1dbc728925b047e453431687090906379c24d861d087e116c5b74e5180c60b14066476f803e131c3b74d338db634e48658d24847f1b6c346868524b618b411f90cb1b6a36f46d286531a6508fe7268e590ca608fa71cc6db1b52432c7064dc38db634fc8658da70cda349269fcd390cda37ea51dce010cda34fa3b7c03501ba034406d80a1003e016c26184cb1bc239347068d3907b219b46fd835d0ca608fc13f88090f621dbc91284288edf036c06e8e0d0882486213fc7550eea1eec13f423f8d1a1a146e18de6806b007c09a86e10db608fc13782b906ba00d426385c31c72434c3b791d91c121dcc8d4929f1ca201fc1488e4b0cca0a9c51d477389664a7c725476f80fa1b6c00f84c7090e0f6c71a807102ca1b8436f8de3242e07dc01e805b088e01a438d88070ee61dba938c65904f5485e8d48e4100fe49d2869ce39003e00d4263823f057212f425790d3253e38de03e86db098e121c1ed83d31c6e1c2486586e10dbe05940cc4e3780e2016c6f38e3703ee00f421b80690e36201c37d801301f235f2869c07d0db6007c2638135090601c40b286e10dbe434c93a8e58a3b301f436d848707b6009424182c5169a033407390dc9c7300d403e86db003e131c24381350b86120c24483d30b8e148411f82b900e206ac02d80af0e66201c3e087370ff21ecc71c87270b92476422884d29c73016c71c4035803e00d45ce8e3d003e08fc01a8b9d06ba12b423584ab1ca2472692d873c9ca30dd437086db0dba390470490cb1b660f3464ac3a316c92e7636d81350956170c2e481ab00b612d4257873d087e393486592451b6a0b240aa8e0b074601ac64a81d0806b08fc15c81ab00e2016c057873510121d543ba87bb006a2e7413f8e3c973b00d400f823d1c964a7c5ce4e3b858a19d25cec01f047a08fc15c80710356378c0fb92911c950a0602d8b9c810f06ac0388086847b132c7254035847e0ae403881ab00b602bc39b87f90f661cd4404835d003e04d436d8035047a171c290843f084e1dd403880110c9e0a0211ec23f057201c40d5805b015e1cd440487550eea1eec01a827f0e66201c3e0871b06ba007c2618e4d087608f4952828092cf016c003806888e3487c4b3427f86ba0ae40d5807108e100d600f827f006a394c6e7c4cb253d09fe13f823f0572) (ReplayFast.packedGroup 6 0xde42398de701de2d3492d80cd1bca0e6403d893f0ca6375a239c169058e04d41cd83af1c320de40b58169058e04d41cd83af2286007c36d868d0d0a496c1cc862d0c3a387449e80ef01990de60b58169026a462400f86df0db61b7426792ab0bce0de46d28de90b9e32921bcd18908e60b1c1ba83791a6b19d4233416b82d605a41638135255d0de670d84cf026a0b1c1cf831f23121b7c36e85e71a6a0de270dc135058e0e6c1d791891b5534d6038805b057e007c36d85cf1952328c3318d2e82d705a409a82c707360ebc8c4816b034236aa0b5c16b02d20e64163813507360ebc6ee813502d20b1c1cf831f00e2016c15f861d1a5d05ae09a8169058e0e6c1d784c502d63872697d1a1015d05ae0b49189099611cc163813507360ebc0b58e1888e706b40d08db882d705a4163813507360ebc6ee816909920b1c09a839b075e01c40b582b72462386c1ec8da1058e04d41cd83af003e01c43d888090f7611bc2478df10cda34ba0b5c135058e0e7c18f805b015e1cdc3fc87b30eda05ac9328011048105ae163923082d305ac00f816924b611cc7134b6d8db601ec94c893e88e7119c6ef86db0d1a1a14239416982d205ac7158ddf003e1b6c3468685098a389c3168d2908cd05ae0b4801f02d612ac69a925b16da38d636d81650dc21b7c39e92a11c812db636d84ab026a170c00f8165097a1cf472c807d09062d3427082c3087e499c5b64d359a6a4a0c72e84bd1c6934d6255925a82d705ac0b48d35035601c402d813524b61cbc05787370ff21ecc3dc87c30e66201c3ae86db0b86172472090cb1b6636c60aa81cc8f731b6c09a85c70a42016c725843f0f7134d600f86db0d1a1a1426184cb1bc21dbc6f384738c5a34a20b5c169003e04d436d816b24b611cc6f48de71bda1bac0778b9b1292252c066835d24c111ce0d5807100b605ac92d872f015e1cbc00f86db0d1a1a143168e3508e634a630e8cb088e71cd44048775003e01c436d88ef06ba07dc9388b9482d705a40b5872f256206ac038805b015e1ce43f387d7003e1a34342862d08e637a46f685ad8a4e16b2239c1ab00e2016c05787370ff21db406580bf003e1b6c239861d172632cc1ae83830dd637f48f1824088e706ac038805b015e007c36d8e5911de13046d882df86ba19445ca416b819606ac0b4807100b613242628e4d1bce39041ec82bd015e1cdc3fc87b3246210fc214416988e60b7c6ef8169026a1b6c69485c70b86496c29085c91c4e10ec0b584249a53007c03884cb098e389c2338e290c3a0f646d092b50f622dae40487ba85bf0b7c239c4ab095e12cc92d8e4a85bf05a416f925b0e5e11ca4b3c07b05860332239c6db026a171c290925b00e206ac02d80af0e6e1fe43d984250e6a20243dd8733100e1f0438d85c30b92392c22884d3091211cc71e873180fa120a239c01f00e2259c24791f71a6a19b46fb442580b610ec3dc42df835605a400f807100b6132c263872f015e1ccc39a8737100e20243fc87c10f761ecc2128de31bca37b41ec8d2905bd109603881ab00b602bc39a88090f761dd439988070e4e131c06580bf003e2dac21d823d1c7a1094239846f0ca6001c3984b6b80e206ac02d80af0e6a20243dd87750e66201c38d868509961a3431684c7003e2dac71e842512ce11ba5b5c0710356016c057873510121d5400f86db16d60d740b98b9301f218746c14b6b80e206ac02d80af253623ba0b4c16916d6389a95cc4b11c892dae5b58169003e496c71a52b780b602bc39988070e3601a4002838c96d705a45b58e26a56b47dc2378df3091e19b46984b6b82d2016c00f8b6b25614ace1ae81708b5b1bac2d652b1803e38d636d8e451c96371e3758cba96d706ac25580cb017e01c42648e3d1bc60af405787330e6a201c40487270eaa1dd43dd842508de001c5b587319bee19b41438d35051a0212212c2bd017202fc03884890916123c71a8d350cda013c6fb8dc7013105a600f807100b61b6c3468685095e10ec0b4925b0e5e18b42128e2d1bbe119c0d6861d015e32cc3998737100e1fe43e087b309b216743dc442582d2496c397843b095e007c0388165026a016c36d81ab015e1cd439b873910121fe43f387550f661f5c3dc873101d6109403e8487004a03341618a20884b1cdc3fc87b30e6a20243dd86850d1a18b4257801f00e21094932927b243e18742378d29a3ee123c6eb866d1a51109636d83d9084a393c7298bf38dd632ca398d25b0e6e1fe43d9873510121d5439988070f8206ac455843b095e1cc4932861d1bd22fcc6d248ab899e1b7436f85e7003e1b6c72e8dbd11de173c4554731803e01c439847b9884e10b41e983d921a2487c7294169887612bc00f807100b61b6c346868502d238b46ef81ad0f72119c397862d0c3a02bc65987330e6e201c3fc87c10f6613642ce842c8f73032c257801f00e2016c2648e2907b21ee4699d2311b411ee63d887b310121fe43dd873708de02bc24782b707af34c43368df282d310ec257807100b606ac0b4872f015e1ee403881ab00b602bc39c87e70fae1cd44048755019602fc00f8165144249ec1eb828b0a5a07c48ea8d668f731cdc3fc87b30e6a20243aa81ab087612bc00f807100b6109c398c00f02dd05a60d584af00e2016c3988169015e0af42938de88e6313240d580cb017e))) (q (ReplayFast.packedGroup 6 0x1ebc69948b9819605a402d8e0b23220f6401d80690e36201c3d78527084d11d606580bf087604d41cd83a105260a1c146805b015e1cdc3fc876d22a204d4065839f063e02fc8eb8dd8852737bc6eb82b10525067e26480cb017e10ec0b4807100b62db445c828b03fa07646ef8e051b920ac40cf41d9899e05a400f807100b649f40ec80af07b21cd440487bb08ea195c2374b6d8992032c0b4807100b62dae94a847388e602ba45cc0cb02d201c46f78df31bae0acc149d231256d05a609a8169058a0a4c25582df117219d494188ef9c6a391245cc2df09560b1425a84bb0a6e2d348e445378db6395472691d90b850b7e25586db095e12b495c85c323b238f2149c29305be06ac90c9189229a450a16fc29302d20b14905806300e2059409a805b0dc21b7c16f88b923120e6c1cf83a1063e2dac33a83990a6e0aec05787370ff21d2c47780ef25592dae038805b1bee16ac15d80af0e6e1fe43a58ca291df016c6db8d811af922e616f829302d20b149058063003e04d43b7867516d622e4477894a96d738ac23380ef169a2db406648ef8db623ba4a5c6db1c0237cc6fd86eb01de252c066476f8ede37dc2d58e271c8a2b7636d835d0dd62e6a2d5ce4b06f3131472042df82d20b14905801f026a0b7c1cf831f06f2496c1cc8d350b56485c56e437985be05a409a82c5073e0c7c8c482932416007c038805b06f20e6469a85ab15ba130c2638dfb1c9a0aec5b545ab8d0a1a3c2cb85390b5534d60b48135058a0a4c905801f00e2016c6be8d69169a0aec6bd8b6b815e47dc5b587348b5701c436d80f90a5a320464386670fc90de603886df0db61a1436e868f0996131421685e70a7237ec6be92ab01f214b464082790fc90b7e1498169058a482c00f8071026a016c16f8675038202bc39a88090f7616ac1bc843f1be10de6038805b02d2482c162829305be19d40e080af00c6007c09a86db06f223be1ae8b9b118a1bac06680ef1cb10b7e1498169241601c402d82df085a070405788ef1c56130c71648ef8e6a20243dd8293085a05a4905801f00e24a641c584c3098e37848fb8e4c885b132c2628e5485bf0a4c0b482c52416007c038813500b60b7c0e080af0e6a20243dd842d0b5737cc7158467169a47dc714442d80e2016c057873510121dd43aa801f0db60de41ae8b9502e600349384379852605a4162920b003e04d436d88ef1bf61bac5a68cb70c9a37e216fc6db099213147268e2b05be37ea149c169058a018c038813505260de40d59219231203ac8a180cd00ee01f47138d31047e38a21bcc37902d204d4162839f063e46748c483750526482c2168d3486f30a4c0b483790b564a7c45c8e2696db2db471448b9a416007c09a86db1c8a170c72591d91bee0d745ca88ab8ca638f22d5c07100b605a41bc88b9015e36ac2d58e2686f30a4c0b4920b003e01c409a805b0db610ec4558379038202bc39a88090f7637c46f984671c5a47dc2e191d91c5137c639b87f90f661cd440487bb0eaa05a4905801f00e204d402d86db0716171c2e1852123b2109c930800f1c210e2e00f80711cba37f41c591f71c9d22ae14981692416007c038805b0db636ac0e080af0e6a20243dd85ab1be6119c8fb8e2900fa38822d5c29302d20b149058063003e059409a86db0b5603ac06688c512961bac93345ab8e721f9c3eb859702d2482c00f86db11561bac5cd85ab06ba173c6d34dab85260de671d8168852705a41bc919d05263862651cd771b0236ca216c07100b637c415d80af0e6e1fe43a58d6d232e05246d5429386f205a409a82c5073e0c7c1cd83a1231248648ce920b003e01c402d86db0876328c1cc842d15ba131c14982bb015e1ccc39a8737100e20243fc875d0f761ecc3a591bb0a4216f42e491f71b6a35ec0a481d0a3ef0f648fb51bb884e003c1ec813f1af50a4e0b4919d05252b7656e8dfc885b10ec00f807100b61a143478597254214e415d80af0e6e1fe43d991bb0db610b2651c37902d246742658e1f0d1e0de40b48685099614e426791890dba1b7c2f392192416007c038805b0db64a8495380af255609e465b8ca30b3a3202955c6db17362e3c2ce8b84a54f13241bc91892432016c39b87f90e964a9c6da8d7b029203e42968138a54f1cdc3fc87b302d20b1469952a18d1e1a1429c84cf0dba1b7c2f386db1b4e35a42e7852d18f9478e0d58e2686f30de4713816924160de470ac01f0db637dc5cbc35d172d0de60b48379035638521bcc16924160de40e0801f00e2016c05791e30e6a20243dd92a11c5a119c2638e2907b24ad2950c16924160de40e0807100b602bc39a88090eaa1ccc403871b23c610ec00f929906ba4a6e0b9800300d14a669058dfd098e498639b87f90f661ccc40387c124164afc6fc51e386f205a48f18e1584ae3852216cc81085a198c64351e380e2016c057873510121d5400f92b3099e4a9c0b4437982d2482c00f86db099613248a183792343389c6fb82df1c79450e0d581ad1c590de6038805b228602bc1bc91a1057238528d0c16924160de46f85143899205a41628473a46205aa1bcc25702d105ae39b87f90f661cd440487551b42499401a8e2882d304d40b4816b09560de492d82c7073212f47208b4d0e790de625584cf095e4aac95c416b82d20b1c09a839b075e450c00f86db02d6) (q (ReplayFast.packedGroup 6 0x1cbc05787390fce1f5c39b87f90f66067c6f68dd704721f0c2d68de88473032c6e6419f803e05a40358035033e1a14346862d03ba01c402d872f015e1cdc3fc876d026a08e42468759016e1a14346862d003e2bbc00f806b033e01c402d80af0e6e1fe43d9873510121eec39988070e36076436d87b922f239742e08e031ca6397c1ec845716f1123636d8e01234e18745c98383196508e600f806b006a067c342868d0c5a0774038805b0e5e02bc39a88090f76076405f80cb0986130411c828b091a0a1a11cce010716187437e419f8d0a1a3431686db1bce34a472c403580d607740b48071006a0de411c92950e3e067c6ef471f80e2016c16bc0af0e6a20243aa801f256508e603581dd006a0de43858df683bb06ac0d09275228500d601a81dd02d24a5400f807100b602bc39a88090eaa08e49598dde84731cdc3fc876d098a016c17d41dd82d24a540ec806b003e01c402d86e10db61a4434286dd1bce38ac0fb81ab06ba08e41c6828f0c36374472b8261065a0f243868b5c806b007c038805b0db62ddc262871f0f7a37cc0d580af03ba1cd42188437101237d43aa87bb0b8200d433a82d7016e2de6237848909d92dde0ec806b1bce37ec71582bd00f60b3c1458287035612360f8828d047107660b481d90e0207640358169248e38320ecc1691c1205a470281ab00e2016c2468e13058202bc39b87f90f6601ac00f8b77241607625bbce131c1a0be426187c2891b05a470281ab00d6383438f81d983b237ba035c06b095612bc2598e4b23c212323d7c35d06422b3a246c4af0966392c2558675059e37dc00f86db172e389a035c169091a1c0403542e186f60b82035c06b0f5e389c905806b1c291ebe246806b003e1eba11cc07100b602bc39b87f90eda007c8a88239063e1c325b6c6db1b8d1ebe346868508e6392a246c06b026a123416a839f0f5e0ca470c47af82d238248f0813505aa0e7c18f807100b6132c6f18e45056206b48b280af226e37da246c06b003e1b6c246920b253e13248d0448d80d6478c035848d0f5e01c45b68ddf0e160ac40cf8df296db01c402d806b091a0acc057873510121d543d7801f0cde2db41ae8173001a0a046f14b6d80d61ebc337861500e2016c05787370ff21db48f247af80e2016c06584cb2286378c71382bd015e1cdc3fc876d2462378c02d91ab23c912360b48e08833f07dc948406b82d2007c346868500d6067c004915308e718b4577419f80d6067c21d801f026a016c36d84730356450c23385c70b862bbc29085c9091911ce03584732416070400f819f087601c402d86db015e1ccc39a880710121f043dd87af08ce37cc8fb894709aa49e471447af80d611cc90581c100e2016c057873510121d5439988070f821c6c00f819f087604d45b6835d0f5d2db636d8e011976136437585c90b8637f2239c06b033e007c038805b0d1a1a14397862d08e62db405744738d0a1a3431681350db61cdc3fc87b3084a14842e38aef24f50be6342868d0c5a1b6c7028dd91c26383c0b5c6eb0c3a32ca035c19f23c2067c94f81350db601ac0d591430b8e148492e406b887605a4038805b02d64a5405787330e6a1cdc40388090ff21c6c3aa87b30eda1ebc1ae8ddf22aa01a40358007084e04cc6b841d980e2016c0b49295015e1cd4404875504de007c929817301f235aa0b5c16903b205ac93e82b11bbd05ae0cf843b00e2016c05781dd175e0b3c6e5816a83bb01c46eb82f9256d07660b48e051bde2ebc0ec419f82d2007c36d819f2416077400484730356450c2338df3098e38a43298cb488e7007c0b4819f2416077400481c1087601c402d86db015e1ccc39a8737100e20243fc871b0eaa1ecc23987af06ba119c3278cb48f5f007c038805b253511ce36d8df31c0232ec65a86eb0cc637f46d084c71bf1077626591b50992132c0cf920b019610ec0b4801f026a016c36d86850d1e07741cf831f065214e423987af055e2dac640827917091ebe21d807100b602bc39b87f90f661d2c8dd8e1f0f5e49625b5ce0f0a5a35aa239cdfd1bf235a41ec91a50a5a1d4492f842683bb1324065816900e2016c5b584c9033e482c065816900e2016c6f98def056611ca0cfc01f0d1a1a140cf862d03ba2db60d5846715df1b6c65d8cb50cc632c20eec169033e1c040b4819f05260774137807100b602bc342868d0c5a10ec5b68aef1bd2377c6f684c706ba2e9c5bc4b6d84de05a4149801f15de377c56e8dec95df01c402d80af0e6a20243aa8733100e1c6c00f8165256e01a430e800308ce499c0b944759c0a2b7470942938e5e2ddc8a941dd82d2032c05f8165099e10ec0cf81dd050e0a2c146803100e2016c05787330e6e201c3fc871b0f821ecc14984cd1a4a3754729429388761b6c92641dd8d0a1a343168aef1c01067e065843b02d204d402d84cb033e02a40d691431bd2383c1cd839f07420c7c0ee91751bf9077606580bf05160a1c0f8828d21ed067e26580cb02d201c409a805b033e0e7c18f81dd1bd2383c15880af226e11d20eec169052609bc0ee88b9a4720adc6ec41dd852604d4065819f073e0c7c264807100b602bc39b87f90eda1ebc0ee8de48f5f01c402d80af0e6e1fe43d98d328527032c0cf84c9017e10ec0b4807100b60a4c14581fd08ea22e41588de51b8200ec034871b100e) (ReplayFast.packedGroup 6 0x131492d40ad801a04d436d8d911be601e40564171a4b60b4c16480bf0992132c0b8819f02d2027c15e81b285a7034406e8d3e836701d425582c900b602bc39b87f90f6600d4216923123b635f20cfc00d026a1b6c6ca80ad1bed05c600681350db636240568dd682d3003409a86db1b2e37e4056d1df02f1027e0d781b31afd00d6918801f80b601d43888da0801b04d400680cf01b2036c06e801f006a4a146d48e0d00ee1c04035c2d5098a45f46934035803e003406c8e1a803f003406e80db01b2007c01a809f00d638e423a8e0e80d7027c09a801f001a036c06880dd006a01ac36d868d0d0a02b41628b4d02d2119c7148e270ca6096471786230c2e32ba0b4c135003e003406d80d101ba00d403580ad058a2d3404f80cf0db60d745ca88c51ca2130c0b48add1b7505a600f8035015a1b6c33f868d0d0a1b74128825704b2183472f86230da62e445c98631173102b604f8135003e003406d80d101ba00d403580ad1a62119c3848e290ca6377c23386db0d1a1a143168e270c3a32ba056c135001a033c36d801f013e0d7446288c301ba00d413780ad019a2e6c5ca86910d1a1a143168b930cc637b4725861b1cbe0b9c131832d071502b636d8b9b172a1a34342876f0c5a2e4c3318e231bd9027e00680db013e00d406e80d91c72007c94280771bde0b2c17c8e08813f04d400f800d01b6034406e803500d6036434686851476370c04f806324160b146fe8b4d12961dbc12c8dff0c46185c37e409f801a034401a8a3b003e00d4346868508e501ae36d868d0d0a38347158e591a7e0d7456e8b951736395432986631c9a2e4c26385370c5900d600680dd01b6033c00f81350db601ac262925b006a4a14702807706ba230c06682d31bb2027c9378ace813f04d403584c524b6003406e80db006a38141ae801f0db6033c9428077118603341698dd9013a027c0b8406b801a037406880db003e38347158d3f06ba01ac12b8e1c80d70b2436d868d0d0a48c45c9862904c63872006c16900d61c04035800d09564782035c00d02d2007c37086db0dba067c056928303b20b5c035835d172a2e6c3328e5d21960f346de81dd87462d72035c00d015a4a0c035846703ba38b2056c00d015a0b4c2558674815b107c713841f071e0e240cf8169003e1b8436d86dd06ba02b486583cd16ba0e8c6d940ad88de1b6c00f819f06ba00346f480ad1cb62b3a056c35d003e02b46f4446f833e0d7400f86db173600342cf8b8f244605a437086dd08de26741c5446f803e02b605580ad02e301c402d831f22aa1dc43ec875b02e1107e1c78389033e00340b286e10dbe1b6c25a84bb083e4a94716441f801a12ec25a806b02d2007c1ae841f1c6e2e7220fc26f0dc21b6c7278709054e34ec1488a34871f067c0358e41001a12ac94f806b096a12ec7268e371ca90e2600684ab253e05a40cf83891c110e2e386841e871300340358169096a12ec7058e371c1d067e006806b02d2007c0cf928303b20b5c17084bd11dd0de61d1841e85c31b8436d86910d0a1b742338e011cba01ec16590cb079a36f41d18155083e26e41a1832c85af0034941806b1cb239540eec4bd1c69076642e8e12833f00340b98df709764a2495d8dfc82e712ac38540359c1a37bc1678758801b05a40068701001a0b540358135073e076401a82af02e6491418f80711bce4a7c6be8379085a03e40d48be682e7076401a82af026a003416a839f063e01ac038805b22aa1dc43ec873b015e06b42168674806b0764035800d05aa491c09a839f063e0e6c1d0805b1bf601ec16591590516379c14681f1056243da006c1d900d605a400f807100b60774006920b147e02bc39a88090eaa067c01a8e2703ba05ca01ac19f006a01ac0ee807100b607640b4800d241628fc057873510121eec39988070e4e007c36d82d71c56119c8fb8e2900fa1c24260838f1a610b5e0cf806b03ba01c402d81d902d200349058a3f05ad067e006920b1bee067c006920b00d637ec6f9803503ba01c402d81d902d228fc05787390fce1f5c39a88090eaa007c0b281350dc21b6c36e82e10e1a107c1e690cb14410b8690580710db60c7c8e98d690b8e03e48f8419f801a482c0358dfb1be600d470081dd00e2016c0ec8169147e02bc39a88090f76007c36d84c309820e2c6fc86eb07b211bc32b8cb6806b01ac0ee807100b607640b4800d241628fc057873510121d541698035033e38ac26286790c2a1884713872d1c5d067e00f817380e24aca01ac2d3241637ec26286790c2a18846fb872d1bfd003603581dd03b201c402d80350e5e02bc39987350e6e201c40487f90efa1d543ba876d033e0e24713801f00d609bc3b7872f03ba01c436d835d172a05cc006827b052246a4170848d932237b2170c06b03ba01c400f835d0db62e6c02d91ab05c243ba1c4c19f1c4e067c6f1819f00d60774038805b006a1cbc0578733100e1df40ec801f0db60e2411c8e4b19760b8636d866305c22e521c4c19f1bed08e603d80af0e66201c3be8d2f071a0c7c0f8870d05120a3416e419f80d60774038805b006a1cbc05787370ff21db439a88090eaa067c11c835d1bbe0e242334239803e01c40b8419f806a1cbc03581dd03b201c402d819f1bbe37cc233807b0c3a0e340f88289051a453a0cfc01f00d600d40ee807100b6)))) (q (q (ReplayFast.packedGroup 6 0x47e434281710d1a18b4397819f001a04d402d86db013e007c03e8487005e0f4c1ed913b1b26367c6cd9213086e12f4375842912da1ecc3fc8737015e034416f87091a45007e34281710d1a18b4397819f001a043409a86910d1e1cf400f842508e60cd429c82c3058201cc23a8653243e393c6bd86eb070911d636d8079026a05e4079809f1b0649ec6f683210fca10b606c80d108d91096342868d0c5a003409a8d991b3e36246cd823d01de1bac30e807b058625ac066401f82e21cf4006809f0e5e067c086813500b61b6c348868501ba007c03c817908e60cd407980fb05860b042168073015e1cdc3fc87b30e961094386852d235d007e06e873d001a367c6c48d970c3a007a239c6e10dbe1b6c239423d801a489a0cfc19f047a032c0628171241616ac36d80bf026a05e401684750d1a1a14712471f9ad22e8c6d345ab801a043409a8d991b3e2d34920423d801a067c20f80cb017e043409a86db047a16ac6ca8179005a0a2c6fb86531c7a2d34720441f819602fc006810d026a1b6c2618de1098e366472681790ca600b41458dfa847b1a140b8868d0c5a067c06581350d1e08f45a68e591bce395430e86eb1afa14e41c2c52d193108f6006809f02e21cbc06580bf021a04d436d86910d0a08f40bc8335005a03cc07d828b0e22036406882c108da194c6da817d1a6d0b06342868d0c5a37f41c48384847b12ac06580bf001a04346cf8d891b2e490403a866d0516348c0f880d123a9067e06580c5017e05c409a86db0d1a1a14160819f0cfe05e4016841e833f0b040cf809f02e21cbc38f419f819602fc006810d047a131c455819e8e3f037425580cb017e04d402d86db0cfe05e401680f301f60a2c6fb8de31aee354c0398321028a437a388c4ab001a043402d86fd00e602bc39b87f90e961c343298de51af616b46aa470d80b6360c6ad85ad1bd91bf625580cb017e016c0b48dd71ad201d419080af237243e233fc00d1b2919a621d80dd0956032c05f805b003e05a46bd8d5500e600e40a2809a85831a140b882c105a6031436d80bf026a05e4016868d0196107e712847485a7032c05f86db026a05e4016828b01f603cc006810d0d221a1419a82d3098e107c327c1af1b0635ec246c6531ad1107e8d880dd09560034086805b083e0e2403980af0e6e1fe43a5848d00b618746c18d5b0b5b0c846f5441f8d0a1a3431680dd0956032c05f805b003e394c6f281691af635540fb8073083d0b4e3488685066a032c05f86db026a05e4016828b236203ec079802f0876037426784ab00b6027c2668485091210b416991d300e602bc39988070f821352236d15f1b7910b604f86850d1a18b48d8805b1cba37f46f48d7f1ab201cc30e81f7083f0c840a2866916910b4e8d880dd00b60b4c1c4807323f90e26700861d1bad0b4e342868d0c5a46c406e805b070a01cc16943859c02375c6b486eb06422d22160c00d021a367c160920b0c9e362a160c00d1b3e0b0421d80dd0956043436d868d0d0a18b46c4861d070a49042638d9b05f22fca1c2c00d00b619b49008d2285f300346cf8d890c3a1a14346862d0582037426784ab00b6027c2668d9b0dd625b4169c0af0e661cdc40387f90f821ecc55f4171801a04d437086df0db60b240d982df02e23644715807902f2008407d841f001a35c46c886db00f204d40bc80fb1aa2051492a805b095613242658e291c5a389c1ec82f882e30b2433a817103660b7c00681350db61a1434780bf09561324265809f08da0b4c6cc842d1c9a05e403a8d7d0a7203cc2968c87170a0e141c4446d8996027c25580bf03660b7c164805b033e01cc15c80af0e66201c38d846c85a70034265809f099212ac05f817103660b7c16481350db61a1434782d302d2365c7278073057205e46bd853901e614b46438b8507130e0c3f242d385a6482c265809f0956031405f81b305be0b2409a805b0db60e240bc802d01e603ec23a86151b42007c3da82b90fce37f46b48d490e9a14de296927288eb1a44342824f04ae0cba1c4c2d324160034265809f095606cc16f82c91b160ae401a42d3801a132c04f84c9095602fc0d982df059204d436d83891bca05a46cb8e4f057a01cc16943898996027c25580bf059204d436d838902f200b4145847505720af46eb447583660b7c164803487130034265809f095606cc16f82c91b120af401a417183660b7c164800d026a1b8436f86db02e23644715807902f2008407d841f001a35c46c886db00f204d40bc80fb1aa2051492a810d00b612ac26484cb1c5238b41c48e2688e701e40bc802101f6107e20f80cc82e30b240d982df02e219d216fc00d01b2034406e8db71a7205f46cc4171801a132c04f84c9095602fc0b882b900e606cc164813500b61b6c05787330e6e201c3fc871b0e9611b416f8d99085a05e46be80f301f611be29692731aad11b6006813500b61b6c6ca81791aee03ec6a9838f8072051403242df801a04d402d86db006a365c72781791af603cc07d852d24e63552169c1791af603cc1908be682e306cc164800d026a1b8436f86db05a605c49058dfb1b160b7c03c817901f60e3c728841f81ce03ac0ce438f801a362c6b486db00f204d40bc80fb1a92051401c810d00b6132426581691bfa067c1c4c46d05f310ec2968067084e0b5e8c5871a8367) (q (ReplayFast.packedGroup 6 0x1e409a817901f6007c23a800d021a04fc8d880a300b61b8436e823f1c9635ec6aa8df900720514039917f015e12ac3b992830cca393472790cb079a285c1d1815b137d08fe01a8171241608f436d8079026a05e407d801f08ea0034086813f2362016c37086dd00ea067c11f80af096e12e423584ad1ab6397472c814521960f346de815b074626e211fc00d021a482c0cf805b0e66201c38d823f0ca60e3c6a4423f8e66201c38d805b071e356a0b8c0a302e206bc6bb4171803e00d4051872f0cfe1b6c03c813502f203ec23a8709006a1cbc00f80a30cfe0034086817104de08fc0ec84b7097211ac25682e11cb108fe1b280750db601e409a817901f603cc23a805b015e1cdc3fc874b047e01d4160423f80b635ac6a585ad1bb105c636d8079026a05e407d80f3084a10b2051c035003e003408680a3241608f423a813f0c9e08f436d8079026a05e407d91b10e7a016c0b8823f1bf235ec6aa8073007205140578733100e1c6c21f8066847f1b6c09a86850d1e18848d8805b00ea02bc39988070eba1c6c006810d033e1b6c03c813502f203ec261841f058a08fc3298d1f08da0e8c0e54171847a1b6c03c813502f203ec079873d001a043402d817100ea02bc39b87f90e96067c140865324f649cc6ad428180b6352429b8dfc833f12346c1417180b637e46bd8d551c9e01cc0a2852d255104fe7058def0ca6384a051c035003e1cbc051813f013e19a4169841e827f007c01a872f01461b6c03c813502f203ec079802d0d0a11d4347813f0c4200d4397801f014601e423a86db026a05e401680f301f604fc39e805b050202bc39b87f90e9616ac01a801f0e5e028c14086db00f204d40bc80f30d221a1419a84750e7a05c40cf836505830a348ab42818d1e1a1429c868d0c5a01d47298d7b1c9e487c296892c833f382c9378d6b16d601d43f24171814601e423a86db026a05e401680f301f604fc39e805b02e20b041c2807308e104fe065828b0e21028e342868d0c5a1cf40068d9f1b2e362430e80a317520e1c66f40a38c3a01d40068d8d01b6016c1c6872d03e636746c382611b1d026e03d805b01960a2c0f8838d0476027c8ff843b083d00d601a929f013600d400f81350db61c2c03c817901f619d4167813f014606bc0d2809f1ad6350c6b48d61007205f48658d211c8233541488451239904fe00f80350e1601e409a84750db605e407d8675059e03cc93e805b0e0a171c290813f1bae359c6a38de500e6051409c87470e9a201c3f3871b0e72067c057413f806a19bc01a86db026a1c142e38521003e1c2c03c847502f203ec33a82cf01e649f402d86150e7646ac03981f70ee20a043ec87230e9e067c6bd8321027d067e3488685066a007c006810d0dc21b6c36e84ad08d6067c1c590cb07991c1600f80350e1601e409a84750db605e407d8675059e49f402d87051bae47746b38d471bd201cc0a2922314d11c1600f80350e1601e409a84750db605e407d8675059e49f439d866f0e0a07dc039805b0c2a0a048d584b70ee235fc6ac87d9064205148e746fd9aee1bf46a9473b9a921bf46b4470b801a365c006870b0e1b362c328810c813700d494f8035013619a400f84750db601e409a817901f649f433a82cf02e21c266f287059af6355437ec321028a45b2334c1350db61a14347809f0c4314d42e3447581b2036c8c3928482e30f6425a807524fa1b6c03c813502f203ec079805b015e1ccc39a8737100e20243fc871b0dfe1d2c3b6817108ea16ae6b38d470e0a49ca23ac6db00f204d40bc80fb01e6016c0fb80130072350c190915482e31b6c03c813502f203ec6a48d6902e2375a04dc035001a365c94f83d9096a007c0068d8d0566362433a82cf1b1607dc04d86db026a171c290805b087e4894213409b801a362433a82cf1b1607dc25a80750566036c02d809f170d00d600f813500b61b6c05f80cb0956131426582df013e026c0bc802d01f60a2c24180351c7a35dc6a98075007205145344035803e032c05f86db026a026c0bc802d0516120c07d84cb013e131401a86710c2a188423a4483a52a28fc6f744758cd2395c6fd8e4d1c1a01cc94342c585be016c6a48d691bf600e493b4035819602fc36d8135003e026c0bc802d051603ec07984cb013e131416f84ab00b649f437e8073015e1ccc403871b033e00d46f28d7b02e235520cfc2df1bce35f46ab8171828a28a201ac4ab003e49f4265809f098a0b7c065803481370034265809f098a0b7c25580cb1b1a365c6cc8d95056600d200fc00d021a04d402d86db02e2007c6c88d7108ce01e40bc9255005e03ec6a88145033e01cc15d86531c52121c71384ab0982131c16f8e2b1c5a10ec0d8809a833f007c05682c31be5007e0b881350dbe1b6c0cf801f24160b1423985ab047a133c03e8483090e48bc728401f833e003409a86db003e11d403e84871b2a00bc0bc4475803e05c4397819f001a043409a86db0cfe01e40bc847301e603ec161842d115637e46b481af084910b602d8d831c0237b40d7832122ba1c32212c6db00f204d40bc80fb01e60034086805b00ea12e43298dd71a9235a40a28321026e1d343f38739015e03640688da702fa34aa1c2c09f0db601e409a817901f603cc02d8e011cba1c3403992830e9a1f9c39c842d015d007e0cf86db026a) (ReplayFast.packedGroup 6 0x35ec729921f06422b52052c09b006a489c3488685066a028e1ae800b19f633c48698d1c813700d43488685066a37cc6fc8dd71ad20c84700868d0d0a37dc31683890c9a2d1201ac0350e1a365a01ac03502ce01ae3488685066a002c36d8cfb19e2341c86487ae806b1a4434283351be637e46eb8d69064235a436d86850d1e059c6fb85391bfa14b42b78b20801b002c67a80e11a29002e09a800b00d600d4168839b073e0e8418f800d013646248f380a3098e11ca04dc0a5001b002c04d91d1006a002c0068009026a026c03c82d100c60e6c36e86e1073e0ca41e881e5019a132c0358d6b0362383a006c09b001600d409a82d1073e0c7c1cd83a124164624239800d0146132c1cc409b806a482c03591b71b9e08f201ac03501360296005870100160b54914409b813600d400580a50e01029e3f38744801b01ac006810d0fc6194c8f640a5801604d416a839b073e48841d0831f2456028e36d8079026a05e4079806b01462e8c0d88db8814735840d38d7e813700d4035809d0152002c006813500b636246c6809b00f64564166828b051a0e6c1cf81f1231d026e0068d9700d6002c09a823d1b160b541cf831f014e1dc433a86710fb2131430a87b71b3236846ca406b801601ac051809b014a05c400440a5801601ac051809b026a0b441cf831f07360e84905807d0db646240528179058211cc07984c90e3e0aec1cc40a5826a01ac00580a3047e026a051c00b026a036406e81c123d211d204dc06b00fa04d436d8035013605e40178487019612ac26482930159026e0358035001600346c48d8d0562028c380406b8016003408681350db6026c90582d107360e7c1d0831f00d60b7c3a081c100f205e423a80f3231206cc38f8653073101ae005809b026a0b441cf83290736482c37086dd02d20a0403c921b04f200241e8817d03ca01ac16291d1014a00340868d4b1bde34b47048e0d00720514139843b23990b166b582af1ad109e636d828100f204d40bc80f300160e7c18f839b074200340869189165e2fd438f827913690a06005800d021a08f46c582af04f236348c481b30cea36646c28d5d0dbe1a1436e868f0996366c29c85e7252636520b4c00b013604d4168839f06520e6c031805b0dc21b6c36e828100f205e490d80f305820f440f280cd09560b14057807300ea05a2162c00b026a0b441cf8329063e016c39b87f90e960b146a68136858b002c09a82d1073e0ca46b642c18db601e409a817901e6002c90d82d1073e0c7c1cd83a12416018c02d918908e62cbc38f80b9095601cc8c180af1a8a00e48bf42818016026c09a823f85a20e7c194800d1b1d026e00586910d0a026c0e08475003f43d400f926c8383036c06c800b001a29ec6c2409b801604d436d86910d0a026c156839b073e0e8418f81c100f205e49108331005a03cc1d7828b11721c7a0e0c00b026a0ab41cd800d1b120ac489a8d8c813700d40058701013612ac8f0800a8137002c04d924f015b1b6c03c813502f203cc016800b00b60e6c1cf922105160e8418f8b2f0e3e01cc05787330e6e201c3fc875d0e96072c09b8d60813700d40058375001a36346cb8d89013612dc25c84ad1b36492c6cc409b801a365c03a800b026a016c05791650e6e08f46c587f905aa1db490a839e806b002c09a86910d0a0b1c1cd839f003f0ebc198400b801a04d402d86db003e002c6c88d7100f205e423a802d005e03cc07d80351c52121c2428e27019612ac26484c1098e1224056828b038238b403981b1050202ba01ac00d001635c46c886db00f204d40bc80fb1aa2051400f847524aa043403a80351bbe482c6f984830ca6119c04d92970362373c716409b896a389a01ac075001a002c6b88d910db601e409a817901f635440a2801f08ea4954514871d10121ca401a81b1034638b46d7927502fa34c42478082806b007c0058e05001a35c46c886db00f204d40bc80fb1aa2051423a8a290e36201c3a38733056201d4079805b015e04e425584b70a42171c716400b803e00d4005920b090605c404d86db00fa003409a805b0d0a1a3c11f8e4b1c1236546fb80db02f201cc0178487090a12ac26084c7091202bc7208e450a721ccc5b686eb100e327c3e0859909ad08fe36d807d026a016c11f817908ea00bc07980fb090e121425584c1098e122414080af00e601bc6b48dfd1a5605f4493428180b61ccc39b88070ff21f043a582811afa11bc72a42818876135211fc00d026a016c36d8d8d1aba46b46cf80db097a02bc3998737100e1fe43e087b3047e43441e983db1b2610dc21385210a5a171c6cd423f801a367c25e8d8d01b613042638d991b360df45b6417189924a7a005c0350016026e04f84c70cd1002e00f927d0db600d403e800d026a002c7048d951bc6036c0bc80fb0df9002e00f803524fa028c36d807d026a1a44342868f001605e419a802f090e0b4c26084c71afa379c72c8e550a720c84375852d1651002e93e80a3001a016c6cf8d8d1b12484c25e80db145e026c86883db1b2610dc95b91ff001608ea04dc00d1b3e12f49098d890db61a14346862d0982131c04d8d9905f224ea051c00d026a016c2648baf21a200bc1ed913b1b2636346ca8d891b1600f421b80db00d21c6c403876905f500d6006810d006a05c4905864f006a05c4905823d0db6))) (q (ReplayFast.packedGroup 6 0x373c864413f8016344409f8d1c82e700d490581c4815300d400580a584ae340a01ac09b006a028a035c2cf0cf100d60058d11001633ec03881ab006a49f403580a5015205a40ee805f09721b6c8659199015e1cdc3fc87b300161b6c8658d1500be12e468783d90c3a10e421440f381e60dec588413f801633f41ae8d62815301ac0544135851e28d2052c06b006a49f40d580710dc21a4434286dd079a04d405d80c7014a37947058e531b6a017c1d180df066a35ec9288321158a2bcc1ae8665047a37e2052c135018e02ec36e86e1006a0f3403586910d0a0cd41c580a5050e07040b98da51b7a35841908279115211a409f4173851a1a443428335071649f40d5807102e60e8c06f925108d619346f6805f22a105ce3488685066a3764709926f04f222a432b813f95b20dec04b8b10814b1a4434283350dba1b841e6927d027e05cc6d28da71b7a358419080a482e70e2c0d580710746037c928846b033e017405787390fce1e6c32681ab1bda3804190928e827f04fc9299268826b00d4035927d035601c436d81351bca382c6da805f0746037c0b981cf1c9e07642e191470ec61f9c3c091b283b312ac13941cf9b6a06ac0389283015e1ccc403875d0b9a073a0b9ce0b1b6a0e8c36e86e1079a37e41ae8b66826b1b743708035079a01ac93e81ab00e21b6c09a817303b208e46d28dbd23f2017c50b807b0196130c1438db7051a038c8a742798c9a494211cd27d074608e46f6868d0d0a18b48de423981be0e8c0d580710db6017c11c84b9015e1ccc403875d229209ce02f807b019608f6143828d22a108e602f80df074606ac03886db0472170c8a387630fce1ce405784b51c9508e602f807b01963784143828d2295076636e86e1006a0f34035800b0db6347467a90c91a2e0e8c3758bde82e71b7437083cd24fa06ac03886df0db637646d481d91c2605cc7078239047a170c2f582731c1218748c691ef047509ce03d81f103e60a2414f8dc48477017c11d423d80be36a403d80cb09860a2c7068e0903e203848b9423980be06ac03886db1a5a034c05787370ff21ecc0e080cb22c1070603d86e123260a1a0b9c6910d0a08f209ac6dd0dc200d41e6806b026a002c68e8cfd19ea194c1ae8c94826b49f409f8dd91bde494c0ec8e1311962ec45b2837f04fe20243b591c71c1101ae09a806b059e483a09ac6e1006a01ac03d82cf050e0a2c0fe82ab026a0394011927d035601c40b980cd098a132c8f581dd059e002c67d90c9233248c411c4135806a01ac03d82cf050e0a340b9927d035601c40ee800b19f633d4919805f07464542035d27f0016344409a81c1038a1b6c865806a83bb002c67f41c5801633f20e0c135098a00d493e81ab00e21b8436d86dd079a07046eb8dd91b4a0d741d180df116e2d945ae846b0ade02bc6f487330b86201c2e4875d039d070636e86e1006a0f3409a84c50db6017c0e085c3228a09cc1ae81c500161b6c67a83a316ca2d742348b57093e13846858b55086a343a0e2c035026a017c0e0927d0dba1b841e684c50db6171c2e1914504e60d742908da903ba09ec13c8281038a49ac6b5428196ca11a45ab849f09c2381c5aa84351c1109ee25a8e0884f3021c6b542738db613142e185c924fa37bc6d383a301be06ac03881cf0ec61f9c39c928d015d08fe39c80ae83831b743708035079a07020eec6910d0a077211ec56f03bb0cd41c541c180161b6c67e8cff19ea43241ae81dc826b00d409a4171895a29ca09ad27d035601c40058cfb1a2a33f467f805f01c612b41ae81f7015e1cd440487550eea09ec1488ceb026a061c67680f702d904d61ae86df0db61b7409a84cb0bd6170a01ac035013505ae2948b2882cf017c93541358dba1b7c2f3800b0db6432468b8d1519ea173c5c740f38db62b5c5678469159100d601a80a38016341a01ac685006a032492d868d0c5a1a440518de51ca6487c07940a3806a032492d86850dc21b7c3488335026a06e40b380a282d3002c68e41678cda066209ac0350192496c05440f3866a35ec1908b46814b0d745b740a38016028c67e4035806a026e0058cf2806b00d413780a507ae0a6c6e480411bbe017c04d8a9708ce38a4038872f00f60b0c14581f11c4e0f6430e8d7101f206a400986ff10121cd43d880af23b6035c06992751c59029601a807b05860a2c011829b0cda0a1c146809b00e206ac39e91eb0016344405280a9015b03bc26180cc81531a14346862d00161b6c67d8d1d1a1e43240b58d16813700d433686df0d221a1434781b3094a02a4265809b1b3636546c88d971b123664691848f066a357429c83210a5a2c1204dc0350152132c36f866d0366129413786db0d0a1a3c04d8e291c560f5c7168e27091e15bc6b885390a5a30f2054c2c30ce9026e038809b036600d4336826f02ce4a340548de51af638f47268d371c9e0af419080f90a5a035c3f240a982ce1a14348833523d601c433681b300f60b0c14581f1050e0a3414d80a901f202b42b782e9071502b672a8e451ba634ec1ec8041091e035c04280130e061caa054c6df094a1b6c6b98d7d1a42123c5ba8c4707062c1a052c00b19f6345467b8ceb057a010424780d7013f480c042409b813636440b3809e8137059c8a140358016341c34280350d1a18b404d92270d220cd41ae80a51bca) (q (ReplayFast.packedGroup 6 0x48417c476b85ea0d9a3b4c1fd05091d9e16687be8ecb161c16947638e6238c41ed90dc885310a416b80688ebb163c0ce475b85ae019a3acc43f0896412a339c4c50ce516e62dc850305a11d5605c80b70ce917a62f486e30bc51c16040870503991d4e1d181a5038904de0d78321026d1d3e28185830b5e0b423a6c1b703dd1d2e34f83bc8e8f164c374474586e209fa1dec3c5077a1ba23a1c1310b2606623a0c4fb05351cf629481388e771a1c13d473985fa09fa39bc4b108fd1cd62ec81ee8e670ee4374472fa346020a1e3c3c70e2e0c92396c2c905e11ca624480828e3f034401b80648e231644374470f81ce0a84178470d86e60aa2056c2c7037e02b2241c1f504fa120c10a470b89f61e4a384c5d109a51c1e1ea84268e0b48743af448189021caa2d3ca79090246fc2d380668e070bd41b046ff8926020a37ec30b22561e841d246fb8ba207321c6c13921da0e3236cc0e506651b5e05b80b507351b560e1815a8da700c420b46d18e42107c0e6467f8b9a14a40e68b4f027119ee09c917b0e7d19a6287810e8ca311fc8c2464f863e1f922bcc0db052215e2326c2010469184e0a986128c4329e40344613829a3d6a308c60904d5183e20090c32205183630484188b5b29e403245ab81d2127c04c45a7821e14f409c45818a4e109a1efc475074d0f761ef83dd0d3115fe2ed86e88afb1e343c2448389061dda2bdc0ed09d50cce86784f086570cac34583328af300dc040453781a6481228fc06123fd021e15e80868a3b18bc87d40a58346029228dc1a322b514660d191708a2f12bc93244d780de4a8a26ac00b219112e622890f080d3016c034406580b60192033c05b00cd05b6038816c810b01bc042408980de022213ec07304f905be038816e88570184215442980c210a2040c06f0101109e0308426885f0184217413980ba04e209ec05d027904de02e8136810701bc041419f8d36067a246c8010fe5121e4008790890b1fe43e644838ff21d9a240c7f90e8511fe4038ae68713201c1c444758f4e1e92239c7df0fb911c63ef87c888df1fb43f0438f901e0e3a236c79d0fd511ae3ce87d088cf1e743e344658fb21fa2216c7e70fad10963f387ce883f1f9c3b1438b90120e2a1ebc8090f550f3e4048764878f1fdc33d43998fea19ea1c7c7ef0cf5004e3878012871b1c1c009438b8dfe004a1c4c6fb0025071606c805b03890e1e07c805d22cd081e35d8206870b01ec3ed437d8d361b621bcc69b21c50d9634d90e486bf03b486c432980fa11fa04cc07701310c7634e860c86331a8418c431b8d420c6a18bc07d09010c5603e8484849f018c127428b80f60a2a142c07b05090a2603d828885f71a6c36842f98d3e1462170c6db0af50b7e36d857c85a71b6c2bf42d18db615e2165c69d0c250b1634e860e85831a7430842b78d3e147a159c69f0a350a6e34f851685271a7c28e42878d420c5a140c6a1063909fe350831484f71a6c36942798d361b5a139c69b0da9090636d8580801b1194006423d80c62ee211cc00b1a2d07de0058d1483e3002c68841d98016343a0e7c00b19f5072e0058d1a838b482403241c1893e13b20cac0db1451064e0ca86e70325067e35d86d082f3176487341738b861714281857e82e303b42764135857a017c0d5928f026a455209fc6e30dce0f2209ac76d0ff21e6200fc3cf0dca0f1a006c0350d221a1400f8035001a238c079400da47e00d48c482c700ea0ebc1cd91e7037e027c09a831f001a043404f8035058e0ebc1cd81bf23120b641ba800b0db633d48648cfd17b62e541af83a50f42202c3c3923b067227f42d38aac801b027c01a82c7075e0e6c0df918923ce01d40068135853619b48ac828d001633cc67a90c919ee33ac07c804101a602040b787270153201c3a9400d806a0b1c1d7839b017646248f3800b19f633f415b8653001a347204fc00b19e100d604f8035001602a468840af80de035414b8041010102a603a8165021a01e400586e10d221a1436e8d0719fe33c405782b300ba06bc1e6923319ea02a41d1836505960a3419a915108d60de2057c07502f605f400586db19fe33c469e8ceb19da0acc02e81af007e04d4040872910121cd40b880af1a2a12dc8658d16826b002c146829106ca33f2054c075001633fc9198cf119ea01740d783a3015233b407a8143026a06f468b84b7015e1ccc39b88070ff21d743a581d1026e04e418f8599071504d60058cf100ba01d436d81cb0ec21d8c3fc87e70e961ce409c80af0a4212ac25b85c71a2d02a60058cfd19fe1b840c08ceb054e0a443288a36814b03d40a18136813f002c052803500161a443428335013e341c03c86db036a05e40168c7702fa059408680f3077e02a2079c00b1a0502a61c5800b0dbe33ec6888cf119fa0c842348653015234740d984a4813f002c68380350d221a1419a809e815303cc570409f82ca043403c800b0db633ec6888cf519e2017c15e8075034a0c840068d1d0972194c67e8365053619b4161828b051a33dc675802d01a6010404f913b08d206f459986eb1a2d003603a805f00160b240d98d15001a12b405787370ff21db4054824103e207dc1458cfc81530b249184035801633cc0058d0702e60d7405480352416002c09f819f026a094c6814135801633fc37086db19ee0a8c09a419f8016) (ReplayFast.packedGroup 6 0x15742e88543122a24cc48f88471d7216440ab87aa9a4f0dec8984d25835224ea691c0c1004244e2690c0c30182347e1d5839c96d70304059814103de33ea240c0830902043a214c92b1de5004632488fc800b00440028428925710ec223905e86831af41a08b6a868f0d1c267892b06b23474683815f0a62345468f8121076211444794d1f91ea10e4837492b9a3a24ac35d8d109a3b192423046fd85e61bf268dc6bb1a1d345e031843908a23b4a68acd150a76153c47a4d1591ee14f449243479a0e0d1a495cd151a22343c4954d15907a34444188d0f0a9e20ca681c0c50182171468185c29a23344468a89250aba23d268ac5470a9623da688c83d1062150c41a4d0f89f614d2495c92b0aae154c47b492b9232157447948d9818a030435d85c4868f0d1c4958d0f1f5a34441ac83b11f4e10fc06080b303de3df40aa88d9107a14ec41980c50166192422f83ff09dd34461aa892a9a1f24ac1aa83470a560ec40a6892b19e60d1406080632056030c4138321073a4212679c35912550ec6751852b1e310d1e298892b018603044928d0f1a220ec446e8d15106a0d1c1ce8cf31139345606080b30282071c0f78ebc87633a8c1ab8341106a22740a58cf307623af2688c92b06aa14c449a89251256030c06088dd1a22345441a8347073a22741bf8f9c9a2b03040598141038e07bc7be4d118a6224ac1ac814d1069343e2988935018603040318ed91f12053441a8357068e23741ce889d06fe407a495cd071df2341c298806320de3e5480b843f0a5623d468586b91256186c32490789a17192413c4d07818a03042e285c30d76340e281853499ff3acc67ec14b1d3133ee67d8cfd1d02050c74c4cfd9d6633ee67d8149029e3d5267dcf5f028a3dda67bc1491fbd33d61b681ee99e73a8c1908f0499e33be47ca81451ed133b667690372056185c81c4ced99da429c30c90a899db186c30e90b099d741bc30e907a99ab030c060806306561af45b5839a996f0dfc88f8cb3874a32be23a88168fe70dcc3f94ca3a2560c3264ac2d904cd236647b8831038e2362643c61b1ef532061b890c098ef16243744c519f263bcc0a48fdc988f191420c4bf5818a02cc278451f8e421ed421d8427000e019a11dc51f04752fce349869704192f9e1ea8435084d2f7e3c381308c43134c31087c497b702e405b86789773126c5d8c3db065115ce2b99138975f02cc05883db00a600ca5d3c05308c2105a2dcc58708f216e25d1c657161d2e76629865f14ed2e6e32b8c509733195c61d4b978cae275a5c9c65718812e3e0f5815a970f1bdc87948018d7a0d1413945e78b1e179a19dc33b10012e160db82cc969b17cc5a6411b8602046c18d4b7986e6025c1534b7787ee10240194b75869e057a5b7c37f074d2db635c8b6b8dea09ea5b2cb6510c92d9e03b807b045e0aa25b2c07700f60ba411082a496bb101422f4b4f8d1209ca5a6c63b22052d161b4827e946f02fc058807d00ee28da599c6f50c9209ea120c0bf017601f403c86890b8a0902597c1eb07a111c627085ea873311c41cc457188d215c2485c5950949217e32f890a90ab215432b885e960f08941524add86da01dc03c8adc960b1afc29a4af38b161eaa577c295051e3cea573cf2f05223fea56ec58f03d20662485c65912152b1603e80790b0a2b1256bc6b7221d1d0e03b8027002e01e43a18192959f01dc03d82a6958b13f41694abf80ee01ec1544aad84ba0a9a53dc36f14f521964ba865910c92a5e17482a692bb257432a897494f708841544a73a212204a51fc3250e2e201251dc40b046928de27884a4946b00dc03391a309ad28be2be8324945301dc03c858f03c60662510c6ab05ee0ddc88d4a178d7609ca4dcc48d10251fa61b587e8933b22ec448837f11ad2646027809884130824105869892db0dcc3e4494b8b8a02d4277438981de13ba02fc05f03e60e2249dc0f9100d24b603a84b708fd249e06a80df1cc923be2e685d11e410a76073829d0131238e07581b70199232e07588c38372033245cc637186122de31a86311859203640687fa8eb71d6c21346138c26054c0a68f530ca63d72235c46b0e4922ae7d48fab0c323e1a454c037091e020a3bdc2af05623cc2236c46d0ef521760288130902b1bcc374416d835203e40b6480f8b5a1caa405d21d01051ca606880370bb21ca42754669808e19a2166c07b059a0332404c44b0a1e019c921810e87170e2c38e480780ba4aa209ec1a3238604f2400c2fd06e20a1a3fcc1bb059a0e523fbd1070f451fd61e5818b0dd116962d286650dd91fce2ca809703391fbe163839e8fdb0f4405685ea8fd711cc40a47e985d20f423f3c35506c91f9608f82868fc7088413f47e18dea1ba23efc58b05351f7628182e08fb7100488147d985361f5e34991028fa313f43c947cf89fa0a6a3e6c6f506ae09ca20ec0970555104e209801d08391f2607480988f8f013c24d83db08291f0e17d868706391efe34a82c08f7b161427e82f88f7713f414947b9845e0c6a3dbc40509f60aca3d9c405056d1ebe179837f06491eae27d82f88f4f102c15b47a586d20a1a3cec40b05811e6e0f483ca8f33101488147918bee00ca3c3c59305351e06166839a8efb04ac14947778bee17d401947758d3a1ba23b9c779074d1dc60f381d701991dbe096831a8edb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1752368c44b1c65175621f8e3f088e38ca29bcd530dd10ec62cb85311d7223bc74f8529124904f616c8263097204f41d88f16827b10f421f8f228083010421f813c877305240d181af8da2019209ec5371102010409e800b086206bc2258451212638fc4308926835f220429b8041035e17641dc816118a221121dcc04108aa220429b81af0bb2175409e800b0dda3fbc72383b90dd2203c6909086901f3ea40d1814901b2018c69d902c87733ea47238063205a002c06180b3063e146482886e9077235ca376c0410896220429b81af0bb2175409e86ed1fce203c1318758901f3e847198063204a002c28c831f064241fc40783ab0dd1203e06180c107291bb60598431018a13b44408537008204f400586ed10d2102c6b389310a962112376c431004a00540908419123a155432289788baf036c0318ff51e6a00ec14b880f09ad06be09e800b0862390c2258451212a42846ad8d58827b04f421f81af0762175c827845504c6429a1d8cd4704c61144826413d887e018c0d7813d2056175c68b41afa0de11442eb906c827b0ac41d880db08aa0534228813d035e4a7209ec6f30dee030c060813d073a1bb44068343108d1bb61a1884887633e9c22885d71f4904f684185d721090106440853708620ec46b680410a3a206409e8f171d3e3c6c2218f090dda1bdc37985db04c63ae4773814b129a24ec1d188e69277030c060881b9e020d0c1ce46ed90c23434493413d903214741d88d6d0862030c0608063087210d476b8ea11e463c34295893b0dee1bcc2ed82631d763bac0a5894d103604f437688ea9037030c06088ed0ddb0e8c1a1839d1e0504f606f80590d4a1ffc3fd90b90dda1bc425e83a3103604f24a6c82d1092211c1d1880d901a1ffa49dc8611a26249e6ab85ea90d3009400a894c90c3009400a8515109f163420a48199de610e477b404191020ec403185d70bb201047798ecf1d323acc0b08cff087a352450b8849108e1a943ff85550ff620cc85c8d370dda1874420404188620314059804109d9059e78d84351e21010669c853711020ec4020831302ce17642eb85d51ada206474f8eb91d8e3c240a5804908921ba478d82631dce037c74f81a3032239c46b487049033176421a843d1d3a3adc7628f110296098c77290cd06e6206414b81911cdd206640f835306863484434884f109a0dfc77f43139a1a10d4684416784c2059c68c843d1a19059e6b680c3004643346b088608083220429b83b10bb2175c6b68431092e127c6ae8041219a0c4c6b88c9504ba206449380c300460dcc0c1828502cd249e00a8023147634f20b3c927018603040a08343072a24ec0b34c9591020ec42188d5d008235c46b690cd018602cc64a88191ae70dcc178416780c63a7c7698eab1dc2059c7804c958082018c64a493b80c610f47528edb1d7e3c7c756852b0562068c03a84b5127535c66b08d6d818a030490b4d6186da433240cceed087a3b9a020c4311aba127c24b8489110214dc1d885d91a72018c1308d6100821dec86683ab0772060c7718ee71d9a3ac474b8ee91cd63a9c29584b501a6021a3bdcd5303b901061d082d900820dac15540419ad2249c061805900460a1440c877b1ada01047638e931d5e3b240d18d71096a4602020c041239602126b8c14b034607426b6c06305620abc765477b924e018c02c8e711cca39cc731877b034612d48a84d698186008c14682851ad2399c1478e689ad71aac6b1d235222135862188d5d11020ec424b8d611ac643326b4c291052e3b026b3cd371a36192a6b1c0c3004621861b9828510c2030c060839b12e2233c4be88e704ea0dec76f4d61818603041cd80349abb009400a869f0d3a10621d8c531076224c26adc025002a127428a84149ab317946abc1890dd1355601080150d421a7c0984d53818a018c01290d1001b00340f84d519fce10ec7f4494d9a7a1052440c8a31a720d1c4a98d51129a18d44404d51868e254c69b85491249228e69c834712a6155448c48819a720d1c4a985370ac2152441e8925024e343c44089550d861ffc45187fd2256444268bc0631a2e40a26a6c4511ffd351e2288455214514de29b8e871a8e352e2288f6e9a8f14dc7438f711eb210c406280b31a5e17640ad814d08963db46a388350a7a20cc3de8d230382064a6a3c5d9004a005457985af082a348c24f81928a6f10fc29b46d5818a02cc27645379d023a3436a8d47068e1aec37982fb087210d46a58e8b0a6e3a126a3cd391d1a1b546a68d4708622fd46a24d479a8e056a6a6ce81087210f421a8e8b1d1e3a146a58537107a15844a945378862016401280150b5e2bcc6a385c10c1a105473c8e891cf6122424f8d2300ea12d473085371ced1b5674684310daa344473a8d471a9239e26a5c0631cfa0ac41318e7e9a93052c29588349a8f17646a2c4391d151b567468e751a721b5473c84390a563a2c2ec89249a73172469c4a3b86e628ea6a1c5f3063914de02085369a7f1a4c34385349a7b008400a813119031a846404d3b857a4a7269cc3470ab625e269bc6bf1a1d18ae895830e8c4f18ac34386269a6b16443d54d33887e41c2698c43720c534be2188bf48c1b009400a860c9a5310e469484511de534a62288d289a5b3dec0a28f609a571a94376413d86420af409e4d29887213441a3855b0a9e) (ReplayFast.packedGroup 6 0x1b4421880c50166018c0a9844b1f42409407a81950e3645ec2788fa103b2433c2ec817f212a3f140d6873c827b06bc131813c852b11442259092835f098c0ec84311a8e0a541b981ae852b03140598332835f0efc06180b305e106366a3849f0a6d04f62188d5d1c8e1134719405f811204f47ee805f1fae11541318fee80bf010409e8fdd01123dec07a81071a5a018c7e881950e361c741e79169243a036c01c8431021e14340c68fed035e3f9c22683e707ca3fbc0418f2d04c23f3402f8075103a12647f541af804a005420a8489093e020c796418d80c63f4421880c3004a005401184cf088e114c6a88fef0c1a10647e685fd03e60854146828f050a3f5209ec089052a04f40c681a308a23e920c6c0890082053c06c803900c606348148fa5209a03d40ca871b0bbe45ec2e487330a3506360448041029e036401c818d035d0ee6286810e827b022406c8041007204f40c683bb07723e4a1ddc13d031a0224229804101b200e41dc83ba831b17240c643bb84c63ea21d5c14f007207160d181c4827b0a5409e906c852b030c0608295034606947c98f9b07760eac1cd43bb852a068c0d38fa71aea07648668d2e852b10c406280b309e20224020814f01b200e414a85ad0ec10a562e480890082053c06c81cc826f14a441a408980823bcc09b8088831b173c694418581a6020a052c5311265022621881850a1a009400a850f1e12105424485550a9e3a7c0a380f5020e030c0118595031a39c401f80a507763aac0cd81a906e604e414287491dc24874041808901aa0a52052ce71020e3ae40ce80d301490eee68681d902fe1ba41e183bb0b2e14c441a81e31a290eee06080b31e32176c0f78cf312a506362188025002a10540318ed31d3e1f1c24f8f151e2e01d425c84ad04c63b9c15880e3100e068c0d48eb902fa3aaa0c2ce9f028e041c1dd84811ce20634755818502fa056c41987ab1069063608383bb1d3e051c07a81a902721d248b4919b090239c408380c5021e05bc0238f0917723c542b78f19031a056c4198835031f164c3d5418d9a1a076406280c1031e063437485db0b7e1eac48e44819d3e03d46918eab035219ec4a643bb8f7a245c29885970b5e0d1c48c855b123d04de0208e9f01ea018c7698ef3020e10c440d84811e2e051c25c85290a9214f42218f191e12213c49385eb11020eec78081370e9245a449d494d807e043a49dce9f01ea0634087803f1ce10eee1dd80c301820e6a440c84f1101249e36785db02b6211a427c025002a162c42748819a1a076437440a59d3e068c07a80631da6030c0608059039a1d848df80a5026e0c7c68f8f0089231244041448180823a7c40d88811d72050c07a81070862031405984ed091216340ad853d10660adc24f8e71007e034c24048819d3e17642948f1890c31a4c149481b9d3e1cce29485430a920d1c4a94295852a3b9c12e8ec68ddb018c35f86288bc7165c06280c1004a008434786850db6027c868913b0a7214b426a89228bbf05240d743c187821cca1d8c3131de6112c82f4313887e10d477840418626163c020831308620314059859509d5010618980410b2e14c449d858f0316177c1d884311a2a112c22890931f4a145429489168bbf165c2c785310862345421f84390a4e10d448b85151e190c4e0208313103224ec2ef86ed0baa165c29884310872149c2f18d11124a055c4a645e38a62178a376c51d0b2e14c478b8e9f1e36172c29489250bc717842f186cf02ae24cc2b088348bbf20642cb8531087e11447d2814d0a5220d41ac8157126617a42ad89248627177c21f80410b2e14c403183130dda3e1a189c0410626177c40d8d2f0016165c21880c5016601644308d751eb23e3c22584551102036c1588fa11f52098486784ed1f063dec24b803b02aa069c7d18065125a1c6a430c0410b2e14c4376481b8862031405984f10bbe0c4c02085970a62030c0608063087e410c7c9901101b606c40a68529056245b494e8835063e41540b081eb0729177e02085970a6228ec2ef80f31de63a646808d2f124e203e0c490ce8bbf34bc02085971476220418985310862177c0b38d5d101e10f40e586e9219e1bcc430416782ce10f42248f088bbf165c440853118a207646868ee71d3e14a437480c301821b3c37b85df1266237475c85610746206c41a4c518b2e14c4293893091031b944404a3b8082165c2988e871cea14b44984313862628ec7438e81087a098c7474a3b862610fc7b3845504c63dca49dc93b087e352a49dcd451d0d0c4e0208313127604f440c494d8b9a3aea49dc6e50b2e10c406280b309e222060c485e48627354c02085970a6210c406280b3062620644408ef31d32340427890cf124f0584477cd491d65220640c8d530b2e14c421880c5016613c421f8f931c2e14a40a68835219e058240cc81910d310fc228906c86270c4c09e45d5887e147421c8f228627010418983c10862031406180b304c613c412e82f10de6177c14685d5087e01042cb853110c30104293843d126624d475f8ea50ffe35243fe834f068644ac43d9111113917560598431018a13b42cb85310baa203e74f86ed8a5224c22eac4890a6e127c22a8fef20023ea47a780d9029200ec92b91a3010914de2258455212d0c4e2cb8431018a02cc29b8d551aba055c18985e509e2)) (q (ReplayFast.packedGroup 6 0xe6a68fc1650ed53466017801d0261345e32a8cac9a27100411c4d1189c60332686c373012e1d62684c1c3074d205634d88149a0f14140194d018d620dfc3774cff820e05940cd4cf389e233860768198992b444c3814c5386f61ffc886870298a304ec89687fe8417082c0fe831c909f213c4094c478a0e00ca617c5510aaa3092615d1150ddd2d362008b4c971f03b42784b678f124442577c7fd0d8d1d6617487588a5f1aec2974ae78d72188a559c663186128ee3318cc4943f198c63946ff8aa61bfa509c5450ab630024d9c62b0ff90f9e283869887cb0f941f3494d984e14f4647494ba2221fdc1d4493ba172073a496c5a320b1249e32a8ab2924b042c4d949198046030c14547e18d361f82477c0c703dd238e1bd8b8a91730ba415548b78c7a0c72451c65519ad220632a8c9290eb153c29d8c1090d3103c42dc2310581213e3ca87fe907b06d4066481d881e12a240dc2250581202e1bd913e900f010443a47e7844a0b2a3f2c5510a7602923bdc22506391d6611282aa8ea3284c32a8a1e8e7b010447947338a86316a394c64705951c162a785510a76305237fc54f0a76270a36cc54513b51b5632a8be88da30bac15546b38caa31ba33fcabb0cc62b0a33dc9710caa2562338cab90caa2af2310c0dd0c4119be06987048c9f069c33f451f81ba147a2f3caef15cd178e06c8db08bbf130c4a54537887e14da26bc6311171035e06b86fe86670b1c47142b1837a0cca120c3710fc90636579818c847316548cf41f18d7609020e7c37f223d027e06884d68137008c061828b0042030489d91ad013e026c07c81d9004a1b6c0628e3103e212d43bd8063039e0ac42f182390b8e14840d48035244248cc327839e820706f408145dd86de2d9a2ebc6f3142d0cee08f833a800b187400245d589960b3c06645cf8062093a2dfc1e90bcd16b632487e68ae71a54314451d8d2e0cc211dc3d5085501ae264806a800b001411d44b9837e170a256c48119a6196c62944818cae1954627442f8b160be2210c6b30d521abc67043e587ca14721f3c3e509723c8a1f2c43f1a8d0f3e61788b71855040e0818572877713f417043858bf600ca101c20307090ee6081857722710cce26385750b850c4e33780cb0ce106be2a085470a9a31a209bc137123204f62a28916826f154429f8924810b13bc22d405f907a14ec2a88835108e341c29840418082017c042813d087e027c083843119de10e421a843d1d423a74752813704c6398c74b8d2f109e0c4c2988ea30a4e06bc49986f30dd20984749829706e6216a0d7c561035d0c4e677809f020e1764866815b1d2209840a88e93052e0dcc40f42958b2a067210ac1a301be201a0e0c69d170d04f602f843f0279063629880c501820a5209ec05f0082041c21c84350a5604f478681c1031a24942ad8214831b10c406280c1004a0054298818d082a0a563de85c2842b021421881951a21070602f8435087204f478685d50082051c2958085020e10c40e08215052a0d6441a4295804a00545798c46842b041c0c288468383017c02081470a56041c2aa81c115e6061441941c1820e06be41a818583c6056a09ec041028e017c21e852b010a041c031813d038606140d785dd0bb22e3c29888dd06b224cc2aa891705f21a2434b81c1074e0dd419a889d06fe24d20e0c7a30f2a1ffc49a41af8862031405984eb031a24942ad819586b224ca0c6c5311a6a165c4514185906a14c42cb85d9032904f60a3852b086a03d4083843102b620d42988597032a16bc0c68eb7034604e43a48751237e487492f8761027a06120c6c1371a4606320cac83d068e156c423418d820e064a0c2c4350862031406180631da20614420861d0cee3c4a0c2c0c50166185421784ed000e0f6424481851e161264737413d814210844208d371066153c0e64085808202140a3805f087e3a62042c81900be0c4c21880c5016613c40ca84890082021421881371cda00fc74c80f5031a3acc09e81a3030a148439591bf02710636042805f0082041c2ec815f0a6206320cac08500be01040838431018a02cc012801509d61054579813d0bb2057c0c6cef90a4e20d209ec0851d32017c020810702b223ba09bc0c501660702044c1b10a5a04e2042c43f00bf022402080851f26051402f8107086221a40af8bf50bb214c409b906e810b017c044804108620314059813d035e02140a98451209a13b40ec82951e7a034401c8489031a1c74032418d81a200e44054085886206bc6ae805f0082022401c81d9004a0054042814501ea0ccc0c682951a2e065438e9169079e09846a681f3077210642fe8299042906360ec8431018a02cc00a818d1a8e13ac4b690ce866702140a280db020e10c406280b300c601641dd8d4707ca0f9c22a902d213a0ac40ca871b0e3a48743948333214d0f9e0128015092e17043de841487cb11547a743bb810a051406d803908620eec68b81950e3a48741e782611a9a0f942288f4a87cb07cc012801501060a5c24482150bfa105a1ddc0c5016613b424b8489028a036c01c80650e361c7490e82610bae0ac4041835f00b23d347a48333836224b2042c0db00720764218845102a611547d280651f521c7490e82951e561b542448085052e09847c142959aba031400a86d9093e25b20d7c05f0112010414a813d0eb2) (q (ReplayFast.packedGroup 6 0x378629887049b630dec1d34af98b12142c0bb8af91603187c1694af98b1238bc170831702ee43aa57bcd590afa1eba0bac17505c12bc657b8af90aa22c0256dcadb15e12b1e1bd8ac69b5736c46d543e78d860f9a6ddc31d0d2a17d42fb831b1b6b045c0194c8585fe0c040194b6986062da2634c063018638b22d5c04f0b552da6182803289d7130c27549c7938e27042af8c02938f15642a889c68a33405c77c90451f2a14647ef4af196d20e0c57849558b3a32124a4cdbb1b6a378463448c782360c6c17f8032917f25544a48599126922f645e88c70a7622fa490c9210a7624d2727c921130215444aa4e4d8b2642d4019811905f1392e36183309c8f025c4854b3b823e0a02566c37b06fe2b3258ecb3b163937b60f185e8936f0ddc4db4dcb9bda27dc2d189ec8dff1bfc6e54a03940639162cc89f49c87319c646853d18492b8e5ac838315c52b6e1bf837b15b539060ba82d29c7f30e42688c569c7b163c40a4e3b81fa03fc34c4e39817203240f74e378372171271ac1b7073538ce2ca84a69c5f16241684e2d81820e6c1954e2b81160662714c50b05c132663538c989a572a0c1c18a8a909f213c6954e279c52389c2ab853d13e938a663089e90a96302a713cc170a82273a712c015004a106c22d4e23802a009420d845e9813078c532c34302c1296e2a689e4948b299452d85570a8230524c3cc791446150464e4985930e15542ac8984930f29142b0898693b715542b089da9313302429f855913113026527854d130d12863e884a094cb317c4f3854b1811296e4e6853d13e5265652d8a650a822652710c6a50d52327a70fc6a50d562d4270ec631157512862c783ff09c21e4c15b84ff095212840c390e90bd1214602088509c371bcc4004e19816e02d41ce448b8916188270bc63319b938562cb81ce9c27380413f4e1186fe0e92707c0d900d1383600b81311b51382e65786ee87bf0dfc1ef8d009c1302e42e348678cba219a703c59305f12816502854d191138162a2855f13dd380e35f8699070b17e41c242458bf60912700c219044e00ca6ffc6c1049637f62fc8628891b0bcc358848c94ef197432a8a769bf7156429f89ec87db0fb41f58bfc885b08fc21685a899532cac1bf8ca8947728ec6664df985e60c36085830c8f9b164c3e686890ed937de2c987409beb0d646854df386b209e26c3cd870cb219545384df18b3616746414def839e44546ac4ded8b3616744f54deb85e637a688e8de78fee0c326f2c3ff1895378e00d802d0261344626d8d109b97372c6008547138137366e68c0f0a82271a6f0c55d1811377e06484ea9bb303b40f78dd7819213ba6eac4c70e61374e11482c49ba3141434c4dcfa2d21ec26e6c53d0aae27b26e5c5430aba276a119c12904660c6a1abc35706c93726027819a90070d1413c461f898e0c5a237c80308de187a6a5c5f31a95091612286289b8f1b043144a6d803600c420a4a4b949629b26e2c22b0595370e1fd82c09b7736ec6da4dc18aa215542ac89c6903b31d432c8a5881271654049881c9b7b165400e8093081e30826ddc5530aae309a635cc6b0abe27a259dcb3b0a9e2c0258acb150aaa2be26daca0b139a153c4f34a13898e17124a6c04110611c164a68705142636d24a6cdbd1b7625326decc5918d215246014dbb8a7e15546074b3581da2cd26dcc35302c136d662f854318112ac62fb821b05812aa63148623049219d2551caa3156216645544aa38b3a166c551499b816603146da49999332266c2a68aa49b6f0f2c12e83cc9333157c2a289989b6b13bc22e4db38b260ada6d8c55f0a8a156c4e14daf816202ec0f787429b5736ac2a68561181d36ae4e3854913d936a603c80770335369e2fb820c9b4b07bc0cc4c219842129a6cfc4a701d213c26cec2c30509043e087916b0399366e1ed83169b33339432c8a7e973b2e7432b86591499365e65a865914d529f6671865914f928c632c8a309897164c6254d959b1a331a659ccb30ddd364e2d18d2a9497196432b8a4a9b2318bc3ec4d8f9a020dfc6594d8d8cb229ba13dc63f04f52db631f8b6c9b1718fc1bc47cf8b0a1f3a6c4c3db062914be27d852e9b0f334c32e8a769897048415b4a6d9896197c5364d858a8a156c6084d838d8217ec34c444f8b46166c6474449889e112421e90929b0315246444d7f87b635f602984169af7041c8884d778bee086c18e4d738d7e1a626b8c65716151c5638a86c69acf0dfc37e4c4385b2359a59ac5952265295e32b8c428d6b154459a438f85e61ad41c74a3d8cb228f23c8c2cb063a103c3c84a5394a6295c32e8c6c94af1964529ca530caa295a6b6c5f31ad31b0465f421581ea08526b3c1c3075135761a2827a9a9b1a9c6a64d5b84263566179830a9aaf12fc8a74d5385b20a8a65fc24b0c512d9e1bf8b669893312465f865b1895312632b86551891354626083169a9b18c43634d4b8d7e188a6a4c65519110f7e1ef88169a8f0894151495b8caa256a6a2c591092e130414d84ff09fa38c269ec4c109e134ee35f862c91730dac45c4d39823200ca610ce31098212a24e4c9c91842158450249c98ab6157c4e44d3581920e723bec591081a1df2697c33d06551f861b587e09a5b30cc32a8c2c9a53156c2a48c8a9147228c671490180822402691cc3919be18cc66c4d218376) (ReplayFast.packedGroup 6 0x26262f9863906391c2621c87088c3f0f6c30f48b78be622da4abc10b1945015602a823492431bcc0cf49158d7609e239dc3510452245413f86e50e760c7248ac69506392416642803302260a1a47dc9b90de10ca626383288fab26244ca45a98b5205bc8cd87d491d70b6413548dda16a0a6a46dc5070a690cde19b912891b3015472b48bf8de60bea45ec6b115ed22c63588a73223d21ee0da807901da4702009d25f002521de02d9280836306c42948e52905b12ec5f34827895e14ac5f34823896a0f6421345e38b9a069c2f14809807220221d6c3b7075a1ba23f2c9050f410eee2c283ba8f270db434f874689e70ffc4c84137841e18bc13440a58d5e29cc138405f810a253c052805f02be04dc2798547108e3af41a344f382be24cc41a82730dea2daa09bc15f0a8a157c41a405f8f26017c352894f008202942a281370abe23d43de8835117e056c0e18ec508be116c31784cf0d8e13cc2e9405f929e1e4c02f859d0a8e14ec1a38847123e240462583ff1045017e4a780a512660d1c45f87bd122e154c1ac805e8f271e4c3f2835913011f9649189348f2724d44a78547109102963c980a5126a253c2a3812110911e4e0528921129d02964a780a50f2616741a389528f27008400a80a50262253c04289170f2615444ab8df51a291e4e4a780c5018217141a387e4814b253c05288bf068e1e4c499855f024220d23c9c0a5117e248c1a3894f0242151c42340a5814a24c427e87cf129e15141a389010f26208e20288fb122902964a7859d09fa1f3c0208ebb0f263b02042c94f0d12021405286c5068e1af435d88dd117e2424411876d0f7a3af40838547126a21ec44e8dea9047029435d8347117e1a2446c858905c205944a786bd1212173404286c511ba248445e92490f2e1e846d840a5929e02942af8551010a1a24413882311b6445c4164827929e157c2a281370eda20d2411c94f014a157c2a886c30a62165c458882711d621e441188771895209e44d9117104d23ae031837f196e37bc40682d9041e18bc13348b19c9e445c42440a5810a1a244a788dd111202940e185cd038e211c475815b130224cc08386c31162234c0e78cf7a22a04ea052c08511ba1a244c088eb014a24cc2cb86c31162234c0e788ed995e36c2475c94f12a6151c3b6884691bb253c47583470d7623742ce88ec92530d0c195489d91ba0dfc44e48839f2a33dc77c40859106021475c49058f2e3b1a042c94f0a8a010447a8689018a02cc09b8793120a021402088f5080a24a2763c2f506c53b161ff8ec1880a2414494c65b1251248e2a2894e917f253c45f859d0b36248a75ec8490b3a20d275cc883129e010475c83470b5a3aee47a859d12053ae64418eb906a6211c4998547129d3ae64418933129e031406085c512ae41bc2958f9492af26042ce8932921322742ce88b291073ae444186bb018a0304480870b0a6224542e187cf080a23ee32d895e91073ae435f80c50182010444188fb0e1614c448485c30f9e101432d89569133164414d48839d72220c020889911f9241e02088fc91331b0c06280c10e1614c40c685c3020e1f3c202889905e63aec483912f1a993aee32d89589133226432d88a49107031406085310b861f3c43bc8070e16101443b865b11053ae64a78eb91d763b0476281611d793b161a98ebc9d83078475ec55110653aee4a7855f1d731aec4a7891f1d723aec2a988469d7707840ad4eb9804200540988db983c236e2001c00302713ade767861d1de53abe320862887170e2c0344eab90c20b024a9c521026e247c29d89528eb30dac3ac451f895e147a719c0971c652cee1b88b3a8edb164c3b64dff8c8237fa119c371046516fe37b85be8fbb160c3ee4e298b1238a22d3c1470b4d1fd61b687f48eb7111c01e806685db052428f843b21da146c00780030eb50b9617682e501993a9e2c585ea9d4708946a147e386de1f8a750d1031aee2dda20ac05308293a76076923c8ee71dcc3634de79bce36c2749cce30cae31526d2c07900ee3692747c07700fa129a1f3cb6907cd3a3634585349d17102c8814e8985960c742fa84149d0f462401a4e8586da07a43ae451189ea144273fc5970bc926861bd89a0963b06fc1cd4af195e22c723c0c4fd0a0244e20dbc781036e06ec0cc4e7d8b2636a40908dae9cf717dc10e831c8417082c1454e77816e23ba653c1b5227121760ce819901f621725fcc053026125560bb81110335113e2278955194d2d4e5a98bf89ba314141f14c998d863742210c421193139ce09081e30bca064c08182f898570dec615860a91ef1cf4020855111ed05fe2d787dd02fe17923eec5af0fb939c690881dc9cdf04843de4e6d851e0e92735c3fd09fe0a4a734c1b70dae07ba733c6e50339399608e80569cc7414c83286eb20d1179e2f3903b1e720a5c7fc4da5816202ec6d24e5780fa395a730c1dd242200d272fc4c30b892a261bb8a889c5305dc7144ddf816a377a72ec0552205035e02180d69cb706ec89c4e59813606640ce80791ca203ec90d8053006a395e1ed80329cab0c542fa83db0581394e07a81389ca300c401686db227245dc0648b15a1a200d2578cb150ab62bc23c4c7890615382605a8e088adb1e5c3f8856d06c538b608f815e9427284c1694d258d621eba5dac52d1a492d4e5da837716a5)))) (q (q (ReplayFast.packedGroup 6 0x9f4236866a913f125c6514895854216aa449c949138e37042b0855b13bd22465e4837b16fd22365768bab06ee2d22443cb4317d60ddc5d2487f90fe2bac1c18b6090ff0dfc1bd8ad290ef2bb41bf837b15a921ce41789b7137d20be41789ae90e33acc0a68f7690df2b6c5a9486595d20e0c5af484b829a054c0aa8f5082eb16240ba484381a228d241dc0dd08a213644498066906f003c213482f9342268a415c1c707bd20a61bd837f15a120961bf8ac690432c7c5c183771799203e5c68b2906ee2f5218cce0106311fae00d803108311ebe27d8d728e871fac8704679825a19e2005c95d0016219237ec24b04d5002e317800b044a0b2c20084b6801723fc005862f0c6a3a8c4b4467986e2164c6d4457d823e36a2297c229116d12de489865712e9110603b807b14f50e2e20287d70fbd0de62c8840b1d1d0d7620287408573162c3d94277995e073a0f8c07d00ee12920a2c6e30dca3692005c00b0c5e25ec39d895c81771a2c34a862280172c1c005897a80db3f6c0a48f90802f05147b2400b80160d6400b400b801601b454b80bd017601e41ce81f1117623c444a83831f7907c63178379001618bc05e8029049e09a4107806d11a225fc4058886801701b43178a97001602fc05d807d00f2357425b86e30de605cc16f88e900f2251c468897f12a2166c1bd8fc280db18bc54b801706b201b440188f1117602f405d839b017e225413c83830d7607c42e388df125a2382036c0bd017618bc00b8a9706b20e6c05f806d04ee21c41bd82790d7607c42e3887d125a21fa13bc06d0c5e005c40180bd017618bc54b8359073602fc03e807b005209e435c86bb03e2093c33c85c704d609a416c820f04ee3cd4762899d0dfa423c2b788a084ef2324453837b0df901b600b83590c5e2a5c05e80bb0736200c46b805b00fa01dc036807b116a0ddc82b90551f2240f479f8441096a0f640d480f901a200dc1c5827710ed005e3178a97017a02ec03b8027002e01e415c874303261b9408381311aba0e545628f390a5e0d742be88b5111a212c49b88d705ee0ddc09d86b7026628ba2bec57d1056224446088c506fe3cea2bec57d104a20ec41488370276168c49d87848afb0dec2be886f1142227c30985a302923e722bec37b0afa21fc79d887c8afb1ac409d86130f0a05243c687ae86bb21cc4178895117623c417a813b0afa2b1435883831e720c94297813311bd0ae63178a970d36002c05f80bd017602c401481ef12421bcc2c78d5d125e0bec34486a30d7207c412785c70bc20ae41ae880f085d184e17a8de686bb005c01381311c1a0dcc1ae88210cb2210a1aec0bd017e19e403e807b0c262334456897712c623941bb835c925f02f405d839c90071af440144b7817a02ec1cd435d8c32186c65f814b1f350ae605f80bd00f601e435c86bb0cf20ae48159007203e40e47dc835d0c2e232215cc0bd017e19e415c896f127a168c49742b980fa01dc036807b00f23cd476284b7127e3cdc8178fbb1f1a408c06882b9029a2ed249fc0790c2e194c7db856f127d2c1e7658b069e7b28dc2008e8e9e6b3cd430c861720093cd679e90409d973b2c3178f35068225ea79ec61b20113c7630d8f1c9e6b257405e80b100ee01ec17882250e1935b63178d6c9d9725743178ecb0be61dec4324ecb9d9625a2583c95d160e2192765c0bd017e19e4014824f1e6a186c7654f3b8266168c7ce4b0780ee01ec58345738d1615ca0f8c07d00f21a240f8858305a53b5635e862f10053b2e05e80bf0cee3b2a4cec35d13393b2e05e8029049e01f476a807b1d963b7430b89629d973b2c3298edc9e7302fc05d85c31242171a54bc07700f621941b58a969e6b3c7430c8ed29e63088459d48618b22102c430879c92cf0aa415589199232259a797c4790b620b4242dc41110b5382e2fb821d0f3932fe1bd8e0b1b61027e8d1809e8d0318b4325430b8d0219f465f41f98c6228620f9c1f303f20c2a796c6ab246a3562795d18b0f950b5e16b88229beb12640748df49e4707a42f24f158b9213ba3d4d18b0f513c46158819a8eb703743ad4f0b891e18823b9c6ab0ee5180e3018dee8b6b16d42984eed8aa215645044eeb8ab22862774c34302bd372e637863118e5280e33e86830a690d9e6e58a03141909d617a827506cd3b9e80c8f970642416a6a9c37721660e941378d528e8f1a7c1b987468da7006c3694d39809634e2772c1070f553b8e2c8840b05350f9e1f380329abb1af46ae4ee181ba03647ec423f80b6036c157823e9dbf13ec76cc6c30a69043e07a81a3021d23762c988dc9daf2c541ed80349d3b2bcc2c58dfd80a60a6a1b0c38305ee0d82265c4cb23c11ce619c873897df01ec1678e9c96c71afc1228dfd00652bb65f78b6307062bb2002c4bd00093b46167828a9d9b164415b4caf995e2dba471cbd311c6327a764cec52062427430e90ac9d8b3b14813861720653b1630d8619213d3b0601d806699fb055467e4e9782aa052c74b413981f204e275dc0f902dd3ae61b681989763131c2ba8bb085bb0a4415782dc9c9f182402a4df5898213b26f5c03700cd345605a80c909d9342e29589c2994713046cd4b6b80322daa1b1c2f706c52dae017841687bb00c4017830707b92bde26184ec94e7125c27649b98d7a0d1468549958de617aa37dc0e10df5) (q (ReplayFast.packedGroup 6 0x18bc5d241e583ca38aa4afc0531b91219e433895e94e329c432f8c4e96f7049c1a5815e8d0309543404aab96e213445bd47d98c86101417d86e30fb12a9635d8b8c83f717dc0fd831c907b01e441e4aa395462a945554df3999630bc6334c998b123262004c0090069326689c819292ef0dcc155496192c219544bb43e78d8614d469f868f0d2e0f9a36cd0b505250f9e64c83e6835f06bc36c4deb8a5214ac8424de78a1e011c1f84c47a4160a9a26cc50b09b12c165828505188d14260f1858f12c513662848032896712cc26c4ddf9fe23fbc30e8fd28bc317ac0dc85e09abb19146ae4c9d993a2eea6e6c5610a9227c264ecc3718722a746298b7098f342dc6658c9d0a7631e200bc0171ddd296e29f8a5a8993132418b45d580f61752674c529027100160688004956f02d406484f0954b2adc2d18aa4982f166c2cc8c168e231a7c38845338a0614ca039c073055e47ea613c0ef09e127362908dab184e151c4e649df93be33a24d8c68b1361371634b84ff0a0238043b74c159b5627cc60a855d191d370629385291f3536ee04b8c208fcb05943f24d898d5a166c3784adb95b60e9a5b9c82516e5360e1bd877897332e6463a47e58fca0e9a5b3cb672222070c3c285e5217238526b9ce83029a3d5a6a3c14b1ce91de61d387790ffd345e32b8a9e9a1f2eb44a4c65716f5025604a84031291085e10b82230065341e27d87de9523070c73f4a8186fe0dec5404a8995122a42541ca8b24922a0a1b1c37706c522464488c7099ef19143bd4ce3968219545a54ccf942232f632a8a1c995f0214687488799ee349a405c20f1015120e157848290ff21fc44348819102326a600cd17196904962278cbc822b045409280328f5f0684600430b8d3e1eba16ec6410615035606a82dc847f01cc11f473583721cd257cc02d15f1328e33c8e7c82ff163c0bf4b498dee2d2233ec58d0cf91c1e257870692bb1afc4ae412f86de04ba644c0ef0e59160e2c18f2e98ef0d3c7984c5f81b63b8262cc0d11bd506c60a381b0905b149c41644218d8a1082622c4fb1d391cee322873a987f1a1434686290625169e1b88dba81eb03d42d34305860a0cc257cc01915f130ee3708e58948b163c739417f8dca05fa210c6a5084127064e08a4488e316342384c1f8606360a60ccc0d183e167460c4c0380a24482600c0d3039904e60d4813894e7130453942cd83760b325f5c57521d10b3e16787688c9f052c3274bd58d1214725e4cbc9087e10e421a8f0c97932f2422584431e2d2f2684984511e1110a6214906c978b162c37985e0977b04ac08c838495cb1bd45724323890e0c8a5dac36d05de07941e84baba1ae130c05a85c4974b19844274b8d8c8a37ca5c4c6f304e51fb637b858f06da1fb43cd49758c8e25d25c1c58f22152dfe20087e78c8e1f9a5b0c64715892d7e3ce86931dc52d4e2708d129693163c7914b4386b20df2162c21b05892cee1b582e91a8d277e66e866319c501b60368eee93b73f8c7cc81491df916ee2c3847b07f6129a0bac5bb02e9270e2fd828a938327042a489da938327042a68559180127064e0853f13851bfe37f8dcd1806277c2a58c58960f03ac0f74aed8db631da193c133064d2bae322834095d33f3c7c281491d9d2b961b4834d04fe1a2c1394adba2320c8a474c8e90c4909c61bd827095ab1e040c943ed9fe63ff41908f8087d30fb460383e918752b4e37b86e895a30bbc1e842ed895e0bb2563c1a3039907160a481c4958b10041654a7b8c621a9c91b4947898e251a530c0531a32106251ac02d006229b43c88418890b15943e5848523161d8421380ab01420732517c4bb0b9a149c2138f2b0ac9279e1bb83831779202607b8808938f06640258196937f090c72540ff81fe341a4dbc343136d0c661a7858b024e0be434b84ff0a020c623dfc777045e0b0228ac22f0dce14543df831a936f1afc125833113631a5c29a49af959a2b924d1c44f199d0f3e1e789a30c6e18d466849a39c2e335a4d0c5b302e92676320826c8cfb19f43428b8692ff0d3c59d42c58eee0b124bdc65b0caa31124bacea11aee1ddc5bb8dc492df356488a8d0092d30dbc642831a92c70dcc0cb495d8bf2188a3dcc36f0f711ce61b782210e71251e1ed8e30835f06bc4a385590abe31624a8c4c109321cc2461c07d098e230a4a3c1af128e323a4a4c4e121b9251e0d7855318bd24fe2cd8c8c927b166464f493b994a37c465d46d98db2282c4f3853b13e524de49b8f5502a63a6249bc14d028e3a0236cc6d91bf6277a36cc5510db10cbe3448697065d1e6e37b836d0f3524be07790d690e333f443848c789f63b8a28ac3fd08221454463439ba49e0e6a496c3ff1d991e663438798922730fc32d8c888edf0dc43b748ff8cb22982478c3250a52447a116c1bf0b8904be116812f063523a634a86870659239611288b690e7126c6c4482f905e21cc1bf8383136123861b683cc91bf1b8c733473789321f2400e8d5089af038439b433786d20cda1e7c3cf09ae30da46bc5450aa22f12450c03d088e2282468c8c9170e13c2466c767003d07460d281d0919313b42c684f083a30e8c0e848c58ad638c2460ce31062e161c17048ad834e22b2383c4330e0d22ee104828a916b125c6ef48ad89622e22453c4390076228606e806888db038c26c427d8576) (ReplayFast.packedGroup 6 0x10404d813d0e7a1a7c2c98ad317e904f600880c5016611cc2784137808204dc008836906921bdc1e8809b0d42433a09bc30d00220d24020813717ea115c3ca413780220d240318265045204dc4338347129d0106020818d00220d244204041831a25e40208011129e118409e8b7b0abe211209ec64700220d2409b894f0aa204f21a3c55112390c360088063069209aa0c6c88512f201040c6801100c622bc19e826b04ca191c320820f12b2233c4b282f514f506364bc804108c2191c22d86ab031a1ff489582f3068e0ffc186871308390c36179801100c60054011823504ca0d4c1868d5b10b2156440f43478d5606343fe912b1c4a164c418834712b120c634f860d8022026c5c386ec868f356c32d8852861b246c186883e831b1b1c317846080830d1c020858b0022021637b910a80db01b42b08549106901b65d28830808300444a7804112020d4c2af894c80830d1c031860d10a2063427d8041010a14e41358265121203040598025002a008c67a85930566393c3048417012e3c44723404180220da414081370452010403648518c1a0d1c0088025002a057c02f893706d20a0414388310d2e08a45e482f90b22105a306c901068e1834020818d129e157c418460d868e04b402f4347920218341a3484188e60042306c9010e7a00442398901129e18342a888f28c1b0044480873d108221441b48bc907ca18344d8827e90a31cf40088021002a04c4426c1e102c11cf6008873d06a615644a6484182be018c49b883104d609943068bc888e71bdc1b69206831b11cc0c6476f825a1dbc34b82f8826f004403182e9026d20ce46a88350a7e20ca3ddc5850f75189e758814d1ee907be45f8689085d0656452865d109901b647c865d10a10046020801100da23f4320896480db01b406180630c4e031433a406d92ca0046420806d0022225a036c34500d9004644d80111082030c30a80c50cee01b40ca835110f106560ca80c10166018c6ef81ef124222744478f8b0c3a3ec2447c0c301820e740a6852b111e3c1a44ec0631e3605344554879818603041ce8615018a19dc473897d110a22bc35682f306fe2b6c30c8878913700440618615018a19dc0318897029622ac0aa8ea50c363a5244bc195108921064208978911732bc02f4011908200444bc4889a122408c43cc61b2111210642081950082211447e89590c8e117c202884f8ab22472423c3771cda42ca420c5fd0cf5064e0cb896d032506560368343032a241a2e9cdeb1f3915fe56a876c832b065448e8121222e056c49881e3129e15fc2a28978832b22bc031819505b2210435588470ba6099c31786c70ffa44ac427441d86e61072427c551129e078c0ad810722222212423c06d069e083c44288e7108222bc6ac87850a7e42e449885310b2e073c4be484180da0d644bc46ed810a017c6818530832b1bb40ca48078c82117a376c06d06b214fc4bc41958dda06542bf88af11ce14c42cb8cb7130106560ca806c8ddb22bc49886ab11ce031406180630a6234fc2cb88070b5e078c0ad8107023e2104363862f08c2117c37684e10b8219dc4238ec9121e250c2348970908f239c65b896a90831ff43fd912b217244440e7888a900f15444a7478b80c6118413384e1044a388a04ec09d00cd174e1a7806c8aff0d640364473824e32ba09ec8590cba246a09bc22104c901b62bf884500da21044a78807120604f44208903129e01b4403813700c614c40b0815f0b2e070c083811f10f2021429a8bd511361aac1799111245a1e2c317847308c2133c2e9406d900e01b4481891e900f01b44278807111215fc7168846909f15fc4278844911f227449a484f8aa221044a748078afe201c083884e90db069c0e6484f82be2112403c57f100e213c2a8894f108214fc41a484f900e01b42bf850d1266211c0b081e312a5201e036857f12f214c42cb8d3f061214342a8894f100e21060f18160900f018c0108015026221247b38f63171a210430e861b109d15fe2bf806d11ce201c4448981126e33f4083861311a5201e43880c30182201c18f839d0386239c0318897029a3bbc1908ece900f24dc08381c311ce15fc634886d1166184c447457f90e21a840a0806d0136030405981ef06e2163c47588070afe24ca403c06d100e23ac2a0891e91d70304059814103de163c1b886a1013623ac2bfc57f0a6123ae40388d58ab2153448b489794423e441bf88d4900f04b449b4795825a0dc41598697050d04de473806d12020104031889706562f541ba88eb129623dc76f88f50d52248c0e18063085e041c0938807074e1e843d1912b0f2a0c3c09b86c691ef252c03688eb11ee24024a5c06d112e24044a6894b0082153476f88f4974b153447a49038242057a44bc89711d70584438894c912f01b44808041112e239c0e188eb129a24dc0838ba5025a201c888912b0f42240c1d34ba5929a252e2ac873c91d7070c020889700da24040af88eb11ef078c47b48eb820e01b448086ab11ce018c093880705e648b44a5862f11d524260ac8cfb1299240e1bf8902868f0d1c2aa8549122d0d1e47a853f11e501b60368cd500230104008406d920e192447380c3018202cc031839d06fa24544a7834712122e9475e81ef038e2ba403683211eed2e96716837d122a017a237c5ed08dd2e3603186ed1a76))) (q (ReplayFast.packedGroup 6 0x27c47108c9f17a62e2c47182f5197e30ac37781510bfe20442b688868cf719ec40f86a90a9a267a354c1630c6e1aa4387c54d13951aa6354800b1bfe296c2a68833060a27fc33084f90e1e364c512470f902226d437ed12b05ea182c2ff87f08cf720d40f5457f8cb643f20f5c1630c6207ac6628545192d07ae0b1863703d619ea1cdc39b16290cfe62e855913e10c162c9824b0d82002c317862505e31a4c25a82f883d707ac163c2c7191a153450442c78abe15144f842698caa326a0f5c33f0d8a0d0c31786fd04960b1c134870f0d820c140058dff042e435417880b518f204842bf41db8c5e0d0c0b081eb03b620c4123832b19ce09aa418c00b0c5e026c230416382c620c43628845079e3024508855918de1c2c256484582c620fe3178d3f1ad10b260428115085d0b1e36082c7059223a20b1cc93106220fc0f1834302c6048429f8c6e908320cc1fa87ce907f153450848338d3e1b6c27e8833183e20f6095821e8b070cf424e447d8b620b442c185bf08fa354241ac34303c6092c005862f02c6047408883851b8d20c64188cc0903f1b0417e8339103d20ce34f86db09fa307c159840707fe0fd457c8032906320c42af8a10906315442a28c6f222e324a19fc24b0d820cfc4188695066120c63178d68903f092c19843b38a0a0eca0f6c1ed15a11fd61a9849c8ee30d4c3b84143a2222af2087c143021d1fb660c859b0b46303a3dfc3730f23025c2ca8198814b04cc05241938cf2064a3c5c2e904c9183630680970dd91dde37b81e911c11dc637b8b2e8697078408f834b02c512760f48add093a2d220acc11f03c605623a0c74115be1d044f38b548e832dcc1bb882516051cf604282f885d70b8c17580b28e273bbc4218f3e8ddb164c3de82f90a020096012819a8c1b164c3de82f9056e140427f84170c1a013c01246d9a2723ae2273cd592222083c08384e68cf730942a28c128c1b257c20b44e78fe6310c20e406386e6018a0c9c593025a139c17c41038b2629143b6812103c636cc2f585e5009e127c08181928023004436c45d5802217522d3c01110790f9e00883e689b3004426c457380222c1228ac0111805139e0088dc4842f004410b41158022045225ac01117790b3600882cc893b00443f6431980220c6222ec0110a290fb60088968878b00443df43c18022230a1dfc011146903fe00880fe870b00441c243b38022380a1d7c01123890eae00888d8871300443bb4375802234e21a3c01111b90cde0088b62866700445f742e580220b92190c01110f50c360088904858b00444ba42bd8022169a142c0111cad087e0088e4c838b0044642419580222da20c6c0111a21053e0088790827b00445bb413580222e12066c011119503160088332818700443b840ad802202b2060c011043d02ce00880cc813700442734033802200ca042c011216901b610788b880c7025c154405f874a09bc16c8b7880b315bc60640558022384a020c9cd182900ee00882c4804b329c0ce402387f22262010c011025236d200ac02d194d004648380150b5a004200ac023002a0154012805908361654008806d004200ec09883491aaa010404d813d077a21c202cc011002a01b402a8021007604c41a4890700c608a43238268807700441b6804105d203040598021002a016401d80991932067201dc05f00760044020809b0b2a0f0202fc05900da33ec4224059802207a4020803b0046241c06280590c8e10041c4846080b30044020802300aa026c0128015083616541de403b8d3a19ea011c055120e00441b6804100da0e8404d806300420054011834904c60efc1d7833d04ba04c422e805f133616541658295018612641e08059010a0c846d18cf91b7e00ec0e240858022010401183bf075e0054036805500420d24098890704c6117402f899b06da0a5424c859501360f0402c83a11b5a353c1d58d0480b3018c02c8d791abe35046ba8cef1ade01d425a80d90072053c0d28a69057a359202fc9070082008c131845d002a01b402a802100220d2409882e9016613841864023920e010402f8085027a008c12f845e8187010400882e90329008e008836d00820ba41d080c300c6008c1408f811fe63b0c14281491fee3f2c1d9817b1ffa0fb409a8fb2810b004402f820f027a0db414086a10082026c43883b3078a1fd202fc01500da01540108131126e211202ac90700220db404d869f0b2601543a080850f2a017c22d90cd1691021602a89070082098c22f40558b261a7c008804101360f0448383ff080a164c020801105d2018c00a802300aa08d41348457010a222a02ac04100220ba400a80b30132164c1b68063025a0cdc14087a5033a097c2b983b3115e25e4020825f00c601547734005857e001209ec06d108904de1ea83ee80db36e4008405580aa18c44b2405584522562020c13d00820044031835304d5010609e806d026e01040c680b300be280c22f806304ce031427780230802127402a418d802202cc010801509c20634098878b061b0264742418d88be018c13380230d3e10142c580558c1a0152036c13d026e0104008809b00c609ac480873d0d3e01b46578d610a6104f60088db90c5e04dc0208979027a115c3768011018a030437b81e9169223842cb8375101a063441987cf0b8d0636683884f109104f64bc801106da) (q (ReplayFast.packedGroup 6 0x391a427c8e5044a213a475cee522210c061808d01158523a632c8a4091cf0bdc54545078caa2bea15ec5dd0a0d08ce3238229158904f611486470bba04f411982bc91c7128425648e1844a20f62c982c11d562ac42fa883c909f0a8c1b7c23d04c904be32a89a882370dbc08d83c505821a5409748458c8e213a09ec647027919e633c8844896719046b441e586d60792071c0e309650efe01483be8e13038438442ed81b20bb231dc63b1a951e6637b8b82818319e406046438c861e6239ac0ed0e69237636f8c3a903f17d440f487b8d5e23c243cc35902b916a60d685a881eb00e407a43bf80360efa404c1531011135e0d384d686eb01dc1ba4709895e1c2222ec5dd08b90f162ee83c48da3482c132408f811e1b42171c2ab05c60aa241ac063083a0b8e171828a8837014c20d47ef8aaa15844f4467f8d8a20d21a7c5550ac2279202ac34f038a01522f7c477155114e611282e904d9100e0f4858f1d0a03ec75c438b8242164c4b14249849248ac29c430d9c0a2812134cd3f155107e613481f907160c342568de5216e100c46e85511b950c361c581f9106609a41868b7f08c720742a88d94861b0e2c419857280ab0c34016805484d3058c134887919c509a61c581f90c5e09a42f7867f09c2118c6f685af128e391c6c3467f895a17be134862f0716213c5ce8d3f0ef50f1e32b8bc084d307e40f1826902b704840ad426990f219fc0b18e1f0fde09a463a8bcb18ba2a846378c7b0bde0bcc1e3426991aa14fc134487983f20e2c005818502220b123f7c7f503f119fe0fc811f16e907e63f788790cfe0b1c69b88dd0abe07e243cc67f071618bc47087ef871619fc2c984051b2119fe33f85230cfe156466741bf837e1fba33fc879071618bc4278b990ab221ea180c67f157904f634a82ff060204f46e948e1895a13841ff845883f307e45084525963615644d645238d6631d21e3c37f0a4a14a429183c68a4b23ec29288b0867f296c19f4573973215442b948dd998218c466248d9964615344d448d7964e15344d6477186d60ba43b84573989a195c66344038d7e002c317845f048a100c2b948d598de14fc64948d3880a1f9a467cc410cae326a446cf91029a3bba43bc877111921161a4884490cf31c42ac8a14908b04b41b88795050e101c1fa81c482532f0c1bb8b7c804304a4113821900411dbe59e8551163d04a61b88745050204a40e2402186e200840e282868c6b0d4c4ce4507857a0c7434a823287171dbc31788cf071634b443382250a0e0b2a1c5c76f0c6a18dc66888cf0c5e211411282cb08160e2a467c76f0c5e219c46a8d2d119e089446982d905d230cc5dd8c391566363a469c37311a523563b786350aaa31ca469c41d05560244744486790ce211631a876f1089233e0b18afe8edf233c472876e913b195c57a476f913a34b2060c593025a39ac3b782f90a02030232fc65f1486195c523465f8cb2197c5fd489d913a18dc46785490ac2239464991171421233e5ce862f113a361c2f98e8a919708a44bf489d913a2394465881c873f49fc1cf48cb8aaa219a461c7850f1a440244ec8c3113a34b2461c6371a5922ce332842c913b1554637488b8ac215544f0485987fa087a424c3730ee917fe68b8abc8a0f102c44e838b9736336a164c5071db1058e42481630bfe0b2442c862f02820e2c16348498bfe058c424840b1116227631a889c90932164424489d913a30ca445c2c91116158461842c98bfe058c3178b5d059122963ef82cb09fe214628088508593222c42c88a511160c4c2ff816300160d0c45986351866304c61c8663109210441fe854520e6309430d901b04860b22424c8b30c6a304c2ff816300162124115821b010a15143ef8c249167222c2ff816319b622cc2058b9a9167222c0b18849044a2112457c59306b9229650c86351395226e32c8a2a911f163c44d45ff911621640b1862f111e17fc6398635180e213c5cc45ff82c618bc2ff86350a7e304c64d884f1725227632b8bfc91371bdc882489789b20b42447c859216d222e6b68162910f0cf41748472910b287432c899290f7275c32b8a1c90f33bb4633855f13c921660b1869d00162164115821b07cd219e6198659149121660b1862f10a734fc18e48518456086c019484f8802138422c48498c5e0b2a422ccdb0cb229d2420c0b7019613ba41fcce50cae315a41ac55b1be50036006803490671014625483191ae2f3c29f8bc68faf102c3eb8ee2903f0fec881414f85960fec0a747f187ea087a37ec65b13a91aa600c80988cf7271c04c8eb882eb140c0ba45c583aa0f2a2bfcd85184515b6027819c801b003473841158b220c6417c829b07f2045218cc59109fe021408a840d056d0c162e281bd05a50bc62c982f083d737f417c41db988a105c68341638d8a058c0f58305079e0c6431886c50ada18c40ed8eea86330c140b181eb0d8a0f3c31886c5063215b6639870b0afd0c66318855119890c1641f81eb83d6160c0b183050c62325c18c854d14310c660b183050c622fb436283cf03d6002c33d8c73063238745d48631192e388436286a9196213e437e88110ada337a354c7d10afd19ee18281630c6217fe29f8c968adb168c6934305860a0cf424e81ea860b07ac0b18637001619ec609881f106a2a9c4f8855918ba210418286611906) (ReplayFast.packedGroup 6 0xd8e2688c548637323466685a312750c666f8893d12750c0649584331de10b6e06591f2852b03b4277427b84f63044602853b184509ee13d88750a7a322a13dc73318c908be83b8ef7089a418a10ac71117390716324837c82ff1ae41a8827a828730bc33f8c06827b1b6c2c48774825f191c20288a4824726443e48e090bd1047e2b0854913dd046e27e835d07b60b4a089c41d00c60b0c45d405580aa2d2c02a8a3106e6047c089812f024601540a081e30b1e28a408d87f3012e044408e819916a60e2404b8489051a206c1fd80331cf60874031841d0ff2098c58d855515be2c0c4128712822704f40918113023601543628b7f15e104f602a8a308227048c02a86550225048e02a811f146204bc18c811a823f0154671411b80aa2e8a089c6b5162d015602a85250225015602a8abd03f2044c2fe8bf1175a1aac36387fd2256356440284750f2e211c08d41138226361a08dc6ab0d8e201423a87fd0f2e3cb4179922d008a0ddc85984830749044e02a86ab025e07e41b981130d8e1ff48958797023e046c2ca80970246066a08dc1130d5607e436387fd0f2e04bc08d80552256047c284812382ca0d8c5d6411b80aa331c097811b0aa2445c5cc411f820e047c0a1411b80aa233c2a28cc682272fc402ac12f045e232c09e811b025e078c02a86ab022607e436387fd0f2e44ac2908141024605fc0e287dd0eba0594083836322222a3a091c5c90d5607e4363880508ea1fec3c690b90ffa44ac09186591b32218c515837f1c221de46808d250cce169410a911082471aac363880508ea1fec85c8a6b128a32ec4a0837f1c221de468081cf0cce0b6c091411b823604f411788c700aa20742a88d8c845f361c02ac22f06e6046c09780550226046c09e822f118e1aac0fc86c7100a11d43fe912b09ce0c045a68aa10aaa2a72117c11b022604bc63b81f90d561b1c40284750ffa44ac27386708247069c459411391d204bc08d829506e61b5402ac5dd045e048c08983c507f60152117c22f06360fb434a8dc287db08bc2ee831b07da1a54434429591d204bc08d81f908ba025c2ca837303c606640b28295020e1aac36387fd0f2e239c9168a831531117609e811b0daa231c5e5855117c50f1e27d8898838b1d3c2d787371bd9046e35583c703f21b1c40284750ff642e408d85c9025e050432b8c5706fe34040e78e110ef2199c332890d1222037c283411b973a04bc0e28573023612020e2c5730cae31340fc86ab0d8e1ff4895813d0cae156c2568bfd0f6e041c8888d16824f195446a411b824e046a09ec13d025e232c097813d18ee361a09ec12f08ba04f427c81c5154214fc55344f9827a345a0c2c8cf0a922ff209ec6ab03f21b1c3fe912b2222041c796820f08ba04bc09e818516be1b145b08704827b13e409e455f98ba152460344f9973a07e435586c70ffa1e5c796820f100a11d41b98d5312910c0635581f90d8e1fec85c8300871f13e41c7445d9b0e19c409e81f90d561b1c3fe912b100a11d4273848086330de470583191dc507161bc840b1dc62ac418c411b88ba1774117811b0f7239ac20881c4827b04bc36a88cb027a04bc0fc855f0d56061436381070ffa44ac888853f1529157e5e5815b83c6056a09ec13d10611496465812e827b1aac09781f9176e04f4577435d89fa2c041dd413d9cde1f4c32a8de510662efc5f08bd10ae22f62097c12f027a26ac2a685610ab2157c5928afd16322cdc385858b161a0d7432d8b3e8a0f069c328413d825e28742ac812f18ea04f409786ab03f213ec2c9819305f22af40838d62827b15642a6812f0d5607e43628c5b0d8e1ff4895819306b62af48888107126d04be09e8525027a141c097863b118e195c4d2463b827a235a097c13d025e141e09e85250abe158409e850711ae231c31d858b06ba227231dc8c70cae2c22283c561027a18ec283870b0caa35c231dc65511b104f643e86b3027a1aac0fc87b30d8e1fec85c87d50ee619644c289971a021984331863b131d1dce09e887d0ee51f56359813d0d8a19643ea47b38f6621f6359813d0d5607e42ac887d0d8e1fec85c88f711c6196447d48f78ab223da47dc98514ba340433186610c76295247bc54d0cb2293a471c13d0d661564529487d8ab21acc09e8a3c8d6704f435988848f6704f432c89828ee7196432a898c8d6704f42a685610abe1acc3b9858b0f66231c1ae865e8f6704f42a6865914c51dce47f88c714951ace0c988e2864b0d3c4e5413d864a064c359877313ca04f42aa89ca8ee7333c359c325032615842ac86b3027a301a359c3250ab2064c3594325864a267c0fc88f7064a1aac36387fd2256201423a84e7172d0c9647b83250ab22a842ac86ab03f21b1c40284750ffa44ac2738b98864b15842a686ab03f223dc36387fb0f1a1ff4895859311c61ecc43e87410ee605440a59111064a0bdc546487d8b260ae41ae88f9020e444443e48f9880a0ae43ef812b0d260d1c475c21d05811ece2af85610a9a1ecc54d88eb181d1ece1ae87b31af62662471c1f90b2623e42b088e31a5923e62af86ab0d8e1ff489588f90f56041c888892691f3157c2a68d4891ef26f435581f90ab2239c47b8a9316b22f3491686c70706051c51f48f78ac21b544698bba91cf0bcc47348f590c21e74479c12b02320e22478c239050a))))) (q (q (q (ReplayFast.packedGroup 6 0x2afc0ca8647058a0c7473d869305c6041416481ae820b0d0c088810502fa0572063c07708060d8436286f9018e164c1898b9d06e61d1c09e8abf1caa1a343488035107a0f8c380924f050219b421740c780ee050a061c0911cc901de063822906c2031c03b8edf075901de18981e31066445c73781210eda0bf42808db3062a10440c280770246030c1c541858b1e2b5446f8d150bc1031e0638185067e191c429418598120d82063c3250309030e89c80c71a2a06f406144a3823a15b2192c361173a0c9469f82c114da0dcc34e8a2905c602441f3444d889a17aa0c2c1850cae233c2a48c3288f734a42bf446989fa1eec0bd833681671a4c47982b2813702cc22e809b0b7e16c42344441973214fc46744038882100a23bca4b0ab6197a234ce5b07e71aa41f9445d83d2163c1b6867a88830ba45ce442f8486369a201c36106da2e74151833d0da10fce0f4858f08061b621f6c37305d2213a1b0c36117462d2a1b0c1f9173a015459d826f0d561b1c3fe87971a1e0d8441f43e390b621621e8c2e90e010eb66e6870f1825027e04f871e86e317543a0842310ed0d3e2a88504818717a426680c2864b0c941a78559180d0d463f78c0b0ab2273a1a4c54d193d0ce605a8dd68117022c6704311822e02fc2a88c6e85ff128c23c80b285fb162c73542bd8b2a36ea143c59509b211ec3b28e2f1c82060472f890a8503348471a819884531014394401784521ce400b427f8952272a114cd870452005c19c82fd0e8909b66908b1d05c109a62af853f0aaa304a05fc0bf0cba154452c424987a220a4432422199522f5a00bc349044208a400b835100aa162415e8263083a3a4a119cc3517fe11a460e422782960e9a110c34900aa005c1a888a28433196c4ec4193832605540a58e9a83273ad40a68f7882ff268405941598cba29620a4c1491f3d005e1b88016822f330405fc65d14dd02f65a7842e81772bdc2f2402b80560e0c1bf8b5680572b241bd8ae0804334f42534017802e1cec01087e31b0d008601080170d2238f200bc01706260d2402a83970a6d005e1a48021017e015400b8287025a00ac1208986802f00840ac80bb050208a401080bf002d02ee05e80bb004202fc17f8311069201543aa826d0e5a088474940bf8de605fa05ec02102b218fc31e80bd002f0d2402a886f072e005c3a840bd8c8218fc015812d138100ae4d88745050e08641138117017a00ac87586bf04d100ae0158248817b26c414381170e8a089c29786bf0042175c1a48641032602f405f85d70a6a1a4c33a868083270e5c1d6805510de028a060c0cb1a6900861a480c1004209fc2ca8440818300c42d282210182207c6c340c18b4a00c411080c10466361a060c5a5006208840c9845d01810d3663d8a1f18e908861108834832716940c9834d07da0fcc2c683e287db064c1a6895d0a5e0d2402a84771a5a02ec12083ec88ef17e42be434d8692169402a863f10de14bc3208d2d0df20e5c1a683db006a32021a6c6410c7e17e43ca834d1ba21c121a6c6410b2a11dc1a645dd8c32185c80e43e38bf20f8c31140c18c96030446588928b4b169439d84ac8b4b0d2402a8e928b1b0f6c403457d8c7e2b9a220c4410b1909fe2be8da4832709fc1a483970b4a00d40c986f9190116960c9834900fa008402a83130bba18fc35c85a48bbb0d241cb886f0df2028c64043d197422f941bb8b3c8327064c13fcd8b0625064e2ee819304fe17bc3f1427f87a2064c13f85ef8d2e1a2c29a81ae8bbb31dc46583c88bab175440743238d621bbc19188128bab26bc1c18acd16b5112622485d5213610e484b45d5888610d485145af90422b8c1bd837f159516962fc85ee8b1b217c42a43b38766264a2c4c05514f914962928a228ae7275c32d8a108ae3163440a453790de277c82e45258c6e2842223c65b161d080e6ce820304d50d2e4ef907a86930d2c22383490d4243fc348888e8a131a543458eae868319241a045058ab2283225cc187094d113e25c853086930d24223c2210452361a19bca1305c1092607f83370d7e09244ae443398aa196c66b43d184520f26538865b0cba2932092c44f134604942cc8ca08693062c33c8349168a1a2c59981af069226c45a243b38cba28420c5cb6507660d240c580210fc6141474643b39b0e062c4d8913c875b1a8432583b30041005e00b8f90873f1b7c36d80351dae0e7a1b4c9df20f90b5635f83850c5907763bb81dd05aa48321b2c56f1e3d059e29b8166869b0d342198437088e420a1a6d0811dfe10ec83f418b8a121bd41a682730d0a0d94572825f07a20da4345828703161a841d683c88a130d241a5849d008111de55b84e9005e11ec6fa8477227233ca283c5930b2a104a106c20d0baa18b2273ca110a9a324a219cf0108663c0a254c4e714110106254804089f322641bc808487130e2461944e789a2275a254cdab07d90f8e34483e2890705347c2448189023b4c30b8edc87a30da41a686f507a1106602984188903186478e445d8e76361a1cfc4a90e610b5616a839e88a71fb460c8c171851113626185e4888b34cc77d442984a618a2117c22f0852114c2228ef088533bec223906683db1bdc0f6430188520c046988ef687db0fb42ae854313e50fb6505854b191d0c6e20584e886330c6418d43c58b3a41ba1c4cab31871) (q (ReplayFast.packedGroup 6 0x2eec4158c24846b1aec29a4231842a30e457f8017153a0d644e5813306aa2eec6928717102e0e24680422b8be618e435c8428842b1ae431c8aff05f61ae400b8a9d18721bd43798989177630941078def0b2e16742cd8c130a66306a101ce1b184a164c6968c391aba1bd45dd81c70403184c10081070f56304a100c8ed04e107ae00b8a9c835f0dec3188d8318a6197485d880d0e2a037c0d382bb1aad0676118821d0065040634c820102020eaa0a6cef51df215bc754414b8296053475f4005a01a3bbc82a8f3f000a41720bfc1fd002e08d2026c04d12da43320a9c76d0d1209e2044d17b231614b425d8837011104fe71c8bdb11de19da097c84b025e051c0a88e90825f212c6a38e78823b28344d3837f1375046e6e085d281b717344f640d59c7215ea063cd7302a6051c74d409b833a0fdc0cd40419c722e3a008c0111b160102008c09b01aa010404d8011077a1af41b086ff0d7a09cc371830305360adc08c80db018e449c19540db89d2206422940d580821af41de82730dc60be437f409b8136010440186ff0022091c12580db04b2095408e837309d2090c2c9812b010a035413682ab030e0604189811b06020e2477e904920ba3f8c4ed9069007a1d4a06ac0db04b2095408e80d510e20dcc0c382aa823b1bfc3de85bd01aa0c6467840db8082200c12c82550839026e04d86fe81ab16f4274827f06ce41d204dc3c9048601a62c882b680230cf408e801117aa05fc0348887013501de5b0807681370cf404d4069825e10143c34011823a00440bf8069067a2bac2534069867a191c29c84310496090c2fe83a10a1a101410181af02c604fc77d903f20ce094401e904701b601a438e872307ae1e0c1f880d507a60dd47a141af95d629f20bfc11d15d6270408e8aeb0d3a0cf402086f707960db4860817e827f01dc092c40b0595004608e833d024a191c29c8011067a026c097caeb035d004608e833d024a191c29c824b04861014097818d0456004437186e7042904be202812f0f76092c575833d0695049608e8aeb1382092c121811d024a162c09f818d04561cf20c6c86100ed04fe08e833d024a0f2c1c8412595d6010208ec33d093a136419e811d0d82092c2848330823b13641a081af024a047469783b50f25049626c8341035e049412184f909b1049626c8341035e047417482ef09b20cf41b681250b26065c0ce82b309e60a4a092c5930e95047626c8341035e13641a0833d065e09ac3178265041e04fc1c98bd51c0e041c1b6859303d6049408e818d030246541e44125863e16f4092851908421b1c4d98aa2865f13641a081af0486136427c832e824b16f409288830ea10cbe19e832f06da164c0cb82b305f10d2e18985bd024a0d2a197c13f03d70edc3c9413f867a0cac26c8341035e136419e813f065e090c0f544f982560d1a26cc33d09b21bdc27c87e91b0d13e60f484d889c7404425d901689b3448c02044cd82c642ea229c5bd06260e24229907a8953191440144a7893a06ba23ece7b006608c40a744698bee23aa207c6f5040d100e36d85870fc10fde0da8b068797089459d920b0f150e2e2c781210f4d0b9e35e8b888137191c37b84730f362ed4307838b05ce026a1c8c6f71aba29f219bc02316be214477140b38c0a02ca17fc3fb081e0652159d0bd0f0107ae0f583468043008427442878b2604ac4af82b2831b0ffc38584fd050e090c19583910726063419b84690302100c17f438b86da0e4c2e2417f8dee11cc3cd8bb505ce0e4c0bf838a877b1af428e42878f7613f43be8119050e00ca1b1c64912290ade011821f081a04ac15b43038a3a07aa08ec5850239088e6658363186d047627e833681ff1b0c774811d01fe14d209bc303137d02463d4813680af024411184070256015a1b0c30304860cc21a3c7f1068d0d3e04b83730b2a1fcc1fb819883bb0154036c01700d904361a78c6a80db07e403640bfa2de0f2a036c0bf0d3e07741f983610ffa11f432a879707e6165405f869f14ee025c1b68abd00da066c0b2810d077a2de4137876b175901b6083806c88fb0fcc53b83610ffa1fcc083865500db025c55e806d0c5510263cc849f11ba223a0eec88f081203cc13181dc8813072c44743f781f62fe205fc3f307ee02fc204836d0b2a078404b82e911722de4107826f06c21ff432a8abd0c56041c0cd816508f90d863ff86c70d560d8223ec7970caa2af4315876b124a2e02204c3f3017e025c2ca8eb908121d9c1748b7888130fcc05f80970b2a1022217cd1917f23082204c36d05d222e400f835310b9100e04682ef09c603c205fc0bf07ef0fcc2ca83f7012e07a41b6877110ba22e21fbc3f30bfa1e642708d2d0aaa05621f9c5fd095905fe27e817e871711741f9913886df19745194361967a1dbc2ad854516061c2c594435da10e187481042a386a60ba41b582a30c6a0dba1a4d0b90f1a21ea0a1c01702862ae2192c40b09f1046e2c2811a85fb16141ae403b803600ea011c4ff00450b2632187d8858b458c079428186e61832114c0170c9906f607088ac807700a401d41858cb6315a0bfcadd0b1e11f40bf41438cb62a7a09ec3491449048e03b88e5173904161b9813c818f0a1444b4077880601dc0638b9d06e604142028ca3107904165ce80c70fce2e741b980c700ee0d8436283f70812) (ReplayFast.packedGroup 6 0x35c76784310912143401e8e0f0e361c748bd83d707de003c28d85290b7a405a06bc10520220ec468540cf819e1c2c08287d102f20d9c80b40cf8b220414067849720260d7c28982d1202e05ec7da856f13ee27142ad8543140227ac2078040819f2e3c26084b880273e1441680f90025033629582ec81033b3c3ad871b23161c1c808407382f63f3a027c4af2021000676780731e6603947e78155010240542e880e72016016c07d80cf202212bc027901b056a038c41d87c1000200e423f8f63034206047da404f80e63ccc76780e51f9e055407d928b010240540398f331d9e03947e781550ba2039c805804f019e1c8420f84cb03a24032039c0d7016202e402780b700e63f3c066900b1d9e03ec08280fd108504162418ece81af020424a901480e73b3c01b804f01f6020480a85d11c1e055438e8721243a107c3d78fb501ae403c0828489091e01ca06bcecf006e03ec707871d243a020406b9014822314ac7c24105819e020a03acfb500e72ec4809404f8102405480b85cb202e013c7998073020a404a039cecf006e020480a84b101f618840409015017212242498d9b201d013e8088061202e03ec040901501ce03948058fcf0222404c03a804f20360ad40de404fa0263b3c0409015202e03ec039804f201d01ce258803d0915013e80983d901ca3f3c0d380e7201601840409015096203ec067804f200601cc8fa8580809f013c80980e71d9e020480a8141029e0a7c308817e829f3b3c4538ff28283020480a871b231605046d0411181ce402c0409015096203ec06781110e361c948c58467029e134c07183d30912132480d411181ce402c0409015096203ec088846c82ef001c707414f81f6020480a80e72016038c80d8ecf0a2e050630a8bda822303947e78ecf0102405407d80cf02822ba4088414181ce402c05c82b5055e406c8018141062e00c476841419d9e020480a849b1142403a088c05b0f8a1f0453c84d70002019a082cecf006e020480a84b101f63c2a07ec28d052e0a447f98769200503ee0409015015f10e4808408181d23ccc76780fb01021c7a04fc43f2021020638e921d013e406c76780e91e6600dc077900b019e02040578579051a3fcc167900281f73b3c07681551f9d027e077900b056a3b3c02d80e91e6600dc03780ed1f9e033c80884bd087e383c38d847f03463e12049c19b04de347a02fc37700bd00be1128122804b1e14888401d8d1a1b6c37088e5044a1dec18982c1003a00d443982ab04c603ca00ec6910d0a0f443808397058a098c198401586e600543c880790fe603ec112841d029e23d400b826302c209aa00ac01d03a6077c012802f044a0dcc2ca80970336242c031841d123211e400a82e2805f00740ef8097004a242c11c83fb0b2a07c4088819d00c6024c47882830782102c68981e302ee3782012c025012e0dcc1128645013d00960178024813f39ec171402f844a018c20e82c304c6082a012c01d03c6165479e802f03be025c04f80fd004a107447a825916fe008417f8e4b0e09027e04b83731cf6089417140259a1a015400e81e30b2a3cf401781d30282025c244828d01fa018c20e825911ca337419980251dfa027c7a240259d6e027c01240fd812e16541b98609033a255415e402f87f617d440d40259e821874799401d812e16541b9801701fa00bc00e83fb0b7638cc1f0802481fb005c07e809706e61a7408284dd219e1c6458a4105844a04140168834820b025c48580fd012616540f8810508f208e4205837321d610bc00a819a820b079c0eb83730d3a1d8c57685db1c5206744b340fd9a1a38e412a8595012e0dcc34e80fd002e1be48628105218e39a48688dbd1dae00bc012cbdf004903f66868e3904aa191440f80fc84ab391c076825481fb165479e81771a1a38e471890d101f905de322847c81fb343471c80970b2a0dcc34e81770a1638a40cd8e370e6a06e407e86bb04722c1c34c8607083909ae1b98097069e11a417142559c8e38cc20084f080bf0954083813b0f0a44ac72487a100be1c0a12ac595012e0dcc3f9819b03861f92125c59f04f9091e1bd8097048e1e848958797027633fc76342479b6233240e182d90f2210740b2880a8463125c2e08a730da6104c5b58baf0f7908562ba8328840f226c55e42038d4e11bc6a641978ad616f205ec197017a07e461b4197987234b41018bbb03162a7405e8c370ffe1ff48958197041e081a0cbc2031776062c54e836d017a30dc3ff87fd0f2e048c2ca8b7118a2041c4308c070ab2272c0f087f3032e29240b282751865080e05e8c370ffe1ff48958d2d002e2a7410182078c162dc2101c3a1017a30dc3ff880508ea083c0918b71193a3324137828f00c629220f5cc95027505760998ad71162121c2cb87a31a12179205ecd2d095207ac05e89cb02ba2a94609415d96e2080c5dd8c3915fe0e0c17b80bd139608541a487850f3e44446d8810703860572101c0bd139619141ab40bd83d602f45b8420185e60dfc6f440bd842a30e417a82010de6386c2eb8aff18260e0c56b878f2256255c8888c07020e02f2100c215184a08c41008bbb0dea0bd461c8203040e2bfc60983830149080661c82f506f6071c6f4810b180e164c1004215868a0852118c553180d085661c8aff042a08c46098359139619141aa89210712))) (q (ReplayFast.packedGroup 6 0x405c01f8fb5007a3ccc0008043202a130424c90111e2a004a023c0071ec600f479980470936403c24c9015007e3ed407b81050cd2029c390875b1d9d011e30f900f098e001c7b1803f1f6a03dc08286690e7e02a4398856b02de06a47c2403f807a3ccc024901702fa3f3c2ba84c71772403c01f9015009a12245f58443000e3d8c287804707a60fbc80887ad0f8a1c22026c049202e15d46ea4049807e405401e8f33000e3d8c08285cb02fa3f3c0d380e1039a1d848df804c80873b3c06e804e807f00f4799803f202e1264260817d1f9e0c5c2e680071ec604141e983db201e404428784350a4e121201fc57512a100f60038f63007e010c7e780d300b2012480b803d1f6a15d42e0900f0a1e3e1408785c9056100f60218fcf007a0122021c07d000e3d8c0828ecf01a2404421f8c5900b63ed44048043009200dc807405b9d9e0414808843f18b21c84212871d07ae1c6c8c58059202e001c7b18575009217040bc900f0a42143c1ea8be7047615a46f384bd0c62080a02ccecf01a2013e0038f631d9e00e408280650e3645ec026c1b11f09012680a80071ec600fc08280af00923b3a025c4d10179012624a80f88087001c7b180f70e361c74054921d02de00040d681ab202e40342638135018a016a01ec1a1000e3d8c07b8f851d9e036407a88090eae403c0b780378ad61702009c0071ec603dc25d81050a4e16a42b585c1201e20b46e78668800f001c01b8f33020a00f48078013202a061c7e781811f6a06842e480e1039a1d848fa901102221c1a009c03d201e00dc79981811f6a0644003858f1bb637748088435002612642709013219a405c16f85310a4e0162009c03d201e0f5403080371e66061c7e781811f6a068403881910096001c0008ddb1bba026402182a1053a43347f99003202e01240fa8012808717240828ddb1bba402c06f81cd0ec247d44168042807b00dc79981871f9e06047da81a1000e033476790110b92041406c81cd0ec2107c53c803d1fe610fc760403d8b56127c6ed8ddd112a0a7c026900b2006138c11f4037800e172401e900f1d9e013c7e78037202a1144068810518b201d43909017083e21b201bc0371f6a013c7e78ecf000e01e406885c9020a0004808843f18b21c74390921d083e07342f181a5202e403426182cd015a016e8018579201500de0278fcf1d9e00dc068807f000e163c2e48105000205943d781990ec21d7c3728a79243a31640418431091202ec2c785ea809f00f4807800702f6075c0f48fb51f0a04140d4804f0bb2405c674874923363aec2b5856f0b82404a027cecf01a2016c037901500e6013c0354073a02a3b3c082871b08a23162035c1a9020a45ec054847f070e05b41568381063e0e54806403d807a0344767403d807a3e12021d0cd202d00f60408007093a010c3da803d2021010e00385c9020a43b420f8139158e01cc7da403d87aa10d402185c9020a209c416842b084e208c80a90170c2a02ac25e90130bb2406c7e7866f051a3224805829100d6400a003c105000e10c4066803d201e038c073848909323ccc02190111f0a14ac05080830e561c9c8df80890272405c1588fb48143033408280e701c61264799803d201e40447c2852b0142034c5f38fcf0f6a05ec87680d681f33164068872e81cf033407380e39f0a02047c29013007a403c0038431020a404441187b10f6a487487681391f6a05ec0c08fcf1e66010c0698490807b03340038431020a3b3c8088f850a56038c809803d10463ccc3da90ed0302035a071cecf20223e1429580e301cd03367c29015202214ac06640818a56404203ac0e1020a00dc62c871d0e42487420f808311521ebc2448074801f0bcc4619110800f001c8078001001e020486b90150886304c048c111202102060078007201e0414000852121ae020480a400fa02e14c4003900f1d9e3e1422585291825001e8088007001e405c2938c13087e3b3a007c0072022000486b9015087203ea003c52120220414767843f01f212240719015095e03f406e8fcf000e497c3928090800f1224808800f020a208c2139013000e1f1c033872f1e6503f6257843f0e121f148fa8a7902ee109a071c105093e125c79980e3202503e6808843f001e0414000841507b6404c07188231e661ed40c38181083e3f3c7da85e30342405c37d84eb2029003e00790108123316407c400f8122148400790151f0a033676781050a3e03348768fcf027205ec7da4091801e405421c809101f704446094091801e4054286843101f6403c808811101223ccc80880fb201e10c400790150a1a041438387b5084a15942e881871f9d03ee07e8431001e4054286810507fe144c1fa8ecf202203ec79981871f9e1db42e8811113d903ee088810518b21c84212871b22f6038c2b290130b96405c10a80fa81fb10c400790150a1a041429090111d9e147c87684250aca17447e7817b01f73ed409c8f8481231c1c02184930121039e00080fa801f003c00080e701f7130427740e781ce3b3c218800f00024044286901301f6405c26184ee81f70f640828527145e038c7e780f9830e3cca073c00f09d1038e21f803c81af04e47da40cf887e14ac01ec2d718b1003e090850d019e3f3c00783ff092e3b3c8099011020a000421f83d9145e435c80b400fa01e22643e784fb1f0a) (q (ReplayFast.packedGroup 6 0x25408c4081821e001c1b98abf01321a8c46d8385096500ce1b98abf0b1e026435185311db226c446d85b70d061a3c37485db018600cc12680808187163c25180c28233156410c8866800f044c0b187ff021e0b740038961042d044e472810e8223058c3ff8c7a821b058c3ff89b70219043e0b187ff1b31041636b839e80fb01f41c640fd80fa06ba07dc07d085903e603e877e81ef2aac5cf40f59d2e189a077c0c10459039e2a5855d18f901de112807681bb351418b40d79db63c6c30e8f28814f025c742403d820e00f204ec6850d1a072c61f81f90c4a277c0b440878216080203ec07d10c619644b9407d80fa25cc00a895a80fb244432b8972809f029c55a4023903202f200fc4fb1c0e445c68d8edf003e027402a8a23072e21bc446401f89f61e1c0708593003e013c0968d1b1dbe1a7c0f2807d00460f741fe86bf1a5a192c1f288d10b6a13a203ecedf152e007c27d8787009e04b408c8373050e038434f803300fa14541048113167601aa03ec04f0b26038403e81c10cfa076a03ec6bf062613ec1b9801f050e046454b80330f0e038468d807d019205d40ea8ab71c621efc369821d0246277c11190ab1e4a429421f823280fb13ec1b9801f050e046454b803300fa0bf42dc809705ca038a03ecedf00fa0b6c227407d8d7e14c418984fb06e6007c14381191dbe2a5c019859303ca1e1c070804f1a36148487490d702e6391c25586d30e8e39ec10e812305d20fb44ef822304b60f0c7e48f251f5e423481a8c5f010d01e604b80210471013e27d86850a69007e27d8235031e04b40c08119025601e476f84fb0d3e039c00f86bf070a03cc185830703fe037200fc01f009e038403e80bc809f341c073818f02f6060408c859301c23b7c1b98ab709d2013c89d8b790e221d9c06b407d81c201e400f807d01ce08ba03ec8e10c95013e0778020803f063c0bd818101c21a7c46e801f009e192c05e83730a620f94866892e809f063c08c8079118e0ff40ce807c803f063c073817b03023b7c03c80e106e6007c69f8977043a0f8a00fc3130c960f3c027801f00aa0da2073d1171dbe02740c7818105d20dcc15391171dbe02740c781810eb20ba40bd83730ece0f3436e88b901c60984070869f051634b405b80cb11a20f92071d263055503866fb870b080a12b206ec2090e19035e00f86f881a3149405e40c582960312040c6bf003602043aa82d4819f228c749801514f903367bd81551d3d031675281551efd016e1aa805a815f267c0f589b480ff196c5a0405b802e02bc03f805b133e152c06b40af8f9a1bd4139807f00b61a2c12080af154101fe02d86f5142e005c553405b8dea285c139805b018a033406e80cf21b6192405e8c5d0c8a324c1f585ed05e61a8c03f865d1906196c53184031881033e06680d10dea436c3248645017a033c29e854318ce1dc40ac40dd819a1bd486d8a1722462c9c58d864901a714f405e40cd819a1bd41398689142e034c06bc5ad0179034e3ef87cf0b7a0c6444c843109d2034c22584431e41034e84c84511e1d034606686f504e61a243c386f521b6192450b849d0dfd033606686f521b619243228c2d019f1bd450b8c930a86127466040cd8bfa1bd486d82730d0a19246c385070fc1031637a8a1716da436c24e8649198a325c05dc543017902be24e80ae80b702ec37a82730d16041c3d28b6d1576213402d80bb16da127406280cd13c614ec50340cd8216151c63340c581761bd45b68a17192d02ee37a8a17018a02ec13981070d12381c62e40c5820e1bd450b90db0c92127442686ff0f7a02f421185bd20de152c1b340bb893a1bd4139868b020e1e9405d80c50dea285c55340bb81760316085884d0b5a02f42a78a0881771bd4139868b020e1e94057c53b1569016e37a82730d12041c703400580b60012055c633017902a63478ed70fbd024e0548093015602bc440838b119d02be2a48093015202f425084ad096e23e45ce40a9815e14fc63a8655015e14fc054812718d902be0548127193502a61348093108a1102049d0b70156048404980af189224b405440af8ab61514609892d119d02a623d86550151024e055876d1b66164c419840b08ee0dcc6d4850109fe067404940ad985a156c05440ab858e04f419f80ad0126083c0fc86c50ffe1ff489583ad0572041c18780aa815b139c32a8cbd0a9a326a055c017010502a66c08c2c814f04ec5cf40a1802e2ad204fca3b1985004635e89b910060d1432280110dba09ca04ec01706b502660b186c681272d7c09140738b1e212200cc6f300e5001e00c800681170dcc045403f81da00fa03bc8b700ed02461bc833681130d0c09b403b805a00ea041c049158102062fd820c80ff13d41cc851080fb048c74940758c1604ec1078107116e0632039c6f5049101c632387d680df1e74091406b87ba35f2032d08b1f3e3c1c7a380cf210d018672e831c80b7415421f8eee80b31ab4659404f8ece0a9a026c017150d01261038671005f00540174047957a19c400a889a80870dac0f08595012e06641a982e9119a2de201ec59506e6025c049806280733c1c0a48fe4804f0dec2664007804e00b41f340019f0a40440009013000e3d8c0828ecf0072024401e88230f6a497c8768725013a394a01fc5d909d500f604f8ece80270c142de4001808e) (ReplayFast.packedGroup 6 0x12400e808301a204ec140408380f6087a03bc0491b0d01d6013801d002a1b0c049406d8226334201ec027005e0f1c024801d017a00f40138c4b023d015627e800e809300bc0488026805f12b40178b9c8067009c00a816301e609840e5401d804e015c00e88d3095900760218026800f0124003801d0792045c01380570ab602f2003c033000e1ff4895801d004e005c36280748093160c019404380ae2e72019c027002a00cc04988af004d00ce00e8027027a0f2200ec027007a010c00a803301c2012400e830c8093009c1a98902808704a4013c027005e01da013c027007a28442ac8082804f01dc0178043004e024a021c05500da01dc024803d00860a8c10781f90221020e01e8c6e8103053c2e68dee80ef118c40e8077173a211408c407794a601dc02a831100ee01b40f486f708e201dc18880810eee450422e8a8501490206188807700da0204362826304ae0274052408183d21bdc1b6879b08e607b405f81bf037616fc270845c80ef15641d98c09062100ce03b803280eb020403a8082820b02e4082414b82ce02f209ec057002900f601e83f282533b7c049403d8092077400387fd0f2e44ac53b8655007a2eb207fc2d1001d02261dd800e80fb0c7c0158128804f29940f0805503c2445c0e180070676201423a807d027a15445e583a70752224416c865d0caa009c5678088804f2f2c513885714ba009c1b74089811203fa09ec1e30676001c3fe912b009e041c774407d83123ba200ec01d00fa12b2022c045017904ee2898418824f4194830856f1f7d04965e4845b0179048e32d89ee807b182c09d820f007901ae093806a8203049c080410d824e08a2084c1272189040e0938e3a81cf049c10240d1824e0822059c127217d02b609390ce814f049c37440999c66361a038c397012a175412488770b3233b2037c6b7064d015e03880570fa2003a02bc59107fe3a3c2b58d87057a015c018834680670894019401580da00bc5ce812700da1f5c01980bd00aa0054447826101e5005600a855b1b2900ce0368123006601bc0928379016500ce03680bd0066049c02a8123111e07a43468409058101ce2c3800e80db015404c807300da1b1405e8561021a26a408380d11ad50296093888e813301b404c91170fea02b204cc0bd0fea00ca03ec12703d21bdc1b580a7218a025c3df8e51243636dc171407380da062c55c4045888a10f422a8ef2803f41c42939078801f052c007805b17b9003e00b8aaf027a003c00f814b222e05640228b2102a20b240ad80bd0a862caa022ccbb001e007c88b814b008a01cc0e1831904ed01ce007801f0296048443c40458de6040a00fccad0296003c552801f18c614ec641401f994a052c04c800f803e19744ff80730b9232ec02282f306fe003c10080a50b26041c3d58c8280e701cc0ac8b3100fa164c65d89ff02960bcc1bf8ca50de605240ae9111020e2bcc641407d81ce01f463140e780e6056465d800f165501f603981591662052c379858f13fe039c65d40738cba007e65d807300fa29ac084801f001e04f40a8c1591659053e179837f0f11042603e83a1061229ac1b98daf0296004403e810918fa27fc1d08b2b04420bcc56b878f090e44ac3d19111028f05441d34109997601f41d08a6b06e601cc4ff81c70212051c2c9814f164231fc179837f04021e24083820f0cb630f404b809b0839053e0e3859d04ee2cc20a3ccbb001e2c4c29d8b20821301f41d0830914d60dcc6d78011029503f62ae80bc80fb29ac039807c810f0bcc07e407d8b1e32ec184816500fa19540a7407d92f60592039c14b00fa1bcc04380730d1a33da043c14b00fa1bcc2c789ff0bfa056465d8a2d05e6021c52880e7829237e2043ca2d06fe052c379858f02ba346c52f407d93fe17f40ac8cbb00fa28b4533808705e60dfc10080a50b26041c3d58a5e80fb27fc2fe814b19760114007801f0592039c05e404582b22cc2007c37f001e051c4ee80450f4220441d385cd039d01161bf912b1ab2444402281070212070c03e83a50532262c3f989d30cae27f203ec1c90f461e7c24390b91a4a193c0e74045a22204246ac8045041e20e41bf86b105e6052c13b8adb0a760e9c2d081f30f46121c692807d09ee123430085f113f226244fd414786fe080488e87a3090e03ee0a38d24801f0dfc49c8c6713ee15046fc810b0f0a44ac00790b90f4234040e783a5074e0afc0d384bf01be03ea043ca2d14a2262c0438a6682cb32ac65d8a5706e6163c1238b9082b3052c65686451006052a0a7c373172a091c55e414b9972365c0178c0082930dfc3c2912b21721e840e78a91074d05061f580bc827b195465a4139887202f209bc443017904d622580bc825b115405e412b886a02f2093c69b024e1a7445141279406024a08cc5550179044e669866319b103f61bf815c804f1a9400387fb21721ff489581630c16349c629802701fa0844125401d8dee007403941119e5a01fa024c0170091043e2ca808d166a0662019c555006502060408a38821b222c4e48af3023d01fe03f8b0a81af1d0c6c440c38902035a04ac11b192e025444440998c8a2d0a04ac5dd06b9020632c8bac800f024c76f80068067156c633400781321a9c0b187ff19be058c3ff8007136e0d42003cdff02c6044c08887ff021a043c00380330102)))) (q (q (ReplayFast.packedGroup 6 0x79204cc0c9007602643f58ab709e202dc05281c9033e053407181ab0091038e01d809909e21fac0648ab7016e02940e4819f029a2e3c00d8017031a05fc098812f03c9029627880e900622adc0fa8c270b2a1b940dd81af024e038c08780a502820ee407340a58062006c08688c50149032601d87eb029500ee0b1821b0075026626180c901961fac04c84e9037207240cf8531043f01240a6409989821fac04c421d8352054c1224141984e099209ac175026a42040f0811303fd04d60ba813d026a3c0a09ec1e1028207aa02dc05b0279030602d80c08093016c024401589520052082c05b020901f602d807c80e3016c038421980b60dc206ac05b01a903be02d80ee842b016c73b409b80b6026a008c0110029006600c8014842333dc00a420d8ae20052105c05b1cd1082602d8dd88083016c020420784560052102c915002904fe02d813e823b016c08e420385ce0052100c363002907fe02d824883f3016c2ea41c5838a0052015c05b005507d602d839a83e7016c71a41ef83de00520f8c2c9002907b65e2801483d7016c43f41e980b621da0f2c05b105d078602d85ae83bf200c00a414580b605120eec05b0e69076e4ca801483af22fc00a41d5924200520e8c05b0dad073e02d8e38839b38f400a41cb8bae00520e4c8010029071e50b801483830df400a41bfa1b600520dec2fb002906ee367801483731bcc00a41b78d9a00520d9c6cb002906be3648014835b1af400a41ab8d7600520d4c6b90029069602d8bd28343016c5e5419f80b60e720cec05b1379066602d8a988323016c5f6418f84f200520c6c2730029062e02d8be2830b016c5fb4181927e327a0bfc359002905e602d874c82ef016c5408d2a82eb016c1cb40f38b260154079806e80cf347400a402780ce11ac0134173937200520b7c0151a3a05ba036c06d02820d320b7d06d02523bda0b6cd8b002903f609180fd18cd057606480b90196130c0ae416982d227d405d8a0c82d3046407e8c9082cf2e2400a40cf868a005205ec0bd019d0596324801482c7191400a403b877e00ea0aec3af0049049e6cf84e8817b02f4093405b80b600520acc1591c8a28320acc5a302b101ce03980be829b053409581351e01053677f812920fd04ce777812920a902f60a680bd0265056e2a3854118cd05662cd89ec82a718fc00a4143a14204a4790413d818a20bc0324093802a1bcc4ca8d150125009602a80248277003c460814d027604ce8378fc10ade41aa079cd7d0535033668d8014815706e407940938bca113408840859e4e0d94756400b802a024c042862f000e002c05584c5019a2b9a055c093010a001c00580ab019b12d470340ab802a024c042862f000e1ae445f800b0c4618a4055821f07ea0fe427440ab8062039c86881b31cc1021600380150d72002c31782450109027644f84d4812718bc00a80070d7222fc203840d09d1009604980fe800f027401280c3000e0f3a04ec05b004a033455b80c3013a0c7c05580c11a36397c08d81328157009406180cd015602741bf8d2281572fb40558be88267325c0558c928183386406084f0819b0094061809d063e18bc02b83391082016c1ce8133019a37640ad413380b618bc18f833910820e7468d80cd1cbe376407a813317c62f4c2a389bc82670dfc0c240f58236064c4f8409d804a3b54061809d168103361ac81528187101418d409d9daa02740558057088d027676a8b46810f041c037c05501260be2026c15507bd00960268405010e009402b8142804b18bc26f800703de041c02d86f3033e162c0128be916ce3362012c62f03de041c02d809d17da2f4c2f68b43137a009409982f30f1a0e3c03781590c36033204ec62f03de041c379858b2222052464f8cdf0bda197453f8b43020e44443c2878d21720bcc2c5800b071e05642f28597013a073c1758a2501ea04cc56b806f0746321a043c62f009a10140438803000f015c003408780ae01fe223807e809b18bc09e8b43027a18bc490804d1432046464b404d827a016c317837d1242005c0f788bf0d7a041c379858b0156021c06181c30bb205c40ac80c102c601340ae89bc82c72fdc64f8bb316a20ddc08d415d809a04645e9404d82ba01343098ad882bb09dc0a485a322222a9a043c58b081628446498cd915722fa40438b4081871bcc22680ab09da3864061815b942233645f48b4106fe064a0acc5d902a305ec04440c38de611342768bdb0c5e1f0c129812d018504f631783cf07fa10440058d77043d019e2188066805f10c401740278862009a05ec437017904ee21d80bc825310fc05e41238aae02f208fc451017904662a580bc822f108c05e41138a9e02f2088c56b0b8d03ce2b585c281c315ac18a40dd8ad644e2007c2e1001d033e16f800e817f0b4c00740a58aee003a04ec5b3001d024e2c2800e8123140c00740838db6003a03dc4c101b9011e02385fe80ef14ac7cf40758a4e14a44554049817a175429e85ae808b116422480bc807b0f9405e403382462742003c007086500be0038562804f001c2b4401d800e159a00ac0cf000f00bc00e807706e6025c0038b790552097412f8044800f00bc03b8373004e025c03a803d07f2103400e80150b26001c362807b032a0124019920b036e107419682630139012603b8075005e009c01e83f9081a) (q (ReplayFast.packedGroup 6 0xbe40a49124805b05b401481cb192e034c63940298372063434281cb002a00a408b8c930cba196c5318109188100a60e58029005a008c024803b193d01260698c7b00770dfc0ba9054805b2c9c0698b1a805306e40c68689039600a459381190eda26b2014c5930372063434482f9020e072c01180170052045c5538b67193d00a60028fdd00520554779402983720634344801700521db44cf40298b2606e40c6868905f2041c0028023222205240b08a248047001401181cb034a04640b0819c804706140b68191001e05bc55b818b00e203340d28e5f022e0f12010c1131635006632a8cc6801f133c033802c800b003c0b2802d001e059400281c90dc61b94014820301960064010816f0096127c0e781f3125209646234021817201240b7835f098200840be80bc8033003c00282030032059400a84e9082601240b740058052032c0b680050ce6008a002c00500520b6c00c800f02ca00540b6806d027a04ac844402382de003c0b28137000b008c01482db0032003c0b28031000a00ec0b7835f098a398c66681130a623182002c00f02ca00a416d808b000a01ec0b740058052032c0b68015001e059400c87eb049e104c16d84c5093e0012045c015001e059400c802301160236666811318f5022e671837f00e30684089818a804700a416d81e300e200a40e58019001e059400a8e2700460d7c26284dd0826398a038c1e3039600a416d8019001e059409581371c4e05bc1af84c520de41cc3759054803301c4014800f02ca02340e482030dca073c0458c4b003213a424f86ec811b01c40668029001e05940b682db043204ca045c121039d01c6007816500e2047c7794071801e0594066802902de0d7c2628071063e0b6c837907320aa3e4c3758529193d01c6014816f02ba1314007816506be0334837907300e2080c068818080e3033416d90551f261bac0b54051835614d429880ab012100a6014800f02ca01440f18b8e80a305bc0078165005b047c09c8ef28053003c0b280290396033407e8a0902262792014c00f02ca00a437f802900e2003c0b28015002e080c0ba802d14c201d449b81e48053164c038800f02ca005401481b903da059c2f081110d121a14037829b02f6062405f80b31afd00a600b8029039205140084029841638dc10a859300e205b40078165002a022c00d80eb049e0994092802900fa014428980ff016201a45b582848117082c71b82150b4e022403ec07501ca03440fc4079a28205e2038c00f02ca03b45c78171119206e40c686890d0a01c417c8189041901c60078165171e080c0ba8015002e00a4530821e805324dc0f28132801f05b400b81bf031e070410281df0dc61b94344804b005204fc10a81cf1c6e003c03880ed171e08242d38057012e066c6f1807c801f085407f800f064201c6230803c8053012c0c78689037e1b8c0ef8205038200540b6807900ce03b4481802900e2136c71b80ff092e117a038c8410672177c1d780fe805308140e0819703be05b400a81bf0dc6063c344804b00f2019c22f8071108219cc0af80290b9e106a038c1df02da00540e08205037e1b8c0c78689009601e4033845f01da136c24f81d302da06fc18986e512ce01c41288c4680e308140e0819703be05b40384079807a13a455b8e5f01da2e3c0308079019613143b687eb00fb093c0384061956e397c27884c101fd012e00a8d86803304e40b74015802a05d40b181bf031e1a1c03091031aee070403e81f1064a030c0b7807b0032012c015407d82c6063c34382111aee00540b683130512022c03e81c102ea063c343820520ba40f482b865304f61f6c5ce408b802a05d40b1818f0d0e440c44f816f00fa019c03d407d840a06fc00c81f90a76078203dc13920a900a60ba802880eb01d408f81391e0101d678181292105016e0bb8a890331012609b803b8272417a018c0d30176319a016c049005a420c0959080805b04dc09c907e805302540f481f900ea33b200dc0c9014a0874016807d007a03a400b814b03a20324014801b0fd61b4c118800709ca004402d401b807a00c40a5801b0076001c03d805a803700c4014801b035a06540fd833480fb00b40a580cd077e086c3f5402d805a006c0188029032a06b4067824303a20cb2016c0310192006c0b1807d019a164c016841701e6049404984e8805b03240b1807d0b2600b427281da805b0234064816300fa00b4045809901e2098c011409982c608c404c408b811a164c04584a4814b05fc0b0408b816a03342c98e5f004a03740458d868133058c03e80cd016a02dc0cf814d1896043203ec02d0fd60494052809909d100ae03e802b1621041671f8ccc81cb050c08f81391e3103462cc85a3199903260768031017203240668125003600f40b184170b26039406881b9094a38dc05c859300622314037805502f6003a068c0e50062032405c80cd01da00f4092801b02c6105c0e480d10b2604140f38e37021e06340b7868905f205ec09d410f8b26098412d8bf305f2038e0c480a681a3450405a80cd043a058c076812501ca041407580b9047a07f413281b702fe03442898055022207b408480e3021b07fc073c1e50a8e07e2071c0c707650326076803b0fd60492052c03b0fd602940d581ad02ea087a052c1b9031a033c0bf803b0fd605d40a681e10246) (ReplayFast.packedGroup 6 0x5400180cd01cd00160b28295008900060008005000600040ba85c9000e00dc03340078002033402b81f102ea07e40c980150065001602b80068003033400185c902ea00140048001032e005406680f48003164c00185c902ea0004066808300aa01bc03a8013014e060c0444005800605d4066814d017607e2001c0cd0006001400181ff003a00940008165037a1a243ef800b018a008200ec00303fe162c000801d00620a6c34481650379008600a81e4803b000c004c0cd000b00540fc811903c9000e0ba80210006008c004850d005a176400280c7003a1f2c8bd8027025242147cd81b11ed5009e7828e9b03623a0a002c0050299008e0018175004e0024015814d0016008c7838129210d00ae01d81ee804f0094004c0cd00423232001c0cd004207c402b800300120094489400980620492001c02102ea05942c980010a1a06f434482f90536002400580391f3e3c1c7f2802f01b2068c3e5802722f6000a010c175004200ac01a803780ae03342ef811a806b00d401040138986397c45a8012806b033401581751756046a015c175005600d40058037004600ee00a8163025e333a011c457002e008c0ba80010b1611340548107032600540b1801b001a02bc035826f093e179c1528992806f01dc843403582ea00043ef8689037a05940a6402b8bb2046a010c175004200ac016c03503de01140168004805700840ba802b006201d2015c593019a0a6c02a81970235008601280a1004a05d4010811a804b00047534021819a065c2cb8309199a1abc37888112256021c027400783e200ac32d81ea8003000402b81f1095900060088015006e005c36e8021000e000401e803b024a0094035812e804b04940dc80cd04fe00fc072802502b235fc037403f819a00440dc80ef03ca01d2012c029037203340128159215e04b4790403b83721b8c51b80070052008401d403d800e1b8c01481b9004213a451b803b848a01a2003c0cd0022005401b8029037200f406084e90296001c24b849f018a019408e80bb13e100de01481b9002a010401e4001805200046a1403582ca01d2018c015005a015c1048066805b00242c982f90d1205940eb4001840e0002014c1bb0001008e0db8000804306cc000401b84c60002006c26100010026002805707ea00240f88165174e00040ab8057041206240e640098106038401a8e871ce1001600c801b08160ff4002808301c20c4c0068e8700110016000817b0036102c0c481570b260084011803d007e00dc0058004804700040dd80a6804300042c9808903ba029c0dd803c80370004010803d0376006c01181890e21008e0fb813903b10086000801b0a26055c2c98497001607740bd8073000a13540dd80e28037000428981570b2635fc0c4817b017e006c01f809d015a0352002c0850252001200dc03d0036096c000401b8002164c01e81bb031235fc00680a68033054c000817f035206f40dc8019039e05141788aa88033000400c8017035206f40dc82150dca006c0c38de305162ab4171401b835206f40dc8019002201e4011801b11ca06a40de81b908c2104c09a827f01ee0414063838300fd006e0dc82150dca1b8c36e81a9012e08e472383db0036026c0cd841d16f206d41dc89c30201006e00b81b9028a1b7402980210036018a011c1a9037a06e40a281cf042a006437286e30dba010410480ed00ae025c2d3819b002e378c68c80210516018a00dc6dd0352006c0984021800206a412e821716f2006e4e18102803300040678019035206f40dc8015019a073c71b801b003f0544037401b835206f40dc8019002a01e406681cf1c6e006c020807c8037010c00cc1a9037a06e400a81cf0032014400d89e50a8e317200dc1a9037a06e400a81cf00a200642a9853b13e100660d481bd0372005400881c318ce005c0c58ab5167228246668df90fee2dba00ac17f000100460678000801f00042fe80cf19c5001684e90a70ade3f1a000c005001e00040e28201002a333c286815b0aa63232002c00502c1003e0008165031e1a240df86e3038a0804007816f000a05b40088c5d00ae0a6c00385df1fc241e467e816101b50046000816502e607141008015002e00446338019003641e407781e120b5006e0d08c7b16362a843018c6e8033167463d4011800205940c78689037e1b8c0e28201001e05bc02b829b0bbe002c00f4001801e05bc00b80210392080c3718ab709d228dc00c8e5f0022008c0008117006202ec8378115199a168c00d805500c1000601480230042080c0e486e3001e05bc2748a37002e00640088ab71cbe317408a801b048613c400084c502ba060467540298a1a044c00c80210406390a011c021040600640b68c97006200640b68c970042080c0e486e3001e05bc2748a37002e004455b8e5f022a006c27884c502ba034483d80bb013d00660108203019a005400c85228043003c0b78029018200140118021005a02341bf8fdb006213a400a80170076319c5508c6f18ba1734040865d038e41641078a590dca023c86b403b8052005400cc11300323302010c029005a008459c402d801e05bc01480c1004603340168b2701762ce2016c00f02de2adc72f802d06fe333405d8c9e805b00147ed811b20b217346464029804605b400b81b9031a1a240148cdf15762d1c179802d0b26))) (q (ReplayFast.packedGroup 4 0x1409186fc8017011c109800300260dfc00a81750032028c0054019800a048c4c74013802a00140918a1a80030004639400b80160422001c0050006054c0c8400d82a6000a005c0290005001600181650016048c0038011002a011c00289ac80170004006801b02ca001c00880150c2a06846378b1b13ca197452c841d18f6104c1f48313069a0134789400982ca000a003c1630007005400380031109001e0018a25002e267c0048007002226b4472822505e60dfc50c886b00b20c8c16c823704cd0026001819c800f000c6674005833a15cc1d9805f1369000e00b80110002000c002810b18f600040028003021606840038b1b01f6000400180050216068424387a3028d001e00080050006042c0f04005800a004402d400580060014083831f02ea031a002c011150d000e0018017008d000e0038005000600442a08b26800f000c0088001163500160018005000200442a98b1a800b075400180111671000e0008003034215042a981a503aa062a001d1110f0a44ac3c687a1000600142a08553199a075464f40058002444489587a10f0a1e3463d80039a4a0dfc1134001802203340ba80030b9200040038015039e38dc0028009003203340e1801f0236166c64b90850272035a002c05700620012004c0030b9200540668168800f) (q (ReplayFast.packedGroup 1 0x140008011002a00140018123141d000e0078013008e000c002800b1bde359c4b7814f0caa22f40d384bf056a037c02e80f908ca19aa005c00b002a) (ReplayFast.packedGroup 0 0x2400b8007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40641 : (runProg 6 (evenMask 217) (s40641,get4 s40641 0) p40641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h68 h75 h78 h84 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s40641 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R Z7550 u99 99),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z4881,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1750,Z5663,Z1750,Z1750⟩,⟨(R u54 Z2567 54),Z6492,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R Z268 u14 14),Z4286,Z7771,(R Z268 u14 14)⟩,⟨Z1049,(R Z5313 u93 93),Z1049,Z1049⟩,⟨(R Z1920 u117 117),(R Z5792 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2951 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4506,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5452,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),(R (R Z5990 u28 28) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,(R (R Z6849 u68 68) u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z683 78),(R Z4730 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1564,(R (R Z5547 u93 93) u117 117),Z1564,Z1564⟩,⟨Z2347,(R Z6228 u75 75),Z2347,Z2347⟩,⟨Z3548,(R (R Z7205 u28 28) u75 75),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3984,Z7603,(R u65 Z25 65)⟩,⟨(R u84 Z901 84),(R (R Z4900 u117 117) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1771,Z5687,Z1771,Z1771⟩,⟨Z2646,(R Z6564 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z306 7),Z4340,(R Z7824 u99 99),(R u7 Z306 7)⟩,⟨Z1114,(R (R Z5379 u56 56) u120 120),Z1114,Z1114⟩,⟨(R Z1971 u118 118),(R Z5816 u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6759 u68 68) u75 75),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4586 u127 127),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1358,Z5473,Z1358,Z1358⟩,⟨Z2189,(R Z6036 u75 75),Z2189,Z2189⟩,⟨Z3355,(R Z6875 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),(R Z4799 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R (R Z5571 u93 93) u127 127),Z1606,Z1606⟩,⟨Z2411,Z6296,Z2411,Z2411⟩,⟨Z3615,(R (R Z7265 u75 75) u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4030,(R Z7672 u99 99),(R u1 Z41 1)⟩,⟨Z943,(R (R Z5244 u56 56) u120 120),Z943,Z943⟩,⟨Z1828,(R (R Z5722 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u84 Z2702 84),(R Z6636 u99 99),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4388 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R Z5415 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),(R (R Z5840 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3059 121),(R Z6794 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z546,(R (R Z4637 u56 56) u120 120),Z546,Z546⟩,⟨Z1427,(R (R Z5496 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u44 Z2246 44),(R Z6102 u75 75),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3413,(R (R Z6994 u28 28) u99 99),Z3413,Z3413⟩⟩,⟨⟨(R Z754 u75 75),Z4839,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1650,(R (R Z5605 u56 56) u120 120),Z1650,Z1650⟩,⟨(R Z2450 u127 127),Z6352,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3689,(R (R Z7355 u28 28) u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4242 u56 56) u120 120),(R Z7742 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1011 84),Z5278,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u108 108),(R Z5760 u127 127),(R (R (R Z1869 u68 68) u99 99) u108 108),(R (R (R Z1869 u68 68) u99 99) u108 108)⟩,⟨Z2825,(R Z6713 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z343 7),Z4440,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5432,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2067,(R Z5868 u127 127),Z2067,Z2067⟩,⟨(R u126 Z3199 126),(R (R Z6822 u68 68) u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u108 108),(R Z4692 u127 127),(R (R (R Z597 u68 68) u75 75) u108 108),(R (R (R Z597 u68 68) u75 75) u108 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5515 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2262 44),(R Z6176 u75 75),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3471,(R Z7075 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z796 78),Z4862,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u65 Z1703 65),Z5632,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2501 u108 108),Z6420,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3789,(R Z7451 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,Z7577,(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R (R Z4886 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1754,Z5670,Z1754,Z1754⟩,⟨Z2602,(R Z6508 u99 99),Z2602,Z2602⟩⟩,⟨⟨(R Z272 u14 14),Z4306,(R Z7781 u99 99),(R Z272 u14 14)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5326 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1924,Z5796,Z1924,Z1924⟩,⟨(R u121 Z2956 121),(R Z6742 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z450,Z4534,Z450,Z450⟩,⟨Z1288,Z5457,Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z5998 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3324,(R (R Z6856 u68 68) u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z690 78),Z4775,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1574,(R (R Z5555 u93 93) u117 117),Z1574,Z1574⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6244,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3566,(R Z7224 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3992,(R Z7613 u99 99),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),(R Z5204 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1788,(R Z5692 u127 127),Z1788,Z1788⟩,⟨(R Z2663 u99 99),Z6580,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4354 u117 117),(R Z7831 u99 99),(R u7 Z314 7)⟩,⟨(R Z1127 u118 118),(R Z5389 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1976 u118 118),(R Z5822 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3021 57),(R (R Z6769 u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z483 78),Z4598,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1372,(R Z5480 u127 127),Z1372,Z1372⟩,⟨(R u44 Z2196 44),Z6052,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3373,(R Z6883 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),Z4807,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5578 u56 56) u93 93) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2423,Z6308,Z2423,Z2423⟩,⟨Z3632,(R (R Z7276 u75 75) u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4046 u127 127),(R Z7696 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z950 84),(R (R Z5255 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u44 Z1832 44),Z5732,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u84 Z2712 84),(R Z6648 u99 99),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4404 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z5420 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R (R Z5849 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3102,(R Z6800 u68 68),Z3102,Z3102⟩⟩,⟨⟨Z551,(R Z4646 u127 127),Z551,Z551⟩,⟨(R u84 Z1431 84),(R Z5502 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2250 44),Z6124,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3424,(R Z7016 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z778,Z4843,Z778,Z778⟩,⟨Z1654,Z5611,Z1654,Z1654⟩,⟨Z2454,Z6368,Z2454,Z2454⟩,⟨Z3713,Z7391,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4250 u127 127),(R Z7747 u28 28),(R Z164 u20 20)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z5288 u117 117),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1879,Z5772,Z1879,Z1879⟩,⟨Z2842,(R Z6719 u68 68),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4460 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1219 84),Z5436,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2077 u120 120),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6833 u68 68),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z615,(R (R Z4700 u56 56) u120 120),Z615,Z615⟩,⟨(R u126 Z1539 126),(R Z5519 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u44 Z2266 44),(R Z6188 u75 75),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3498,(R Z7134 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z800 78),(R Z4867 u127 127),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1724,(R (R Z5640 u56 56) u120 120),Z1724,Z1724⟩,⟨(R Z2505 u108 108),Z6440,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3824,Z7463,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R (R Z7590 u28 28) u99 99),(R u1 Z17 1)⟩,⟨Z873,(R (R Z4891 u56 56) u120 120),Z873,Z873⟩,⟨Z1758,(R Z5676 u117 117),Z1758,Z1758⟩,⟨(R Z2611 u118 118),Z6528,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4316 u93 93),Z7796,(R u78 Z290 78)⟩,⟨Z1079,(R (R Z5339 u93 93) u127 127),Z1079,Z1079⟩,⟨Z1931,(R Z5801 u127 127),Z1931,Z1931⟩,⟨(R u121 Z2960 121),(R (R Z6749 u68 68) u75 75),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4543 u56 56) u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1322,(R Z5463 u127 127),Z1322,Z1322⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6008 u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3328,(R Z6861 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z695 78),(R Z4780 u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1584,(R Z5560 u93 93),Z1584,Z1584⟩,⟨(R u126 Z2391 126),Z6260,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3575,(R (R Z7248 u28 28) u75 75),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4002,Z7621,(R u65 Z33 65)⟩,⟨Z909,(R (R Z5219 u56 56) u120 120),Z909,Z909⟩,⟨Z1818,(R (R Z5699 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2668,Z6600,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z318 71),Z4362,Z7852,(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5396 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),(R Z6782 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z490,(R (R Z4610 u56 56) u120 120),Z490,Z490⟩,⟨(R Z1391 u75 75),(R (R Z5485 u56 56) u120 120),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R (R Z2237 u75 75) u99 99) u108 108),Z6068,(R (R (R Z2237 u75 75) u99 99) u108 108),(R (R (R Z2237 u75 75) u99 99) u108 108)⟩,⟨Z3380,Z6959,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),(R Z4813 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1638,Z1638⟩,⟨Z2429,Z6320,Z2429,Z2429⟩,⟨Z3644,(R Z7292 u75 75),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4206,(R Z7716 u99 99),(R u65 Z69 65)⟩,⟨(R u84 Z997 84),Z5269,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u44 Z1836 44),(R (R Z5744 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u54 Z2729 54),Z6668,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5424 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,(R (R Z5854 u56 56) u120 120),Z2041,Z2041⟩,⟨(R Z3118 u108 108),(R Z6810 u68 68),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4664 u56 56) u120 120),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u84 Z1435 84),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2254 44),Z6136,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3430,(R Z7038 u75 75),Z3430,Z3430⟩⟩,⟨⟨Z783,Z4850,Z783,Z783⟩,⟨Z1658,Z5619,Z1658,Z1658⟩,⟨(R u44 Z2472 44),Z6384,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3732,(R Z7416 u99 99),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4260 u93 93),(R (R Z7752 u28 28) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,(R (R Z5300 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1894,(R Z5778 u127 127),Z1894,Z1894⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6724 u68 68) u99 99),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4468 u127 127),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1232 u120 120),Z5441,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2081 u120 120),(R (R Z5964 u68 68) u75 75),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6840 u28 28) u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4710 u56 56) u117 117) u120 120),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R (R Z5529 u56 56) u93 93) u120 120),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6200 u75 75),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3505,(R Z7155 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z811,(R (R Z4873 u56 56) u120 120),Z811,Z811⟩,⟨Z1736,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1736,Z1736⟩,⟨(R u57 Z2521 57),(R Z6456 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3835,Z7488,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3907,(R Z7595 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R (R Z4895 u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1762,Z5680,Z1762,Z1762⟩,⟨Z2620,(R (R Z6544 u28 28) u99 99),Z2620,Z2620⟩⟩,⟨⟨Z296,Z4326,Z7809,Z296⟩,⟨(R u54 Z1089 54),(R Z5351 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1954,(R Z5810 u127 127),Z1954,Z1954⟩,⟨(R u121 Z2964 121),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4562,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1338,(R Z5469 u117 117),Z1338,Z1338⟩,⟨(R Z2185 u108 108),(R Z6022 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3341,(R (R Z6866 u68 68) u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z702 78),Z4790,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5564 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2402,Z6276,Z2402,Z2402⟩,⟨Z3609,(R (R Z7256 u28 28) u75 75),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4017,Z7631,(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5232 u56 56) u93 93) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z1823 44),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2694,Z6620,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z322 71),(R Z4371 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5405 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R (R Z5835 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),(R (R Z6786 u68 68) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z515,Z4621,Z515,Z515⟩,⟨(R u84 Z1422 84),(R (R Z5491 u56 56) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2241 u75 75) u99 99),Z6084,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3386,Z6973,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z740 71),Z4830,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1643,Z5591,Z1643,Z1643⟩,⟨Z2438,Z6340,Z2438,Z2438⟩,⟨Z3651,Z7329,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z4214,(R Z7738 u28 28),Z88⟩,⟨(R u84 Z1003 84),(R (R Z5274 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5754,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6688,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4422,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1182,Z1182⟩,⟨(R Z2055 u56 56),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3123 u108 108),(R Z6815 u68 68),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z593 u68 68) u75 75),(R (R Z4682 u56 56) u120 120),(R (R Z593 u68 68) u75 75),(R (R Z593 u68 68) u75 75)⟩,⟨(R u84 Z1440 84),(R Z5511 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u44 Z2258 44),Z6160,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3446,(R (R Z7046 u75 75) u99 99),Z3446,Z3446⟩⟩,⟨⟨Z790,(R Z4858 u127 127),Z790,Z790⟩,⟨(R u1 Z1672 1),Z5626,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z6408,Z2489,Z2489⟩,⟨Z3756,Z7439,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4274,(R Z7766 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1038,(R Z5308 u117 117),Z1038,Z1038⟩,⟨Z1899,(R (R Z5786 u56 56) u120 120),Z1899,Z1899⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6733 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4490,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),Z5447,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2095 57),(R Z5978 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6845 u28 28) u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4722 u56 56) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1555,(R (R Z5538 u93 93) u117 117),Z1555,Z1555⟩,⟨Z2342,(R Z6210 u75 75),Z2342,Z2342⟩,⟨Z3524,(R Z7193 u75 75),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z825 1),Z4877,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1743,(R Z5652 u127 127),Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z6472,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3854,Z7503,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R Z7568 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4882 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1751,Z5665,Z1751,Z1751⟩,⟨(R u54 Z2573 54),(R Z6496 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R Z269 u14 14),Z4290,(R Z7777 u99 99),(R Z269 u14 14)⟩,⟨Z1050,Z5314,Z1050,Z1050⟩,⟨(R Z1921 u117 117),(R (R Z5793 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2952 121),(R Z6739 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4510 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5453 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),(R (R Z5992 u28 28) u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3321,(R Z6851 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z684 78),Z4771,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1566,(R (R Z5550 u93 93) u127 127),Z1566,Z1566⟩,⟨(R u126 Z2377 126),(R Z6232 u75 75),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3550,(R (R Z7208 u75 75) u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3986,Z7604,(R u65 Z26 65)⟩,⟨(R u84 Z902 84),(R (R Z4901 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1773,(R Z5689 u117 117),Z1773,Z1773⟩,⟨(R Z2660 u99 99),(R Z6568 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z308 7),Z4342,(R Z7825 u99 99),(R u7 Z308 7)⟩,⟨(R Z1124 u118 118),Z5382,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1973 u118 118),(R Z5819 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3018,(R (R Z6761 u68 68) u75 75),Z3018,Z3018⟩⟩,⟨⟨Z480,Z4590,Z480,Z480⟩,⟨(R Z1363 u28 28),Z5475,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2190 44),Z6040,(R u44 Z2190 44),(R u44 Z2190 44)⟩,⟨Z3357,(R Z6876 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z4800,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R (R Z5573 u93 93) u117 117),Z1614,Z1614⟩,⟨Z2413,Z6298,Z2413,Z2413⟩,⟨Z3616,(R (R Z7272 u75 75) u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4036 u117 117),(R (R Z7690 u28 28) u99 99),(R u1 Z42 1)⟩,⟨(R u84 Z945 84),Z5247,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u44 Z1829 44),Z5726,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2706,(R Z6642 u99 99),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z328 71),(R Z4390 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R Z5843 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3060 121),(R (R Z6796 u28 28) u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z547,(R (R Z4638 u56 56) u120 120),Z547,Z547⟩,⟨(R u84 Z1428 84),(R Z5498 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 Z2247 44),(R Z6104 u75 75),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3415,(R Z6999 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z758,Z4840,Z758,Z758⟩,⟨Z1651,(R Z5607 u127 127),Z1651,Z1651⟩,⟨(R Z2451 u127 127),Z6356,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3690,Z7367,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4243 u56 56) u120 120),(R Z7743 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1014 84),(R (R Z5282 u56 56) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5765 u56 56) u120 120),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2836,(R (R Z6714 u68 68) u75 75),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z344 7),(R Z4455 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1209 84),Z5433,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2069,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2069,Z2069⟩,⟨(R u126 Z3202 126),(R Z6830 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z598 u68 68) u108 108),(R Z4696 u117 117),(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5516 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2263 44),(R Z6180 u75 75),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3472,(R Z7097 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z797 78),Z4863,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1706 u99 99),(R (R Z5635 u56 56) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2502 u108 108),(R Z6424 u99 99),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3818,(R Z7452 u28 28),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R Z7578 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z4887,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R Z5671 u127 127),Z1755,Z1755⟩,⟨(R Z2607 u118 118),Z6512,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4310 u127 127),Z7785,(R u78 Z287 78)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5327 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1925,(R Z5798 u117 117),Z1925,Z1925⟩,⟨(R u121 Z2957 121),(R Z6743 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z456,(R Z4540 u117 117),Z456,Z456⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5458,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z6000 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3325,(R Z6857 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z691 78),Z4776,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1577,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1577,Z1577⟩,⟨(R u126 Z2386 126),Z6248,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3569,(R Z7225 u75 75),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3996 u93 93),(R Z7615 u99 99),(R u65 Z30 65)⟩,⟨(R u84 Z906 84),(R (R Z5205 u56 56) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1789,Z5693,Z1789,Z1789⟩,⟨(R Z2664 u99 99),Z6584,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4355 u117 117),Z7836,(R u7 Z315 7)⟩,⟨(R Z1128 u118 118),Z5390,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1977,(R Z5824 u117 117),Z1977,Z1977⟩,⟨(R u57 Z3022 57),(R (R Z6772 u68 68) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z484 78),Z4602,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1388 u75 75),Z5481,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u44 Z2198 44),Z6056,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3375,(R (R Z6910 u75 75) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),(R Z4809 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1633,(R (R Z5580 u93 93) u127 127),Z1633,Z1633⟩,⟨Z2425,(R Z6312 u28 28),Z2425,Z2425⟩,⟨Z3633,(R (R Z7277 u75 75) u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4048 u127 127),(R Z7705 u99 99),(R u65 Z66 65)⟩,⟨(R u84 Z952 84),Z5261,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u44 Z1833 44),(R Z5734 u117 117),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2713 u120 120),(R Z6652 u99 99),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4405 u93 93) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5421 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R (R Z5850 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3104,(R Z6806 u68 68),Z3104,Z3104⟩⟩,⟨⟨(R u44 Z553 44),(R Z4648 u127 127),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1432,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1432,Z1432⟩,⟨(R u44 Z2251 44),Z6128,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3425,(R Z7017 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4846 u56 56) u120 120),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1655,(R (R Z5614 u56 56) u120 120),Z1655,Z1655⟩,⟨(R u44 Z2459 44),Z6372,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3725,(R Z7401 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4252 u127 127),(R (R Z7748 u28 28) u99 99),(R Z166 u20 20)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R (R Z5289 u56 56) u120 120),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1885,(R Z5773 u127 127),Z1885,Z1885⟩,⟨(R Z2848 u56 56),(R Z6720 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4462,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1220 84),Z5437,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2078,(R Z5956 u68 68),Z2078,Z2078⟩,⟨Z3231,(R Z6834 u68 68),Z3231,Z3231⟩⟩,⟨⟨Z618,(R Z4706 u127 127),Z618,Z618⟩,⟨(R u126 Z1541 126),(R (R Z5520 u93 93) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2295,(R Z6192 u75 75),Z2295,Z2295⟩,⟨Z3500,(R Z7138 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z803,Z4868,Z803,Z803⟩,⟨Z1726,(R Z5642 u127 127),Z1726,Z1726⟩,⟨(R Z2506 u108 108),Z6444,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3825,(R Z7468 u99 99),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R Z7591 u28 28),(R u1 Z18 1)⟩,⟨Z882,Z4892,Z882,Z882⟩,⟨Z1759,(R (R Z5677 u56 56) u120 120),Z1759,Z1759⟩,⟨(R Z2612 u118 118),Z6532,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u78 Z291 78),Z4319,(R Z7798 u99 99),(R u78 Z291 78)⟩,⟨(R u54 Z1080 54),Z5342,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1937,(R (R Z5804 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R (R Z6750 u68 68) u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z469,(R (R Z4544 u56 56) u120 120),Z469,Z469⟩,⟨Z1326,Z5465,Z1326,Z1326⟩,⟨Z2171,(R Z6010 u68 68),Z2171,Z2171⟩,⟨Z3331,(R Z6862 u68 68),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4781 u56 56) u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1585,(R Z5561 u93 93),Z1585,Z1585⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6264,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3579,(R (R (R Z7250 u28 28) u75 75) u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4010,Z7622,(R u65 Z34 65)⟩,⟨Z910,(R Z5225 u93 93),Z910,Z910⟩,⟨Z1819,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1819,Z1819⟩,⟨Z2669,(R Z6602 u99 99),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z319 71),(R Z4366 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z5397,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),(R Z5831 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),(R (R Z6783 u28 28) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z503,Z4614,Z503,Z503⟩,⟨(R Z1392 u75 75),(R Z5487 u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R Z2238 u75 75) u108 108),Z6072,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3382,(R Z6961 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4822 u93 93) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1640,Z1640⟩,⟨Z2431,(R Z6324 u99 99),Z2431,Z2431⟩,⟨Z3645,(R Z7310 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4210,(R Z7733 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z998 84),Z5271,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1837,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1837,Z1837⟩,⟨Z2735,Z6672,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),(R Z4414 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5425 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2052,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2052,Z2052⟩,⟨Z3119,(R (R Z6811 u68 68) u99 99),Z3119,Z3119⟩⟩,⟨⟨(R u44 Z561 44),Z4666,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u84 Z1437 84),(R Z5508 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 Z2255 44),(R Z6144 u99 99),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3441,(R Z7041 u75 75),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z785 78),Z4851,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1659,(R (R Z5622 u56 56) u120 120),Z1659,Z1659⟩,⟨(R (R Z2478 u46 46) u64 64),Z6392,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3735,Z7421,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4264,(R (R Z7753 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1027,(R Z5303 u117 117),Z1027,Z1027⟩,⟨Z1895,(R (R Z5780 u56 56) u120 120),Z1895,Z1895⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6725 u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z387,Z4474,Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z5442 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2082 u120 120),(R Z5968 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3302 126),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z625,(R (R (R Z4711 u56 56) u117 117) u120 120),Z625,Z625⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5531 u93 93) u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2334,(R Z6204 u75 75),Z2334,Z2334⟩,⟨Z3517,(R Z7156 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),Z4874,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1739,(R Z5648 u117 117),Z1739,Z1739⟩,⟨(R u121 Z2535 121),Z6460,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3837,(R Z7491 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3923,(R Z7596 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R Z4897 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1763,(R (R Z5684 u56 56) u120 120),Z1763,Z1763⟩,⟨Z2623,(R Z6548 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z303 7),Z4330,Z7810,(R u7 Z303 7)⟩,⟨Z1103,Z5356,Z1103,Z1103⟩,⟨Z1957,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6755 u68 68) u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z476,Z4566,Z476,Z476⟩,⟨Z1339,(R (R Z5470 u56 56) u120 120),Z1339,Z1339⟩,⟨(R Z2186 u108 108),(R Z6024 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3351,(R (R Z6867 u68 68) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z703 78),Z4792,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5565 u93 93) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2404,Z6284,Z2404,Z2404⟩,⟨Z3610,(R (R Z7258 u75 75) u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4020,Z7634,(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R (R Z5234 u93 93) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,(R (R Z5714 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2695,Z6628,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z324 71),(R Z4372 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R Z5409 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3047 121),(R Z6788 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z517,Z4631,Z517,Z517⟩,⟨Z1423,Z5492,Z1423,Z1423⟩,⟨(R u44 Z2243 44),Z6092,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3388,Z6983,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),Z4831,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1644,(R (R Z5595 u56 56) u120 120),Z1644,Z1644⟩,⟨Z2440,Z6344,Z2440,Z2440⟩,⟨Z3663,Z7331,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4218,(R Z7739 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1005 84),Z5275,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u108 108),(R Z5757 u117 117),(R (R (R Z1866 u68 68) u99 99) u108 108),(R (R (R Z1866 u68 68) u99 99) u108 108)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6704,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4430,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1196,(R Z5429 u93 93),Z1196,Z1196⟩,⟨Z2057,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2057,Z2057⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6816 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u108 108),(R (R Z4683 u56 56) u120 120),(R (R (R Z594 u68 68) u75 75) u108 108),(R (R (R Z594 u68 68) u75 75) u108 108)⟩,⟨Z1443,(R Z5512 u93 93),Z1443,Z1443⟩,⟨(R u44 Z2259 44),Z6168,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3447,(R Z7047 u75 75),Z3447,Z3447⟩⟩,⟨⟨Z791,Z4859,Z791,Z791⟩,⟨(R u65 Z1692 65),(R Z5628 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2490,(R Z6410 u28 28),Z2490,Z2490⟩,⟨Z3760,(R Z7444 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4278,(R Z7767 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,(R (R Z5309 u117 117) u127 127),Z1044,Z1044⟩,⟨Z1902,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1902,Z1902⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6734 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4494,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1254 57),Z5448,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2112 121),(R Z5980 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3317,(R (R Z6846 u28 28) u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4724 u56 56) u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1557,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1557,Z1557⟩,⟨Z2344,(R Z6212 u75 75),Z2344,Z2344⟩,⟨Z3525,(R (R Z7195 u75 75) u99 99),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z840 65),Z4878,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R Z5659 u117 117),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6476,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3858,Z7513,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R Z7571 u99 99),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z4883,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1752,(R Z5668 u117 117),Z1752,Z1752⟩,⟨Z2589,Z6500,Z2589,Z2589⟩⟩,⟨⟨Z270,(R (R Z4302 u56 56) u120 120),(R Z7779 u99 99),Z270⟩,⟨(R Z1072 u117 117),(R Z5323 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1922 u117 117),Z5794,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2954 121),(R Z6740 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z436 u75 75),Z4518,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u121 Z1277 121),Z5455,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),(R Z5994 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3322,(R Z6853 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z687 78),Z4772,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1568,(R Z5551 u93 93),Z1568,Z1568⟩,⟨(R u126 Z2380 126),Z6236,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3563,(R (R Z7217 u28 28) u75 75),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3988,(R Z7605 u99 99),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1779,(R (R Z5690 u56 56) u120 120),Z1779,Z1779⟩,⟨Z2661,Z6572,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z309 7),Z4346,(R Z7826 u99 99),(R u7 Z309 7)⟩,⟨(R Z1125 u118 118),Z5383,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1974 u118 118),(R (R Z5820 u56 56) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3019 57),(R (R Z6762 u68 68) u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z481,Z4594,Z481,Z481⟩,⟨(R Z1364 u28 28),(R Z5477 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2193 44),Z6044,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3359,(R Z6877 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),Z4802,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5576 u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2415,Z6300,Z2415,Z2415⟩,⟨Z3619,(R (R Z7273 u75 75) u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4038 u56 56) u120 120),(R Z7694 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z947 84),Z5248,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1830,(R Z5728 u117 117),Z1830,Z1830⟩,⟨(R u84 Z2707 84),(R Z6644 u99 99),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4392 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z5418 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),(R (R Z5844 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,(R Z6798 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z548,(R (R Z4639 u56 56) u120 120),Z548,Z548⟩,⟨(R u84 Z1429 84),(R Z5499 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2248 44),Z6112,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3417,(R Z7000 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z775,Z4841,Z775,Z775⟩,⟨Z1652,Z5608,Z1652,Z1652⟩,⟨(R Z2452 u127 127),Z6360,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3691,(R Z7370 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4244 u56 56) u120 120),(R Z7745 u28 28),(R Z162 u20 20)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5283,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1871,(R Z5770 u117 117),Z1871,Z1871⟩,⟨Z2839,(R Z6716 u68 68),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z362 71),(R Z4456 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,Z5434,Z1210,Z1210⟩,⟨Z2071,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2071,Z2071⟩,⟨(R u126 Z3203 126),(R Z6831 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z599,(R (R Z4698 u56 56) u120 120),Z599,Z599⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5517 u93 93) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 Z2264 44),(R Z6182 u75 75),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3489,(R Z7128 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z798 78),(R (R Z4865 u56 56) u120 120),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1714,(R Z5637 u127 127),Z1714,Z1714⟩,⟨(R Z2503 u108 108),Z6428,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3821,Z7459,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R Z7588 u28 28),(R u1 Z15 1)⟩,⟨Z859,(R Z4888 u127 127),Z859,Z859⟩,⟨Z1756,Z5672,Z1756,Z1756⟩,⟨(R Z2608 u118 118),Z6516,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4312 u127 127),Z7790,(R u78 Z288 78)⟩,⟨Z1076,(R Z5328 u93 93),Z1076,Z1076⟩,⟨(R u54 Z1927 54),(R (R Z5799 u56 56) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2958 121),(R Z6745 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4541 u56 56) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5460 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2136,(R (R Z6002 u68 68) u99 99),Z2136,Z2136⟩,⟨Z3326,(R Z6858 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z692 78),Z4778,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1578,(R (R Z5558 u93 93) u127 127),Z1578,Z1578⟩,⟨(R u126 Z2388 126),Z6252,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3572,(R Z7226 u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3998,(R Z7616 u99 99),(R u65 Z31 65)⟩,⟨Z907,Z5214,Z907,Z907⟩,⟨Z1790,(R (R Z5695 u56 56) u120 120),Z1790,Z1790⟩,⟨(R Z2665 u99 99),Z6592,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4356 u117 117),Z7842,(R u7 Z316 7)⟩,⟨Z1129,(R Z5393 u117 117),Z1129,Z1129⟩,⟨(R u7 Z1981 7),(R (R Z5825 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),(R Z6777 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z485 78),Z4603,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1389,Z5482,Z1389,Z1389⟩,⟨Z2207,Z6060,Z2207,Z2207⟩,⟨Z3376,(R Z6939 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4810 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1635,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1635,Z1635⟩,⟨Z2427,Z6314,Z2427,Z2427⟩,⟨Z3635,(R Z7284 u75 75),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4194,(R Z7713 u99 99),(R u65 Z67 65)⟩,⟨Z958,(R (R Z5265 u56 56) u120 120),Z958,Z958⟩,⟨Z1834,(R (R Z5735 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u54 Z2722 54),Z6656,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4408 u93 93) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R Z5422 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2024 u99 99),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3106,(R Z6807 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u44 Z555 44),Z4654,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1433,(R Z5504 u117 117),Z1433,Z1433⟩,⟨(R u44 Z2252 44),(R Z6132 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3427,(R Z7019 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R Z780 u14 14),Z4847,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1656,(R Z5616 u127 127),Z1656,Z1656⟩,⟨(R u44 Z2461 44),(R Z6376 u99 99),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3727,(R Z7404 u99 99),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z194,Z4254,(R (R Z7749 u28 28) u99 99),Z194⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z5294 u117 117),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1888,(R Z5775 u117 117),Z1888,Z1888⟩,⟨(R Z2850 u56 56),(R (R Z6721 u28 28) u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4466 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,Z5438,Z1222,Z1222⟩,⟨(R Z2079 u120 120),(R Z5960 u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6837 u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4707 u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5524 u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2308,(R (R Z6196 u28 28) u75 75),Z2308,Z2308⟩,⟨Z3501,(R Z7145 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z804,Z4869,Z804,Z804⟩,⟨Z1729,(R (R Z5644 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6448,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3830,(R Z7469 u99 99),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R Z7592 u28 28),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R Z4893 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1760,Z5678,Z1760,Z1760⟩,⟨Z2613,(R Z6536 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z292,Z4320,(R Z7800 u99 99),Z292⟩,⟨Z1082,Z5343,Z1082,Z1082⟩,⟨(R u54 Z1940 54),(R Z5807 u117 117),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2962 121),(R (R Z6751 u68 68) u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z470,Z4546,Z470,Z470⟩,⟨Z1336,Z5466,Z1336,Z1336⟩,⟨Z2180,(R Z6012 u68 68),Z2180,Z2180⟩,⟨Z3333,(R (R Z6863 u68 68) u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z700 78),Z4782,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1600 u93 93),(R (R Z5562 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6268 u99 99),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3589,(R (R Z7254 u28 28) u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z4014,Z7626,Z35⟩,⟨Z915,(R Z5227 u93 93),Z915,Z915⟩,⟨(R u44 Z1820 44),(R Z5703 u117 117),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2674,(R Z6604 u99 99),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z320 71),(R Z4368 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z5400 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),(R Z6784 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z509,(R Z4618 u127 127),Z509,Z509⟩,⟨(R Z1393 u75 75),Z5488,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R (R Z2239 u75 75) u99 99) u108 108),(R Z6076 u99 99),(R (R (R Z2239 u75 75) u99 99) u108 108),(R (R (R Z2239 u75 75) u99 99) u108 108)⟩,⟨Z3384,(R Z6964 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4823 u56 56) u93 93) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1641,(R (R Z5586 u93 93) u127 127),Z1641,Z1641⟩,⟨Z2432,Z6328,Z2432,Z2432⟩,⟨Z3647,(R Z7322 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4212,(R (R Z7734 u28 28) u99 99),(R u65 Z71 65)⟩,⟨(R u84 Z1000 84),Z5272,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u44 Z1838 44),(R (R Z5750 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6680,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4418 u93 93) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5426 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2053 u56 56),(R (R Z5859 u117 117) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3120 u108 108),(R Z6812 u68 68),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u44 Z564 44),(R Z4670 u127 127),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u84 Z1438 84),(R Z5509 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2256 44),Z6148,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3443,(R (R Z7043 u28 28) u75 75),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z787 78),Z4854,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u1 Z1663 1),(R Z5624 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,Z6400,Z2482,Z2482⟩,⟨Z3752,(R Z7427 u99 99),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4266,(R Z7760 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R (R Z5304 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1897,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1897,Z1897⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6731 u68 68) u75 75),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4478,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5443,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R Z5972 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3303 126),(R (R Z6842 u28 28) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1553,(R Z5534 u93 93),Z1553,Z1553⟩,⟨Z2336,(R (R Z6206 u75 75) u99 99),Z2336,Z2336⟩,⟨Z3519,(R Z7191 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),(R Z4875 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1740,(R (R Z5649 u117 117) u127 127),Z1740,Z1740⟩,⟨(R u121 Z2541 121),Z6464,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3840,(R Z7494 u99 99),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3931,(R Z7598 u99 99),(R u65 Z23 65)⟩,⟨Z897,(R (R (R Z4898 u56 56) u117 117) u120 120),Z897,Z897⟩,⟨Z1764,Z5685,Z1764,Z1764⟩,⟨Z2632,(R Z6552 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),Z4334,(R Z7821 u99 99),(R u7 Z304 7)⟩,⟨Z1105,(R (R Z5360 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1961,(R (R Z5814 u56 56) u120 120),Z1961,Z1961⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6756 u68 68) u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4578 u56 56) u120 120),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1340,Z5471,Z1340,Z1340⟩,⟨Z2187,(R Z6028 u68 68),Z2187,Z2187⟩,⟨Z3352,(R (R Z6868 u68 68) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z704 78),(R Z4795 u117 117),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1604 u127 127),(R (R Z5568 u93 93) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2407,Z6288,Z2407,Z2407⟩,⟨Z3613,(R Z7262 u75 75),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4022,(R Z7643 u28 28),(R u1 Z39 1)⟩,⟨(R Z941 u20 20),Z5237,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u44 Z1826 44),Z5717,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u84 Z2696 84),(R Z6632 u99 99),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4382 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R Z5837 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),(R Z6790 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z518,Z4632,Z518,Z518⟩,⟨(R u84 Z1425 84),(R Z5493 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2244 44),Z6096,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3390,(R Z6985 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4835 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1646,(R Z5597 u127 127),Z1646,Z1646⟩,⟨(R Z2448 u127 127),Z6348,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3666,(R Z7353 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4236,(R Z7740 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5276 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1867 u68 68) u99 99),(R (R Z5758 u56 56) u120 120),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6708,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4434,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),(R (R Z5430 u93 93) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2058,(R (R Z5866 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u126 Z3195 126),(R Z6817 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z4684 u56 56) u120 120),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1461,(R Z5513 u93 93),Z1461,Z1461⟩,⟨(R u44 Z2260 44),(R Z6172 u75 75),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3469,(R Z7052 u75 75),Z3469,Z3469⟩⟩,⟨⟨Z794,Z4860,Z794,Z794⟩,⟨(R u65 Z1694 65),(R (R Z5629 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,(R Z6412 u28 28),Z2495,Z2495⟩,⟨Z3762,(R (R Z7446 u28 28) u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4280,(R Z7768 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R (R Z5310 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1908,Z5789,Z1908,Z1908⟩,⟨(R u121 Z2949 121),(R Z6735 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4502 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),(R Z5450 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2115 121),(R Z5984 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,(R (R Z6847 u28 28) u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1558,(R (R Z5541 u93 93) u127 127),Z1558,Z1558⟩,⟨Z2345,(R Z6216 u75 75),Z2345,Z2345⟩,⟨Z3545,(R Z7199 u75 75),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z843 65),(R Z4879 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,(R (R Z5660 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2560,Z6484,Z2560,Z2560⟩,⟨Z3859,(R Z7522 u28 28),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,Z7575,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4884,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1753,(R (R Z5669 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2596,Z6504,Z2596,Z2596⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4304 u56 56) u120 120),(R Z7780 u99 99),(R Z271 u14 14)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5324 u56 56) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1923 u117 117),(R Z5795 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2955 121),(R (R Z6741 u68 68) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,Z4530,Z440,Z440⟩,⟨(R Z1282 u93 93),Z5456,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2125 121),(R Z5996 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,(R Z6854 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z689 78),Z4774,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1569,(R Z5552 u93 93),Z1569,Z1569⟩,⟨(R u126 Z2382 126),Z6240,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3564,(R (R Z7220 u75 75) u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3990,(R Z7612 u99 99),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),Z5198,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1787,Z5691,Z1787,Z1787⟩,⟨(R Z2662 u99 99),(R Z6576 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z311 7),Z4352,(R Z7830 u99 99),(R u7 Z311 7)⟩,⟨(R Z1126 u118 118),(R (R Z5387 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1975 u118 118),Z5821,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3020 57),(R Z6768 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z482,Z4595,Z482,Z482⟩,⟨(R Z1365 u28 28),(R (R Z5478 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2194 44),Z6048,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3372,(R Z6881 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),Z4806,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5577 u93 93) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2417,Z6304,Z2417,Z2417⟩,⟨Z3620,(R (R Z7275 u75 75) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,(R Z7695 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),(R Z5254 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1831,(R Z5731 u127 127),Z1831,Z1831⟩,⟨(R u84 Z2708 84),(R Z6646 u99 99),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4394 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5419 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6799 u68 68) u99 99),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4640 u56 56) u120 120),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1430,(R (R Z5500 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u44 Z2249 44),Z6120,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3422,Z7007,Z3422,Z3422⟩⟩,⟨⟨Z777,Z4842,Z777,Z777⟩,⟨Z1653,Z5610,Z1653,Z1653⟩,⟨(R Z2453 u127 127),(R Z6364 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3696,(R Z7381 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z163,Z4246,(R Z7746 u28 28),Z163⟩,⟨(R u84 (R Z1019 u68 68) 84),Z5285,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1876,(R (R Z5771 u56 56) u120 120),Z1876,Z1876⟩,⟨Z2840,(R Z6717 u68 68),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4458 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),Z5435,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2074,(R (R Z5871 u117 117) u127 127),Z2074,Z2074⟩,⟨(R u126 Z3209 126),(R (R Z6832 u68 68) u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z612,(R (R Z4699 u56 56) u120 120),Z612,Z612⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5518 u56 56) u93 93) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2265 44),(R Z6184 u75 75),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3491,(R (R Z7130 u28 28) u99 99),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z799 78),Z4866,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1723,(R Z5639 u117 117),Z1723,Z1723⟩,⟨Z2504,Z6432,Z2504,Z2504⟩,⟨Z3823,(R Z7461 u99 99),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R Z7589 u28 28),(R u1 Z16 1)⟩,⟨Z864,Z4889,Z864,Z864⟩,⟨Z1757,Z5673,Z1757,Z1757⟩,⟨Z2610,Z6524,Z2610,Z2610⟩⟩,⟨⟨Z289,(R Z4314 u93 93),Z7795,Z289⟩,⟨Z1077,(R (R (R Z5337 u56 56) u93 93) u120 120),Z1077,Z1077⟩,⟨Z1928,Z5800,Z1928,Z1928⟩,⟨(R u121 Z2959 121),(R Z6746 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4542 u56 56) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5461 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2151 44),(R (R Z6004 u68 68) u99 99),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3327,(R Z6860 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z693 78),Z4779,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1579,(R Z5559 u93 93),Z1579,Z1579⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6256 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3574,(R (R Z7241 u75 75) u99 99),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4000,(R Z7617 u99 99),(R u65 Z32 65)⟩,⟨Z908,(R Z5218 u117 117),Z908,Z908⟩,⟨Z1791,Z5696,Z1791,Z1791⟩,⟨Z2666,Z6596,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4358 u56 56) u120 120),Z7846,(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R (R Z5394 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R Z5828 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3030 57),(R Z6779 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z486,Z4604,Z486,Z486⟩,⟨(R Z1390 u75 75),(R Z5484 u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6064 u28 28),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3378,Z6950,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),(R Z4812 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R (R Z5582 u93 93) u117 117),Z1637,Z1637⟩,⟨Z2428,Z6316,Z2428,Z2428⟩,⟨Z3642,(R Z7286 u75 75),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4202,(R Z7715 u99 99),(R u65 Z68 65)⟩,⟨Z969,Z5268,Z969,Z969⟩,⟨(R u44 Z1835 44),(R (R Z5740 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u54 Z2723 54),Z6664,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z334,(R (R (R Z4410 u56 56) u93 93) u120 120),Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z5423 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,(R Z5852 u127 127),Z2030,Z2030⟩,⟨Z3115,(R (R Z6808 u28 28) u68 68),Z3115,Z3115⟩⟩,⟨⟨Z557,(R (R Z4662 u56 56) u120 120),Z557,Z557⟩,⟨(R u84 Z1434 84),(R (R Z5505 u117 117) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2253 44),Z6134,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3428,(R Z7020 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R Z782 u14 14),(R Z4848 u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1657,Z5618,Z1657,Z1657⟩,⟨Z2463,Z6380,Z2463,Z2463⟩,⟨Z3729,(R Z7413 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4256,(R (R Z7751 u28 28) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R Z5295 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1893,(R (R Z5776 u56 56) u120 120),Z1893,Z1893⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6723 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4467 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1225 84),(R Z5439 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2080 u120 120),(R (R Z5962 u68 68) u75 75),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6839 u28 28) u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4708 u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 Z1544 126),(R Z5527 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2310,(R Z6198 u75 75),Z2310,Z2310⟩,⟨Z3503,(R Z7153 u99 99),Z3503,Z3503⟩⟩,⟨⟨Z809,Z4870,Z809,Z809⟩,⟨Z1734,(R Z5646 u127 127),Z1734,Z1734⟩,⟨(R u57 Z2512 57),Z6452,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3833,(R Z7472 u99 99),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R Z7594 u28 28),(R u65 Z20 65)⟩,⟨(R u84 Z891 84),(R Z4894 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1761,(R Z5679 u127 127),Z1761,Z1761⟩,⟨Z2619,(R (R Z6542 u28 28) u99 99),Z2619,Z2619⟩⟩,⟨⟨(R u78 Z293 78),Z4322,(R Z7801 u99 99),(R u78 Z293 78)⟩,⟨Z1088,(R Z5348 u117 117),Z1088,Z1088⟩,⟨Z1951,(R (R Z5808 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u121 Z2963 121),(R (R Z6753 u68 68) u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4554,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1337,Z5467,Z1337,Z1337⟩,⟨(R Z2183 u108 108),(R Z6020 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3339,(R (R Z6864 u68 68) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z701 78),(R Z4783 u127 127),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5563 u56 56) u93 93) u120 120),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2401,Z6272,Z2401,Z2401⟩,⟨Z3591,(R (R Z7255 u28 28) u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4016,Z7630,(R u1 Z36 1)⟩,⟨Z917,(R (R Z5231 u93 93) u117 117),Z917,Z917⟩,⟨Z1822,(R (R Z5705 u56 56) u120 120),Z1822,Z1822⟩,⟨Z2680,Z6612,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z321 71),(R Z4369 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5402 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),(R Z6785 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z514,(R Z4620 u127 127),Z514,Z514⟩,⟨Z1421,(R Z5490 u117 117),Z1421,Z1421⟩,⟨(R (R (R Z2240 u75 75) u99 99) u108 108),Z6080,(R (R (R Z2240 u75 75) u99 99) u108 108),(R (R (R Z2240 u75 75) u99 99) u108 108)⟩,⟨Z3385,Z6970,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4825 u93 93) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1642,Z5589,Z1642,Z1642⟩,⟨Z2434,Z6332,Z2434,Z2434⟩,⟨Z3649,(R Z7325 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4213,(R Z7735 u28 28),(R Z87 u68 68)⟩,⟨(R u84 Z1001 84),(R Z5273 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1856,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1856,Z1856⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6684,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4420 u93 93) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1177,(R (R Z5427 u93 93) u117 117),Z1177,Z1177⟩,⟨(R Z2054 u56 56),(R (R Z5860 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3121 u108 108),(R Z6813 u68 68),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z584,Z4674,Z584,Z584⟩,⟨Z1439,(R Z5510 u93 93),Z1439,Z1439⟩,⟨(R u44 Z2257 44),Z6152,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3445,(R Z7044 u75 75),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z788 78),(R (R Z4856 u56 56) u120 120),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u1 Z1666 1),Z5625,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,Z6404,Z2488,Z2488⟩,⟨Z3754,(R Z7437 u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4270,(R Z7761 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1034,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1034,Z1034⟩,⟨Z1898,(R (R Z5785 u117 117) u127 127),Z1898,Z1898⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6732 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4486,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5444,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2091 57),(R Z5976 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3306 126),(R (R Z6843 u28 28) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4720 u117 117) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1554,(R Z5537 u93 93),Z1554,Z1554⟩,⟨Z2339,(R (R Z6208 u75 75) u99 99),Z2339,Z2339⟩,⟨Z3521,(R (R Z7192 u28 28) u75 75),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),Z4876,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1741,Z1741⟩,⟨(R u121 Z2542 121),(R Z6468 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3841,(R Z7502 u28 28),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3982,Z7602,(R u65 Z24 65)⟩,⟨Z899,(R Z4899 u117 117),Z899,Z899⟩,⟨Z1770,(R Z5686 u127 127),Z1770,Z1770⟩,⟨Z2635,(R Z6560 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z305 7),Z4336,(R Z7822 u99 99),(R u7 Z305 7)⟩,⟨Z1108,(R (R Z5370 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1963,(R (R (R Z5815 u56 56) u120 120) u127 127),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z6757 u68 68) u75 75) u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z478 78),Z4582,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1341,(R Z5472 u127 127),Z1341,Z1341⟩,⟨(R Z2188 u108 108),Z6032,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3353,(R Z6872 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z705,(R (R Z4796 u56 56) u120 120),Z705,Z705⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5569 u56 56) u93 93) u120 120),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2409,Z6292,Z2409,Z2409⟩,⟨Z3614,(R Z7263 u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4026,(R Z7650 u28 28),(R u1 Z40 1)⟩,⟨(R Z942 u20 20),(R Z5243 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u44 Z1827 44),Z5718,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u84 Z2701 84),(R Z6634 u99 99),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4386 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R Z5414 u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R Z5839 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3058 121),(R Z6791 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z519,(R Z4636 u117 117),Z519,Z519⟩,⟨Z1426,(R Z5495 u117 117),Z1426,Z1426⟩,⟨(R u44 Z2245 44),Z6100,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3412,(R Z6992 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z751 71),(R Z4837 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,Z5602,Z1649,Z1649⟩,⟨Z2449,Z6350,Z2449,Z2449⟩,⟨Z3668,(R Z7354 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4240 u117 117),(R (R Z7741 u28 28) u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1009 84),Z5277,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R Z1868 u68 68) u99 99) u108 108),Z5759,(R (R (R Z1868 u68 68) u99 99) u108 108),(R (R (R Z1868 u68 68) u99 99) u108 108)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6712,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4436,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5431,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2061,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2061,Z2061⟩,⟨(R u126 Z3198 126),(R Z6820 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R Z596 u68 68) u75 75) u108 108),Z4686,(R (R (R Z596 u68 68) u75 75) u108 108),(R (R (R Z596 u68 68) u75 75) u108 108)⟩,⟨Z1464,(R Z5514 u93 93),Z1464,Z1464⟩,⟨(R u44 Z2261 44),(R Z6174 u75 75),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3470,(R Z7072 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z795 78),Z4861,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u65 Z1695 65),(R Z5631 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2500,Z6416,Z2500,Z2500⟩,⟨Z3763,(R Z7450 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z247,Z4284,(R Z7769 u99 99),Z247⟩,⟨Z1047,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1047,Z1047⟩,⟨Z1919,Z5790,Z1919,Z1919⟩,⟨(R u121 Z2950 121),(R Z6737 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4504 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R (R Z5451 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),(R Z5988 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z6848 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z681 78),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1560,(R Z5545 u93 93),Z1560,Z1560⟩,⟨Z2346,(R Z6224 u75 75),Z2346,Z2346⟩,⟨Z3546,(R Z7200 u75 75),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4880 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1749,Z5661,Z1749,Z1749⟩,⟨Z2564,Z6488,Z2564,Z2564⟩,⟨Z3860,(R Z7547 u99 99),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40641 ok40641)
